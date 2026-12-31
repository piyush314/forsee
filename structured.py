"""Optional SymPy reference for Preconditioning Algorithm 1, steps 4 and 5.

For the Lean implementation, use Atlas.Structured and StructuredDemo.lean.

Run with python structured.py for tests. Inputs A and B have ordinary matrix
orientation (m by K, K by n). Supply exact rational entries. Slice the inputs
before calling a statistic to evaluate it on a specific output block.

Only rational gauges enter the Lean export. Every proposed pair is checked
symbolically. For a nondiagonal Gram matrix, the spectral calculation is
numerical. Quantizing the reflector normals gives exactly orthogonal rational
gauges with an approximate head alignment, whose residual is reported.
Candidate statistics are screening criteria. The Lean planner fits folds and
scores the resulting candidates separately.
"""
from dataclasses import dataclass
from math import isclose
import mpmath as mp
import sympy as S


def _matrix(X):
    X = S.ImmutableMatrix(X)
    if min(X.shape) == 0 or not all(x.is_Rational for x in X):
        raise ValueError("Use nonempty rational matrices, for example S.Rational(1,3)")
    return X


def _pair(A, B):
    A, B = _matrix(A), _matrix(B)
    if A.cols != B.rows:
        raise ValueError("Incompatible contraction dimensions")
    return A, B


def _energy(X):
    return sum((z*z for z in X), S.Integer(0))


def _check_equal(X, Y):
    if X.shape != Y.shape or any(S.simplify(x) != 0 for x in X-Y):
        raise ValueError("Matrix identity failed")


def _tau(tau):
    tau = S.sympify(tau)
    if not tau.is_Rational or tau <= 0:
        raise ValueError("The log offset must be positive and rational")
    return tau


def profile_spread(A, tau=S.Rational(1, 1000)):
    """Equations (14)–(17). A raw 0/0 is reported as None."""
    A, tau = _matrix(A), _tau(tau)
    raw, reg, ratios = [], [], []
    for k in range(A.cols):
        a = list(map(abs, A[:, k]))
        energy = sum(z**2 for z in a)
        raw.append(A.rows*max(a)**2/energy if energy else None)
        reg.append(A.rows*(max(a)+tau)**2/sum((z+tau)**2 for z in a))
        ratios.append((max(a)+tau)/(min(a)+tau))
    return dict(raw=tuple(raw), raw_max=max((r for r in raw if r is not None), default=None),
                regularized=tuple(reg), regularized_max=max(reg),
                diameter=S.log(max(ratios)), diameter_bound=max(ratios)**2)


def profile_partition(A, B, groups, tau=S.Rational(1, 1000)):
    """Gonzalez traversal for log profiles. Compare exp(distance) exactly."""
    A, B = _pair(A, B)
    tau = _tau(tau)
    if not isinstance(groups, int) or not 1 <= groups <= A.rows:
        raise ValueError("Expected 1 ≤ groups ≤ m")
    x = [[abs(z)+tau for z in A.row(i)] for i in range(A.rows)]

    def ratio(i, j):
        return max(max(a/b, b/a) for a, b in zip(x[i], x[j]))

    centers = [0]
    nearest = [ratio(i, 0) for i in range(A.rows)]
    while len(centers) < groups:
        j = max((i for i in range(A.rows) if i not in centers), key=nearest.__getitem__)
        centers.append(j)
        nearest = [min(d, ratio(i, j)) for i, d in enumerate(nearest)]
    # Break duplicate-profile ties in favor of a center's own domain.
    domain = tuple(centers.index(i) if i in centers else
                   min(range(groups), key=lambda j: ratio(i, centers[j])) for i in range(A.rows))
    blocks = [A[[i for i, d in enumerate(domain) if d == j], :] for j in range(groups)]
    beta2 = [_energy(B.row(k)) for k in range(B.rows)]
    cost = sum(C.rows*sum(max(map(abs, C[:, k]))**2*beta2[k]
                          for k in range(A.cols)) for C in blocks)
    return dict(domain=domain, centers=tuple(centers), tau=tau, radius=S.log(max(nearest)),
                spread=[profile_spread(C, tau) for C in blocks], cost=cost)


def coherence(A, B, U=None, bits=8):
    """Block sums, normalized factors and leading prediction, equations (19)–(20)."""
    A, B = _pair(A, B)
    K = A.cols
    U = S.eye(K) if U is None else S.ImmutableMatrix(U)
    if U.shape != (K, K) or not isinstance(bits, int) or bits < 2:
        raise ValueError("Expected a K by K rotation and at least two bits")
    _check_equal(U.T*U, S.eye(K))
    X, Y = A*U, U.T*B
    ra = sum(max(map(abs, X.row(i)))**2 for i in range(X.rows))
    rb = sum(max(map(abs, Y.col(j)))**2 for j in range(Y.cols))
    a, b = _energy(A), _energy(B)
    ra, rb = S.expand(ra), S.expand(rb)
    return dict(RA=ra, RB=rb, etaA=K*ra/a if a else None, etaB=K*rb/b if b else None,
                leading=(ra*b+rb*a)/(12*(2**(bits-1)-1)**2))


def slice_covariance(A, B, g):
    """Equal contiguous slices. Covariance uses population normalization."""
    A, B = _pair(A, B)
    K = A.cols
    if not isinstance(g, int) or g < 1 or K % g:
        raise ValueError("Slice count must divide K")
    width = K//g
    a = tuple(_energy(A[:, i:i+width]) for i in range(0, K, width))
    b = tuple(_energy(B[i:i+width, :]) for i in range(0, K, width))
    flat, hier = sum(a)*sum(b)/K, sum(x*y for x, y in zip(a, b))/width
    p = tuple(x/sum(a) for x in a) if sum(a) else None
    q = tuple(y/sum(b) for y in b) if sum(b) else None
    ratio = hier/flat if flat else None
    centered = (ratio-1)/g if flat else None
    return dict(g=g, a=a, b=b, p=p, q=q, flat=flat, hierarchy=hier, ratio=ratio,
                centered_dot=centered, covariance=centered/g if flat else None)


def _mp(X):
    return mp.matrix([[mp.mpf(str(z.evalf(mp.mp.dps))) for z in row] for row in X.tolist()])


def weighted_gram(A, B, t=1):
    """Exact Gram, descending eigenvalues, top frame and head/tail energies."""
    A, B = _pair(A, B)
    K = A.cols
    if not isinstance(t, int) or not 1 <= t <= K:
        raise ValueError("Expected 1 ≤ t ≤ K")
    a, b = _energy(A), _energy(B)
    if not a or not b:
        return None  # Eq. (23) omits the reflector search here.
    mu = a/b
    M = A.T*A + mu*B*B.T
    exact = bool(M.is_diagonal())
    if exact:
        order = sorted(range(K), key=lambda j: M[j, j], reverse=True)
        vals = tuple(M[j, j] for j in order)
        frame = S.ImmutableMatrix(S.eye(K)[:, order[:t]])
    else:
        with mp.workdps(55):
            vals0, vectors = mp.eigsy(_mp(M))
            vals = tuple(S.Float(str(vals0[i]), 45) for i in reversed(range(K)))
            frame = S.ImmutableMatrix(K, t, lambda i, j: S.Float(str(vectors[i, K-1-j]), 45))
    return dict(mu=mu, gram=M, spectrum=vals, head=sum(vals[:t]), tail=sum(vals[t:]),
                frame=frame, exact=exact)


def hadamard(K):
    """Sylvester order only. Its normalization may be algebraic."""
    if K < 1 or K & (K-1):
        raise ValueError("This construction needs a power of two")
    H = S.eye(1)
    while H.rows < K:
        H = S.kronecker_product(H, S.Matrix([[1, 1], [1, -1]]))
    return S.ImmutableMatrix(H/S.sqrt(K))


def butterfly(K):
    """A rational orthogonal mixing network of 3-4-5 plane rotations."""
    U = S.eye(K)
    stride = 1
    while stride < K:
        G = S.eye(K)
        for i in range(K):
            j = i+stride
            if i & stride == 0 and j < K:
                G[i, i] = G[j, j] = S.Rational(3, 5)
                G[i, j], G[j, i] = S.Rational(-4, 5), S.Rational(4, 5)
        U = U*G
        stride *= 2
    return S.ImmutableMatrix(U)


def align_head(stats, digits=9):
    """Map W to Q via U.T W, using at most t Householder reflections.

    The target is the first t normalized Sylvester columns where available.
    A rational butterfly is the fallback, without the Hadamard guarantee.
    """
    if stats is None:
        return None
    W = stats["frame"]
    K, t = W.shape
    sylvester = (K & (K-1)) == 0
    Q = (hadamard(K) if sylvester else butterfly(K))[:, :t]
    L = S.eye(K)
    normals = []
    for j in range(t):
        v = L*W[:, j]-Q[:, j]
        if stats["exact"]:
            v = v.applyfunc(S.expand)
        else:
            if not 2 <= digits <= 30:
                raise ValueError("Use 2 to 30 decimal places for reflector normals")
            v = v.applyfunc(lambda z: S.Integer(round(z.evalf(42)*10**digits)))
        if not any(v):
            continue
        # Rationalize the single scalar denominator before multiplying
        # matrices. This keeps normalized Hadamard arithmetic in Q(√2).
        factor = S.expand(S.radsimp(2/S.expand((v.T*v)[0])))
        H = S.eye(K)-factor*v*v.T
        L = (H*L).applyfunc(S.expand)
        normals.append(S.ImmutableMatrix(v))
    _check_equal(L*L.T, S.eye(K))
    if stats["exact"]:
        _check_equal(L*W, Q)
    err = 0 if stats["exact"] else float(S.sqrt(_energy((L*W-Q).evalf(30))))
    return dict(rotation=S.ImmutableMatrix(L.T), target=Q, normals=tuple(normals),
                alignment_error=err, exact_alignment=stats["exact"],
                target_type="Hadamard" if sylvester else "rational butterfly")


@dataclass(frozen=True)
class Gauge:
    name: str
    fwd: S.ImmutableMatrix
    back: S.ImmutableMatrix

    def __post_init__(self):
        if self.fwd.rows != self.fwd.cols or self.fwd.shape != self.back.shape:
            raise ValueError("Gauge matrices must be square and of the same order")
        _check_equal(self.fwd*self.back, S.eye(self.fwd.rows))
        _check_equal(self.back*self.fwd, S.eye(self.fwd.rows))

    @property
    def rational(self):
        return all(v.is_Rational for M in (self.fwd, self.back) for v in M)

    def fold(self, h):
        """Compose the rotation with a positive diagonal fold."""
        h = tuple(map(S.sympify, h))
        if len(h) != self.fwd.rows or not all(z.is_Rational and z > 0 for z in h):
            raise ValueError("Use K positive rational scales")
        return Gauge(self.name+" + fold", self.fwd*S.diag(*h),
                     S.diag(*(1/z for z in h))*self.back)


def proposals(A, B, groups=1, t=1, slices=None,
              offsets=(S.Rational(1, 1000), S.Rational(1, 10), 1)):
    """Screen global and row-clustered proposals. No quantizer ranking here."""
    A, B = _pair(A, B)
    K = A.cols
    partitions = [profile_partition(A, B, groups, tau) for tau in offsets]
    if not partitions:
        raise ValueError("Provide at least one positive log offset")
    best = min(partitions, key=lambda x: x["cost"])
    stats = weighted_gram(A, B, t)
    partial = align_head(stats)
    if slices is None:
        slices = [g for g in range(2, K+1) if K % g == 0]
    levels = [slice_covariance(A, B, g) for g in slices]
    gauges = []

    def add(label, U):
        U = S.ImmutableMatrix(U)
        gauges.append(Gauge(label, U, U.T))

    add("identity", S.eye(K))
    add("reverse permutation", S.eye(K)[:, ::-1])
    add("butterfly", butterfly(K))
    if K & (K-1) == 0:
        add("Hadamard", hadamard(K))
    if partial is not None:
        add("spectral head", partial["rotation"])
    for item in levels:
        g = item["g"]
        if 1 < g < K:
            add(f"{g} slices", S.diag(*([butterfly(K//g)]*g)))
    scores = {u.name: coherence(A, B, u.fwd) for u in gauges}
    if partial is not None:
        score = scores["spectral head"]
        partial["objective"] = S.expand(score["RA"] + stats["mu"]*score["RB"])
        # Equation (27) requires both an exact head and a Hadamard target.
        partial["bound27"] = None
        if partial["exact_alignment"] and partial["target_type"] == "Hadamard":
            partial["bound27"] = 2*S.Rational(t, K)*stats["head"] + 2*stats["tail"]
    # A single shared gauge, plus the same gauges under profile grouping.
    # The planner fits independent fold scales on the resulting domains.
    rational = [u for u in gauges if u.rational]
    patterns = [((0,)*A.rows, (u,)) for u in rational]
    if groups > 1:
        patterns.extend((best["domain"], (u,)*groups) for u in rational)
        local = []
        for g in range(groups):
            block = A[[i for i, j in enumerate(best["domain"]) if j == g], :]
            local.append(min(rational, key=lambda u: coherence(block, B, u.fwd)["leading"]))
        patterns.append((best["domain"], tuple(local)))
    return dict(partition=best, partition_grid=partitions, spectrum=stats, partial=partial,
                hierarchy=levels, gauges=gauges, coherence=scores, patterns=patterns)


def lean_patterns(result, name="structuredPatterns"):
    """Serialize a typed Lean List (Pattern m (K-1) (d-1)), padded to d domains.

    Use with import Atlas.FoldPipeline and open Atlas.Preconditioning.Fold.
    Each rational pair is checked again by candidates in FoldPipeline.
    """
    pairs = result["patterns"]
    d = max(len(basis) for _, basis in pairs)
    m, K = len(pairs[0][0]), pairs[0][1][0].fwd.rows

    def vec(xs):
        return "!["+", ".join(map(str, xs))+"]"

    def mat(M):
        return vec(vec(row) for row in M.tolist())

    lines = []
    for dom, basis in pairs:
        if not all(u.rational for u in basis):
            raise ValueError("The Lean planner requires rational gauge entries")
        gauges = [f"⟨{mat(u.fwd)}, {mat(u.back)}⟩" for u in basis]
        gauges += [f"unitGauge {K-1}"]*(d-len(basis))
        lines.append(f"⟨{vec(dom)}, {vec(gauges)}⟩")
    return (f"def {name} : List (Pattern {m} {K-1} {d-1}) := [\n  "
            + ",\n  ".join(lines)+"\n]\n")


def self_test():
    """Check the statistics, singular cases and both spectral paths."""
    X = S.Matrix([[2, 0], [0, 0]])
    profile = profile_spread(X, 1)
    assert profile["raw"] == (2, None) and profile["regularized"] == (S.Rational(9, 5), 1)
    assert profile["regularized_max"] <= profile["diameter_bound"] == 9
    p = profile_partition(S.Matrix([[1, 0], [0, 2], [-1, 0], [0, -2]]), S.eye(2), 2)
    assert p["domain"] == (0, 1, 0, 1) and p["cost"] == 10 and p["radius"] == 0
    assert len(set(profile_partition(S.ones(3, 2), S.eye(2), 3)["domain"])) == 3
    A, B = S.diag(8, 4, 1, 1), S.diag(2, 1, 5, 4)
    report = proposals(A, B, groups=2, slices=[2])
    assert report["coherence"]["identity"]["etaA"] == 4
    assert report["coherence"]["Hadamard"]["etaB"] == 1
    level = report["hierarchy"][0]
    assert level["flat"] == 943 and level["hierarchy"] == 241
    assert level["ratio"] == S.Rational(241, 943) == 1 + level["g"]**2*level["covariance"]
    assert slice_covariance(A, A.T, 2)["covariance"] > 0
    assert slice_covariance(S.eye(4), S.eye(4), 2)["covariance"] == 0
    spectrum, head = report["spectrum"], report["partial"]
    assert spectrum["head"]+spectrum["tail"] == 2*_energy(A)
    assert head["exact_alignment"] and head["rotation"].T*spectrum["frame"] == head["target"]
    assert len(head["normals"]) <= 1 and head["objective"] <= head["bound27"]
    for gauge in report["gauges"]:
        folded = gauge.fold([2, 1, 3, S.Rational(1, 2)])
        assert A*folded.fwd*folded.back*B == A*B
    assert "List (Pattern 4 3 1)" in lean_patterns(report)
    small = proposals(S.eye(2), S.eye(2))
    assert any(not u.rational for u in small["gauges"])
    assert all(u.rational for _, basis in small["patterns"] for u in basis)
    C, D = S.Matrix([[1, 2, 3], [3, 1, 4]]), S.Matrix([[2, 1], [3, -1], [0, 3]])
    s = weighted_gram(C, D, t=2)
    h = align_head(s)
    assert not h["exact_alignment"] and h["alignment_error"] < 1e-6
    assert proposals(C, D, t=2)["partial"]["bound27"] is None
    assert isclose(float(s["head"] + s["tail"]), float(2*_energy(C)))
    assert h["rotation"].T*h["rotation"] == S.eye(3)
    z = proposals(S.zeros(2, 4), B, groups=2)
    assert z["spectrum"] is None and z["partial"] is None
    assert z["hierarchy"][0]["ratio"] is None and z["coherence"]["identity"]["leading"] == 0
    for invalid in (lambda: Gauge("bad", S.eye(2), S.zeros(2)),
                    lambda: profile_spread(X, 0), lambda: slice_covariance(A, B, 3),
                    lambda: weighted_gram(C, D, 4), lambda: coherence(C, D, S.ones(3))):
        try:
            invalid()
        except ValueError:
            continue
        raise AssertionError("Failed to reject invalid input")


if __name__ == "__main__":
    self_test()
    print("Structured candidate tests passed.")
