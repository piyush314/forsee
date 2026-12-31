import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Second-Moment Theory for Floating-Point Reduction Trees

Conventions:
* `b v i` is the subtree/leaf incidence matrix. The kernel and Gram
  factorizations are valid for arbitrary real incidence weights.
* `E` is a real linear expectation on a space of scalar-valued functions.
  This includes finite probability spaces and weighted sums. Mixed-moment
  hypotheses are explicit. No claim that deterministic RTN is unbiased.
* The combinatorial and propagation results use genuine full binary trees.
  A tree of errors is indexed by its recursive shape, independently of how
  the leaf set is enumerated in the incidence representation.
-/

noncomputable section
namespace Atlas.Trees
open Finset

section Contractions

variable {I V Ω : Type*} [Fintype I] [Fintype V]

def kernel (b : V → I → ℝ) (i j : I) : ℝ := ∑ v, b v i * b v j

def subtotal (b : V → I → ℝ) (p : I → ℝ) (v : V) : ℝ :=
  ∑ i, b v i * p i

/-- Proposition 2.1, (1). The right side is the quadratic form pᵀ K p. -/
theorem kernel_cost (b : V → I → ℝ) (p : I → ℝ) :
    (∑ v, subtotal b p v ^ 2) = ∑ i, ∑ j, kernel b i j * (p i * p j) := by
  simp only [subtotal, kernel, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by ring

variable (E : (Ω → ℝ) →ₗ[ℝ] ℝ)

theorem mean_sum {J : Type*} [Fintype J] (x : J → Ω → ℝ) :
    E (fun w => ∑ j, x j w) = ∑ j, E (x j) := by
  rw [← map_sum]
  congr 1
  ext w
  simp

theorem mean_scale (c : ℝ) (x : Ω → ℝ) :
    E (fun w => c * x w) = c * E x :=
  E.map_smul c x

/-- Proposition 2.1, (2). This calculation needs linearity only. -/
theorem kernel_moment (b : V → I → ℝ) (p : Ω → I → ℝ) :
    E (fun w => ∑ v, subtotal b (p w) v ^ 2) =
    ∑ i, ∑ j, kernel b i j * E (fun w => p w i * p w j) := by
  simp_rw [kernel_cost]
  rw [mean_sum E (fun i w => ∑ j, kernel b i j * (p w i * p w j))]
  refine sum_congr rfl fun i _ => ?_
  rw [mean_sum E (fun j w => kernel b i j * (p w i * p w j))]
  exact sum_congr rfl fun j _ => mean_scale E _ _

def lambdaOne (b : V → I → ℝ) : ℝ := ∑ v, ∑ i, b v i
def lambdaTwo (b : V → I → ℝ) : ℝ := ∑ v, (∑ i, b v i) ^ 2

/-- Equation (11). Count the incidence relation by leaves. -/
theorem depth_sum (b : V → I → ℝ) : lambdaOne b = ∑ i, ∑ v, b v i :=
  Finset.sum_comm

theorem kernel_trace (b : V → I → ℝ) (hb : ∀ v i, b v i = 0 ∨ b v i = 1) :
    (∑ i, kernel b i i) = lambdaOne b := by
  rw [depth_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
  rcases hb v i with h | h <;> simp [h]

theorem kernel_total (b : V → I → ℝ) :
    (∑ i, ∑ j, kernel b i j) = lambdaTwo b := by
  simpa [subtotal, lambdaTwo] using (kernel_cost b (fun _ => 1)).symm

/-- Corollary 2.2, (3), in second-moment form. `s` denotes the variance.
The equalities of diagonal and off-diagonal moments suffice. -/
theorem iid_cost [DecidableEq I] (b : V → I → ℝ)
    (hb : ∀ v i, b v i = 0 ∨ b v i = 1) (p : Ω → I → ℝ) (s μ : ℝ)
    (hm : ∀ i j, E (fun w => p w i * p w j) =
      (if i = j then s else 0) + μ ^ 2) :
    E (fun w => ∑ v, subtotal b (p w) v ^ 2) =
    s * lambdaOne b + μ ^ 2 * lambdaTwo b := by
  rw [kernel_moment, ← kernel_trace b hb, ← kernel_total b]
  simp_rw [hm, mul_add, sum_add_distrib]
  congr 1
  · simp [mul_ite, ← sum_mul, mul_comm s]
  · simp [← sum_mul, mul_comm (μ ^ 2)]

/-- Corollary 2.2 under common means, common variances, and factorization
of mixed first moments for distinct leaves. Full independence is stronger
than this last assumption. -/
theorem iid_statistics [DecidableEq I] (b : V → I → ℝ)
    (hb : ∀ v i, b v i = 0 ∨ b v i = 1) (p : Ω → I → ℝ) (s μ : ℝ)
    (he : E (fun _ => 1) = 1)
    (hm : ∀ i, E (fun w => p w i) = μ)
    (hv : ∀ i, E (fun w => (p w i - μ)^2) = s)
    (hf : ∀ i j, i ≠ j → E (fun w => p w i * p w j) =
      E (fun w => p w i) * E (fun w => p w j)) :
    E (fun w => ∑ v, subtotal b (p w) v ^ 2) =
    s * lambdaOne b + μ ^ 2 * lambdaTwo b := by
  apply iid_cost E b hb p s μ
  intro i j
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, ← hv i]
    have hp : (fun w => p w i * p w i) =
        (fun w => (p w i - μ)^2) + (fun w => (2 * μ) * p w i) -
        (fun _ => μ^2 * (1:ℝ)) := by
      ext w
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hp, map_sub, map_add, mean_scale E (2*μ) (fun w => p w i),
      mean_scale E (μ^2) (fun _ => 1), hm, he]
    ring
  · rw [if_neg hij, hf i j hij, hm, hm, zero_add, pow_two]

/-- Unequal variances reduce to a weighted external path length. -/
theorem diagonal_cost [DecidableEq I] (b : V → I → ℝ)
    (hb : ∀ v i, b v i = 0 ∨ b v i = 1) (s : I → ℝ) :
    (∑ i, ∑ j, kernel b i j * (if i = j then s i else 0)) =
    ∑ i, (∑ v, b v i) * s i := by
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
  apply congrArg (· * s i)
  refine sum_congr rfl fun v _ => ?_
  rcases hb v i with h | h <;> simp [h]

variable {M N : Type*} [Fintype M] [Fintype N]

/-- Hadamard product of the two Gram matrices. -/
def gram (A : M → I → ℝ) (B : I → N → ℝ) (i j : I) : ℝ :=
  (∑ r, A r i * A r j) * (∑ c, B i c * B j c)

/-- Proposition 5.3, (18). Output positions are indexed by (r,c). -/
theorem gemm_kernel (b : V → I → ℝ) (A : M → I → ℝ) (B : I → N → ℝ) :
    (∑ r, ∑ c, ∑ v, subtotal b (fun i => A r i * B i c) v ^ 2) =
    ∑ i, ∑ j, kernel b i j * gram A B i j := by
  simp_rw [kernel_cost]
  calc
    _ = ∑ r, ∑ i, ∑ c, ∑ j, kernel b i j *
        (A r i * B i c * (A r j * B j c)) := by
      exact sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ i, ∑ r, ∑ c, ∑ j, kernel b i j *
        (A r i * B i c * (A r j * B j c)) := Finset.sum_comm
    _ = ∑ i, ∑ r, ∑ j, ∑ c, kernel b i j *
        (A r i * B i c * (A r j * B j c)) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => Finset.sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [gram, Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun r _ => by ring

theorem gram_diagonal (A : M → I → ℝ) (B : I → N → ℝ) :
    (∑ i, gram A B i i) = ∑ i, (∑ r, A r i ^ 2) * (∑ c, B i c ^ 2) := by
  simp only [gram, pow_two]


/-- Proposition 5.4, denominator moment. The diagonal moment is τ⁴ and
the mixed absolute moment is (𝔼|X|)⁴ for independent products of the
i.i.d. entries specified in the paper. -/
theorem denominator_moment [DecidableEq I] (x : Ω → I → ℝ) (d e : ℝ)
    (hx : ∀ i j, E (fun w => |x w i| * |x w j|) = if i = j then d else e) :
    E (fun w => (∑ i, |x w i|)^2) =
    (Fintype.card I : ℝ) * d + Fintype.card I * ((Fintype.card I : ℝ) - 1) * e := by
  have h (i j : I) : E (fun w => |x w i| * |x w j|) =
      (if i = j then d-e else 0) + e := by
    rw [hx]
    split <;> ring
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [mean_sum E (fun i w => ∑ j, |x w j| * |x w i|)]
  have hh (i : I) : E (fun w => ∑ j, |x w j| * |x w i|) =
      (d-e) + Fintype.card I * e := by
    rw [mean_sum E (fun j w => |x w j| * |x w i|)]
    simp [h, sum_add_distrib]
  simp_rw [hh]
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring


end Contractions

section Moments
variable {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)

def mse (x : Ω → ℝ) : ℝ := E (fun w => x w ^ 2)

/-- Appendix 1.3. Apply recursively to sum local errors with arbitrary
cross moments, e.g. for deterministic RTN and random inputs. -/
theorem mse_split (x y : Ω → ℝ) :
    mse E (x + y) = mse E x + mse E y + 2 * E (fun w => x w * y w) := by
  unfold mse
  rw [← mean_scale, ← map_add, ← map_add]
  congr 1
  ext w
  simp only [Pi.add_apply]
  ring

/-- Moment form of Definition 3.1. `x` and `y` are the child errors,
`z` the local error and `v` the conditional variance random variable.
Testing against every function of the children requires less than testing
against all pre-rounding information. -/
structure LocalLaw (x y z v : Ω → ℝ) : Prop where
  disjoint : E (fun w => x w * y w) = E x * E y
  fresh : ∀ f : ℝ → ℝ → ℝ, E (fun w => f (x w) (y w) * z w) = 0
  second : ∀ f : ℝ → ℝ → ℝ, E (fun w => f (x w) (y w) * z w ^ 2) =
    E (fun w => f (x w) (y w) * v w)
  nonneg : ∀ w, 0 ≤ v w

variable {E}
theorem fresh_centered {x y z v : Ω → ℝ} (h : LocalLaw E x y z v) : E z = 0 := by
  simpa using h.fresh (fun _ _ => 1)

/-- Theorem 3.2, (4), at one internal node. -/
theorem node_mse {x y z v : Ω → ℝ} (h : LocalLaw E x y z v)
    (hx : E x = 0) (hy : E y = 0) :
    mse E (x + y + z) = mse E x + mse E y + E v := by
  have hv : mse E z = E v := by simpa [mse] using h.second (fun _ _ => 1)
  rw [mse_split, mse_split, hv, h.disjoint, hx, hy]
  have hz : E (fun w => (x + y) w * z w) = 0 := h.fresh (· + ·)
  rw [hz]
  ring

/-- Equation (5), Bernoulli interpolation between grid points at distance d.
The errors are -θd and (1-θ)d with probabilities 1-θ and θ. -/
theorem stochastic_grid (θ d : ℝ) :
    (1 - θ) * (-θ * d) + θ * ((1 - θ) * d) = 0 ∧
    (1 - θ) * (-θ * d) ^ 2 + θ * ((1 - θ) * d) ^ 2 = θ * (1 - θ) * d ^ 2 := by
  constructor <;> ring

/-- Corollary 3.3, (6), where a = ν u². -/
theorem homogeneous_step {x y z : Ω → ℝ} (a q : ℝ)
    (h : LocalLaw E x y z (fun w => a * (q + (x w + y w)) ^ 2))
    (hx : E x = 0) (hy : E y = 0) (hE : E (fun _ => 1) = 1) :
    mse E (x + y + z) = (1 + a) * (mse E x + mse E y) + a * q ^ 2 := by
  have hc (c : ℝ) : E (fun _ => c) = c := by
    simpa [hE] using mean_scale E c (fun _ => 1)
  have hv : mse E ((fun _ => q) + (x + y)) = q ^ 2 + (mse E x + mse E y) := by
    rw [mse_split, mse_split, h.disjoint, hx, hy]
    have hq : mse E (fun _ => q) = q ^ 2 := hc _
    rw [hq, mean_scale E q (x + y), map_add, hx, hy]
    ring
  rw [node_mse h hx hy, mean_scale E a (fun w => (q + (x w + y w)) ^ 2)]
  change mse E x + mse E y + a * mse E ((fun _ => q) + (x + y)) = _
  rw [hv]
  ring

/-- Leaves carry local product errors. Internal nodes carry a fresh error
and an operand-dependent conditional variance. -/
inductive ErrorTree (Ω : Type*) where
  | leaf (e : Ω → ℝ)
  | join (z v : Ω → ℝ) (l r : ErrorTree Ω)

namespace ErrorTree

def error : ErrorTree Ω → Ω → ℝ
  | leaf e => e
  | join z _ l r => l.error + r.error + z

variable (E)
def valid : ErrorTree Ω → Prop
  | leaf e => E e = 0
  | join z v l r => l.valid ∧ r.valid ∧ LocalLaw E l.error r.error z v

def products : ErrorTree Ω → ℝ
  | leaf e => mse E e
  | join _ _ l r => l.products + r.products

def accumulations : ErrorTree Ω → ℝ
  | leaf _ => 0
  | join _ v l r => l.accumulations + r.accumulations + E v

variable {E}
theorem total (t : ErrorTree Ω) (h : t.valid E) :
    E t.error = 0 ∧ mse E t.error = t.products E + t.accumulations E := by
  induction t with
  | leaf e => exact ⟨h, (add_zero _).symm⟩
  | join z v l r il ir =>
    obtain ⟨hl, hr, hv⟩ := h
    obtain ⟨el, vl⟩ := il hl
    obtain ⟨er, vr⟩ := ir hr
    constructor
    · rw [error, map_add, map_add, el, er, fresh_centered hv, add_zero, add_zero]
    · rw [error, products, accumulations, node_mse hv el er, vl, vr]
      ring
end ErrorTree

/-- Theorem 5.1, (17). Entries may share randomness. The index type
can be `Fin m × Fin n`. The leaf input is a product error, or zero. -/
theorem gemm_mse {J : Type*} [Fintype J] (t : J → ErrorTree Ω)
    (h : ∀ j, (t j).valid E) :
    E (fun w => ∑ j, (t j).error w ^ 2) =
    (∑ j, (t j).products E) + ∑ j, (t j).accumulations E := by
  rw [mean_sum E (fun j w => (t j).error w ^ 2), ← sum_add_distrib]
  exact sum_congr rfl fun j _ => ((t j).total (h j)).2
end Moments

/-- Full binary reduction tree with input values at the leaves. -/
inductive Tree where
  | leaf (p : ℝ)
  | node (l r : Tree)

namespace Tree
def value : Tree → ℝ
  | leaf p => p
  | node l r => l.value + r.value

def leaves : Tree → ℕ
  | leaf _ => 1
  | node l r => l.leaves + r.leaves

def path : Tree → ℕ
  | leaf _ => 0
  | node l r => l.path + r.path + (l.leaves + r.leaves)

def sizesSq : Tree → ℕ
  | leaf _ => 0
  | node l r => l.sizesSq + r.sizesSq + (l.leaves + r.leaves)^2

def height : Tree → ℕ
  | leaf _ => 0
  | node l r => max l.height r.height + 1

/-- Homogeneous recurrence with product coefficient c and accumulation coefficient a. -/
def variance (c a : ℝ) : Tree → ℝ
  | leaf p => c * p ^ 2
  | node l r => (1 + a) * (l.variance c a + r.variance c a) +
    a * (l.value + r.value) ^ 2

def weighted (c a ω : ℝ) (d : ℕ) : Tree → ℝ
  | leaf p => c * ω ^ d * p ^ 2
  | node l r => l.weighted c a ω (d+1) + r.weighted c a ω (d+1) +
    a * ω ^ d * (l.value + r.value) ^ 2

/-- (7) and (15). Take d = 0 at the root and c = 0 for exact inputs. -/
theorem unroll (t : Tree) (c a : ℝ) (d : ℕ) :
    t.weighted c a (1+a) d = (1+a) ^ d * t.variance c a := by
  induction t generalizing d with
  | leaf p => simp only [weighted, variance]; ring
  | node l r il ir => rw [weighted, variance, il, ir, pow_succ]; ring


/-- Leading term, including product and accumulation contributions. -/
def leading (c a : ℝ) : Tree → ℝ
  | leaf p => c * p ^ 2
  | node l r => l.leading c a + r.leading c a + a * (l.value+r.value)^2

/-- Quantitative propagation bound for (8) and (16), valid even when
the leading cost vanishes. -/
theorem sandwich (t : Tree) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    0 ≤ t.leading c a ∧ t.leading c a ≤ t.variance c a ∧
    t.variance c a ≤ (1+a)^t.height * t.leading c a := by
  have hω : 1 ≤ 1+a := by linarith
  induction t with
  | leaf p => simp [height, leading, variance, mul_nonneg hc (sq_nonneg p)]
  | node l r il ir =>
    let m := max l.height r.height
    let z := a * (l.value+r.value)^2
    have hz : 0 ≤ z := mul_nonneg ha (sq_nonneg _)
    have hl : l.variance c a ≤ (1+a)^m * l.leading c a :=
      il.2.2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hω (le_max_left _ _)) il.1)
    have hr : r.variance c a ≤ (1+a)^m * r.leading c a :=
      ir.2.2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hω (le_max_right _ _)) ir.1)
    rw [leading, variance, height]
    refine ⟨add_nonneg (add_nonneg il.1 ir.1) hz, ?_, ?_⟩
    · exact add_le_add ((add_le_add il.2.1 ir.2.1).trans
        (le_mul_of_one_le_left (add_nonneg (il.1.trans il.2.1) (ir.1.trans ir.2.1)) hω)) (le_refl _)
    · have hv := mul_le_mul_of_nonneg_left (add_le_add hl hr) (by linarith : 0 ≤ 1+a)
      have hw : z ≤ (1+a)^(m+1) * z :=
        le_mul_of_one_le_left hz (one_le_pow₀ hω)
      have hh := add_le_add hv hw
      simp only [pow_succ] at hh ⊢
      dsimp [m, z] at hh
      linarith

theorem depth_factor (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hn : 2 * n * a ≤ 1) :
    (1+a) ^ n ≤ 1 + 2 * n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    have hn' : 2 * n * a ≤ 1 := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih hn') (by linarith : 0 ≤ 1+a)).trans
    nlinarith [mul_le_mul_of_nonneg_right hn' ha]

theorem relative_error (t : Tree) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h : 2 * t.height * a ≤ 1) :
    0 ≤ t.variance c a - t.leading c a ∧
    t.variance c a - t.leading c a ≤ 2 * t.height * a * t.leading c a := by
  obtain ⟨h₀,h₁,h₂⟩ := t.sandwich hc ha
  have hu := h₂.trans (mul_le_mul_of_nonneg_right (depth_factor _ ha h) h₀)
  exact ⟨sub_nonneg.mpr h₁, by linarith⟩

theorem leaves_pos (t : Tree) : 1 ≤ t.leaves := by
  induction t with
  | leaf p => exact Nat.le_refl _
  | node l r il ir => rw [leaves]; omega

/-- Proposition 4.1. Use twice the cost to avoid truncated division. -/
theorem upper_path (t : Tree) :
    2 * t.path + 2 ≤ t.leaves * (t.leaves + 1) := by
  induction t with
  | leaf p => simp [path, leaves]
  | node l r il ir =>
    rw [path, leaves]
    nlinarith [l.leaves_pos, r.leaves_pos]

/-- The supporting line at dyadic scale j. -/
theorem lower_path (t : Tree) (j : ℕ) :
    (j + 2) * t.leaves ≤ t.path + 2 ^ (j+1) := by
  induction t generalizing j with
  | leaf p =>
    simp only [leaves, path, mul_one, zero_add]
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ _ (j+1)]; omega
  | node l r il ir =>
    rw [leaves, path]
    cases j with
    | zero =>
      specialize il 0
      specialize ir 0
      have := l.leaves_pos
      have := r.leaves_pos
      norm_num at il ir ⊢
      omega
    | succ j =>
      rw [pow_succ _ (j+1)]
      nlinarith [il j, ir j]

/-- Sequential reduction of n+1 leaves, all carrying unit inputs. -/
def chain : ℕ → Tree
  | 0 => leaf 1
  | n+1 => node (chain n) (leaf 1)

theorem chain_cost (n : ℕ) :
    (chain n).leaves = n+1 ∧
    2 * (chain n).path + 2 = (n+1)*(n+2) ∧
    6 * (chain n).sizesSq + 6 = (n+1)*(n+2)*(2*(n+1)+1) := by
  induction n with
  | zero => simp [chain, leaves, path, sizesSq]
  | succ n ih =>
    rcases ih with ⟨hl,hp,hq⟩
    simp only [chain, leaves, path, sizesSq, hl]
    constructor
    · trivial
    · constructor <;> nlinarith

def balanced : ℕ → Tree
  | 0 => leaf 1
  | n+1 => node (balanced n) (balanced n)

theorem balanced_cost (j : ℕ) :
    (balanced j).leaves = 2 ^ j ∧
    (balanced j).path = j * 2 ^ j ∧
    (balanced j).sizesSq + 2 * 2 ^ j = 2 * (2 ^ j)^2 := by
  induction j with
  | zero => simp [balanced, leaves, path, sizesSq]
  | succ j ih =>
    rcases ih with ⟨hl,hp,hq⟩
    simp only [balanced, leaves, path, sizesSq, hl, hp, pow_succ _ j]
    refine ⟨by ring, by ring, ?_⟩
    nlinarith

/-- Every leaf has depth j or j+1. -/
def near : Tree → ℕ → Prop
  | leaf _, j => j = 0
  | node l r, 0 => l.leaves = 1 ∧ r.leaves = 1
  | node l r, j+1 => l.near j ∧ r.near j

/-- Split k into two feasible child sizes in the preceding dyadic interval.
At each recursive step the two child sizes sum to k. -/
theorem attain_lower (j k : ℕ) (lo : 2 ^ j ≤ k) (hi : k ≤ 2 ^ (j+1)) :
    ∃ t : Tree, t.leaves = k ∧ t.near j ∧ (j+2) * k = t.path + 2 ^ (j+1) := by
  induction j generalizing k with
  | zero =>
    norm_num at lo hi
    rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
    · exact ⟨leaf 1, by simp [leaves, path, near]⟩
    · exact ⟨node (leaf 1) (leaf 1), by simp [leaves, path, near]⟩
  | succ j ih =>
    let m := k / 2
    have h₁ : 2 ^ j ≤ m := by dsimp [m]; rw [pow_succ] at lo; omega
    have h₂ : m ≤ 2 ^ (j+1) := by dsimp [m]; rw [pow_succ] at hi; omega
    have h₃ : 2 ^ j ≤ k - m := by dsimp [m]; rw [pow_succ] at lo; omega
    have h₄ : k - m ≤ 2 ^ (j+1) := by dsimp [m]; rw [pow_succ] at hi; omega
    obtain ⟨l, ll, nl, pl⟩ := ih m h₁ h₂
    obtain ⟨r, lr, nr, pr⟩ := ih (k-m) h₃ h₄
    have hsum : m + (k-m) = k := by dsimp [m]; omega
    refine ⟨node l r, by rw [leaves, ll, lr, hsum], ⟨nl,nr⟩, ?_⟩
    have h := congrArg (fun a => (j+2) * a) hsum
    rw [path, ll, lr, hsum, pow_succ _ (j+1)]
    nlinarith

/-- Exact extrema, with j = floor(log₂ k). The equalities are rearranged
to avoid subtraction or division on naturals. -/
theorem extrema (k : ℕ) (hk : 0 < k) :
    ∃ lo hi : Tree, lo.leaves = k ∧ hi.leaves = k ∧
      lo.near (Nat.log 2 k) ∧ hi = chain (k-1) ∧
      (Nat.log 2 k + 2) * k = lo.path + 2 ^ (Nat.log 2 k + 1) ∧
      2 * hi.path + 2 = k * (k + 1) ∧
      ∀ t : Tree, t.leaves = k → lo.path ≤ t.path ∧ t.path ≤ hi.path := by
  obtain ⟨lo, ll, nl, pl⟩ := attain_lower (Nat.log 2 k) k
    (Nat.pow_log_le_self _ hk.ne') (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  obtain ⟨hl, hp, _⟩ := chain_cost (k-1)
  rw [Nat.sub_add_cancel hk] at hl hp
  have he : k-1+2 = k+1 := by omega
  rw [he] at hp
  refine ⟨lo, chain (k-1), ll, hl, nl, rfl, pl, hp, fun t ht => ?_⟩
  have h₁ := t.lower_path (Nat.log 2 k)
  have h₂ := t.upper_path
  rw [ht] at h₁ h₂
  omega


/-- Form a blocked schedule by replacing every outer leaf by the same
inner tree. Shape statistics ignore leaf values. -/
def substitute (b : Tree) : Tree → Tree
  | leaf _ => b
  | node l r => node (substitute b l) (substitute b r)

/-- Exact composition of the two statistics, including the factor b²
for the sizes at the outer stage. -/
theorem substitute_cost (t b : Tree) :
    (substitute b t).leaves = t.leaves * b.leaves ∧
    (substitute b t).path = t.leaves * b.path + b.leaves * t.path ∧
    (substitute b t).sizesSq = t.leaves * b.sizesSq + b.leaves^2 * t.sizesSq := by
  induction t with
  | leaf p => simp [substitute, leaves, path, sizesSq]
  | node l r il ir =>
    simp only [substitute, leaves, path, sizesSq, il.1, il.2.1, il.2.2, ir.1, ir.2.1, ir.2.2]
    exact ⟨by ring, by ring, by ring⟩

/-- Two-stage sequential blocking with m+1 blocks of size n+1.
Insert `chain_cost` for the closed forms of both constituent costs. -/
theorem blocked_cost (m n : ℕ) :
    (substitute (chain n) (chain m)).path =
      (m+1) * (chain n).path + (n+1) * (chain m).path ∧
    (substitute (chain n) (chain m)).sizesSq =
      (m+1) * (chain n).sizesSq + (n+1)^2 * (chain m).sizesSq := by
  simpa only [(chain_cost m).1, (chain_cost n).1] using
    ((chain m).substitute_cost (chain n)).2

/-- The finite log-ratio bound underlying the exponent interval in
Proposition 4.1, avoiding log 0 and log 1. -/
def exponentAt (t : Tree) : ℝ := (Real.log t.path / Real.log t.leaves) / 2

theorem exponent_bounds (t : Tree) (h : 2 ≤ t.leaves) :
    1/2 ≤ t.exponentAt ∧ t.exponentAt ≤ 1 := by
  have h₁ : (t.leaves:ℝ) ≤ t.path := by
    have hs := t.lower_path 0
    norm_num at hs
    exact_mod_cast (by omega : t.leaves ≤ t.path)
  have h₂ : (t.path:ℝ) ≤ (t.leaves:ℝ)^2 := by
    exact_mod_cast (show t.path ≤ t.leaves^2 by nlinarith [t.upper_path])
  have he : (1:ℝ) < t.leaves := by exact_mod_cast (show 1 < t.leaves by omega)
  have hl := Real.log_pos he
  have ha := Real.log_le_log (by linarith : (0:ℝ) < t.leaves) h₁
  have hb := Real.log_le_log (by linarith : (0:ℝ) < t.path) h₂
  rw [Real.log_pow, Nat.cast_ofNat] at hb
  unfold exponentAt
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [le_div_iff₀ hl]
    linarith
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hl]
    linarith

open Filter in
theorem exponent_limit {J : Type*} {f : Filter J} [f.NeBot] {T : J → Tree} {α : ℝ}
    (h : ∀ᶠ j in f, 2 ≤ (T j).leaves)
    (ht : Tendsto (fun j => (T j).exponentAt) f (nhds α)) :
    1/2 ≤ α ∧ α ≤ 1 := by
  exact ⟨ge_of_tendsto ht (h.mono fun j hj => ((T j).exponent_bounds hj).1),
         le_of_tendsto ht (h.mono fun j hj => ((T j).exponent_bounds hj).2)⟩

end Tree

section Exponents
/-- Proposition 4.2. The max of the two growth branches, and its unique
minimizer. This algebra is valid on ℝ and in particular for 0 ≤ β ≤ 1. -/
theorem block_variance (β : ℝ) :
    (3:ℝ)/4 ≤ max (2-β) (1+β) / 2 ∧
    (max (2-β) (1+β) / 2 = 3/4 ↔ β = 1/2) := by
  rcases le_total (2-β) (1+β) with h | h
  · rw [max_eq_right h]
    exact ⟨by linarith, by constructor <;> intro <;> linarith⟩
  · rw [max_eq_left h]
    exact ⟨by linarith, by constructor <;> intro <;> linarith⟩

theorem block_mean (β : ℝ) :
    (7:ℝ)/6 ≤ max (3-β) (1+2*β) / 2 ∧
    (max (3-β) (1+2*β) / 2 = 7/6 ↔ β = 2/3) := by
  rcases le_total (3-β) (1+2*β) with h | h
  · rw [max_eq_right h]
    exact ⟨by linarith, by constructor <;> intro <;> linarith⟩
  · rw [max_eq_left h]
    exact ⟨by linarith, by constructor <;> intro <;> linarith⟩

/-- Cumulative exponent schedule A₀ = 0, A_L = 1, with increments aᵢ.
The last inequality is Aᵢ + 2 aᵢ₊₁ ≤ t. -/
def feasible (A : ℕ → ℝ) (L : ℕ) (t : ℝ) : Prop :=
  A 0 = 0 ∧ A L = 1 ∧ ∀ i < L, A i ≤ A (i+1) ∧ 2 * A (i+1) - A i ≤ t

def quota (i : ℕ) : ℝ := 1 - (1/2:ℝ) ^ i
def schedule (L i : ℕ) : ℝ := quota i / quota L

theorem quota_step (i : ℕ) : 2 * quota (i+1) - quota i = 1 := by
  rw [quota, quota, pow_succ]
  ring

theorem quota_pos {L : ℕ} (h : 0 < L) : 0 < quota L := by
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) h.ne')

theorem stage_bound {L : ℕ} {A : ℕ → ℝ} {t : ℝ}
    (h : feasible A L t) (i : ℕ) (hi : i ≤ L) : A i ≤ t * quota i := by
  induction i with
  | zero => simp [h.1, quota]
  | succ i ih =>
    have hr := (h.2.2 i hi).2
    have hq := congrArg (fun a => t * a) (quota_step i)
    change t * (2 * quota (i+1) - quota i) = t * 1 at hq
    linarith [ih (by omega)]

/-- Proposition 4.3 in its exponent variables. This gives both attainment
and a lower bound on the maximum stage cost, for every L > 0. -/
theorem stage_optimal {L : ℕ} (h : 0 < L) :
    feasible (schedule L) L (1 / quota L) ∧
    (∀ i, schedule L (i+1) - schedule L i = (1/2:ℝ) ^ (i+1) / quota L) ∧
    ∀ A t, feasible A L t → 1 / quota L ≤ t := by
  have hq := quota_pos h
  have hs (i : ℕ) : schedule L (i+1) - schedule L i =
      (1/2:ℝ) ^ (i+1) / quota L := by
    simp only [schedule, quota, pow_succ]
    ring
  refine ⟨⟨by simp [schedule, quota], div_self hq.ne', ?_⟩, hs, ?_⟩
  · intro i _
    constructor
    · rw [← sub_nonneg, hs]
      positivity
    · have he : 2 * schedule L (i+1) - schedule L i = 1 / quota L := by
        rw [schedule, schedule, ← mul_div_assoc, ← sub_div, quota_step]
      exact he.le
  · intro A t ht
    rw [div_le_iff₀ hq, ← ht.2.1]
    exact stage_bound ht L le_rfl

/-- Equation (14), rewriting the optimal exponent as a rational
function of the integer stage count. -/
theorem stage_rms {L : ℕ} (h : 0 < L) :
    (1 + 1 / quota L) / 2 = ((2:ℝ) ^ (L+1) - 1) / (2 ^ (L+1) - 2) := by
  have hn : 1 < (2:ℝ) ^ L := one_lt_pow₀ (by norm_num) h.ne'
  have hd : 0 < (2:ℝ) ^ L - 1 := by linarith
  have he : 0 < (2:ℝ) ^ (L+1) - 2 := by rw [pow_succ]; linarith
  have hq : 1 / quota L = (2:ℝ)^L / (2^L-1) := by
    rw [div_eq_div_iff (quota_pos h).ne' hd.ne', quota, div_pow, one_pow]
    field_simp
  rw [hq]
  field_simp
  ring

/-- Equation (13) at the exponent level. The feasible cumulative
increments add to one, so the largest is at least 1/L. Equality is
achieved by the uniform schedule. -/
theorem uniform_stages {L : ℕ} (h : 0 < L) :
    (∀ i : ℕ, ((i+1:ℕ):ℝ) / L - (i:ℝ) / L = 1 / (L:ℝ)) ∧
    ∀ (A : ℕ → ℝ) (t : ℝ), A 0 = 0 → A L = 1 →
      (∀ i < L, A (i+1) - A i ≤ t) → 1 / (L:ℝ) ≤ t := by
  constructor
  · intro i
    rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
  · intro A t h₀ hL hstep
    have hh (i : ℕ) (hi : i ≤ L) : A i ≤ t * i := by
      induction i with
      | zero => simp [h₀]
      | succ i ih =>
        rw [Nat.cast_succ]
        linarith [ih (by omega), hstep i hi]
    rw [div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < L), ← hL]
    exact hh L le_rfl

end Exponents

section Comparison

/-- Assumption 1, pointwise in the problem size. To express uniform
comparability, quantify the constants before the problem dimensions. -/
def ComparableAt (x y lo hi : ℝ) : Prop :=
  0 < lo ∧ 0 < hi ∧ lo * y ≤ x ∧ x ≤ hi * y

/-- Corollary 5.2, after expectations. `p` and `a` are the two expected
local variances, `P` and `A` the corresponding scales including u². -/
theorem gemm_scale {p a P A l₁ u₁ l₂ u₂ : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hp : ComparableAt p P l₁ u₁) (ha : ComparableAt a A l₂ u₂) :
    ComparableAt (p+a) (P+A) (min l₁ l₂) (max u₁ u₂) := by
  refine ⟨lt_min hp.1 ha.1, lt_of_lt_of_le hp.2.1 (le_max_left _ _), ?_, ?_⟩
  · rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) hP).trans hp.2.2.1)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hA).trans ha.2.2.1)
  · rw [mul_add]
    exact add_le_add (hp.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP))
      (ha.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA))


/-- Corollary 5.2 composed with Theorem 5.1. `D` indexes operand
pairs and `J` indexes output entries. The outer expectation `F` averages
the conditional second moment over the input ensemble. -/
theorem gemm_ensemble {Ω D J : Type*} [Fintype J]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : (D → ℝ) →ₗ[ℝ] ℝ)
    (t : D → J → ErrorTree Ω) (ht : ∀ d j, (t d j).valid E)
    {P A l₁ u₁ l₂ u₂ : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hp : ComparableAt (F (fun d => ∑ j, (t d j).products E)) P l₁ u₁)
    (ha : ComparableAt (F (fun d => ∑ j, (t d j).accumulations E)) A l₂ u₂) :
    ComparableAt (F (fun d => E (fun w => ∑ j, (t d j).error w ^ 2)))
      (P+A) (min l₁ l₂) (max u₁ u₂) := by
  have h := gemm_scale hP hA hp ha
  rw [← map_add] at h
  have he : (fun d => E (fun w => ∑ j, (t d j).error w ^ 2)) =
      (fun d => ∑ j, (t d j).products E) + (fun d => ∑ j, (t d j).accumulations E) := by
    ext d
    exact gemm_mse _ (ht d)
  rw [he]
  exact h

/-- Proposition 5.4. Eliminate the common positive dimension scale S
from the error numerator X and cancellation-free denominator D. -/
theorem squared_ratio {X D S u l₁ b₁ l₂ b₂ : ℝ}
    (hs : 0 < S) (hx : ComparableAt X (u^2*S) l₁ b₁)
    (hd : ComparableAt D S l₂ b₂) :
    ComparableAt (X / D) (u^2) (l₁/b₂) (b₁/l₂) := by
  have hD := lt_of_lt_of_le (mul_pos hd.1 hs) hd.2.2.1
  refine ⟨div_pos hx.1 hd.2.1, div_pos hx.2.1 hd.1, ?_, ?_⟩
  · rw [le_div_iff₀ hD]
    calc
      _ ≤ l₁ / b₂ * u ^ 2 * (b₂ * S) :=
        mul_le_mul_of_nonneg_left hd.2.2.2
          (mul_nonneg (div_pos hx.1 hd.2.1).le (sq_nonneg _))
      _ = l₁ * (u ^ 2 * S) := by
        have := hd.2.1
        field_simp
        ring
      _ ≤ X := hx.2.2.1
  · rw [div_le_iff₀ hD]
    calc
      X ≤ b₁ * (u ^ 2 * S) := hx.2.2.2
      _ = b₁ / l₂ * u ^ 2 * (l₂ * S) := by
        have := hd.1
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd.2.2.1
          (mul_nonneg (div_pos hx.2.1 hd.1).le (sq_nonneg _))

theorem rms_ratio {X D S u l₁ b₁ l₂ b₂ : ℝ}
    (hs : 0 < S) (hu : 0 ≤ u) (hx : ComparableAt X (u^2*S) l₁ b₁)
    (hd : ComparableAt D S l₂ b₂) :
    ComparableAt (Real.sqrt (X / D)) u (Real.sqrt (l₁/b₂)) (Real.sqrt (b₁/l₂)) := by
  have h := squared_ratio hs hx hd
  refine ⟨Real.sqrt_pos.mpr h.1, Real.sqrt_pos.mpr h.2.1, ?_, ?_⟩
  · simpa [Real.sqrt_mul h.1.le, Real.sqrt_sq hu] using Real.sqrt_le_sqrt h.2.2.1
  · simpa [Real.sqrt_mul h.2.1.le, Real.sqrt_sq hu] using Real.sqrt_le_sqrt h.2.2.2

/-- Appendix 1.1, equation (20). -/
theorem crossover (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    (1/2:ℝ) * ((p + a * (2*p/a)) / (p + a * (2*p/a)/2)) = 3/4 := by
  rw [mul_div_cancel₀ _ ha.ne']
  field_simp
  ring

end Comparison

section Weights

/-- Exchange argument of Proposition 4.4. The smaller weight belongs
at the greater depth in a minimum-cost assignment. -/
theorem weight_exchange (w v d e : ℝ) (hw : w ≤ v) (hd : d ≤ e) :
    w*e + v*d ≤ w*d + v*e := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hd)]

/-- Cost of expanding a merged symbol at depth d. -/
theorem merge_cost (w v d : ℝ) : w*(d+1) + v*(d+1) = (w+v)*d + (w+v) := by
  ring

namespace Tree

def external (d : ℕ) : Tree → ℝ
  | leaf w => w * d
  | node l r => l.external (d+1) + r.external (d+1)

theorem one_leaf (t : Tree) (h : t.leaves = 1) : ∃ w, t = leaf w := by
  cases t with
  | leaf w => exact ⟨w, rfl⟩
  | node l r =>
    rw [leaves] at h
    have := l.leaves_pos
    have := r.leaves_pos
    omega

theorem two_leaves (t : Tree) (h : t.leaves = 2) : t.external 0 = t.value := by
  cases t with
  | leaf w => simp [leaves] at h
  | node l r =>
    rw [leaves] at h
    have := l.leaves_pos
    have := r.leaves_pos
    obtain ⟨a, rfl⟩ := l.one_leaf (by omega)
    obtain ⟨b, rfl⟩ := r.one_leaf (by omega)
    simp [external, value]

end Tree

def binaryEntropy (p q : ℝ) : ℝ := -(p * Real.log p + q * Real.log q) / Real.log 2

/-- Proposition 4.4, boundary obstruction. If a zero variance leaf must
be kept in a full two-leaf tree, the stated strict upper bound fails.
Use the weights (1,0), with W = 1 and binary entropy zero.
Mathlib uses log 0 = 0, consistent with the entropy convention 0 log 0 = 0. -/
theorem zero_weight_obstruction :
    (∃ t : Tree, t.leaves = 2 ∧ t.value = 1) ∧
    ∀ t : Tree, t.leaves = 2 → t.value = 1 →
      ¬ t.external 0 < 1 * (binaryEntropy 1 0 + 1) := by
  refine ⟨⟨.node (.leaf 1) (.leaf 0), by simp [Tree.leaves, Tree.value]⟩, ?_⟩
  intro t ht hv
  rw [t.two_leaves ht, hv]
  simp [binaryEntropy]

end Weights
end Atlas.Trees
