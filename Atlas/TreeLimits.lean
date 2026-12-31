import Atlas.Trees
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reduction trees on probability spaces

Fix the input first. All integrals in the node and tree lemmas are over rounding
draws. The pre-rounding σ-algebra can vary by node. Square integrability is
explicit so that the Bochner integral identities describe finite moments.
-/

noncomputable section
namespace Atlas.Trees

section Analytic
open Filter Finset MeasureTheory ProbabilityTheory Asymptotics

section Rounding
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y z v : Ω → ℝ}

/-- Definition 3.1, at a fixed input. The independence needed is that of
the two child errors, measurable functions of disjoint subtree draws. -/
structure ConditionalNode (μ : Measure Ω) (x y z v : Ω → ℝ)  : Prop where
  independent : IndepFun x y μ
  finite : MemLp z 2 μ
  moments : ∃ m, m ≤ mΩ ∧ StronglyMeasurable[m] (x + y) ∧
    μ[z | m] =ᵐ[μ] 0 ∧ μ[fun w => z w ^ 2 | m] =ᵐ[μ] v

omit [IsProbabilityMeasure μ] in
/-- A square-integrable sum, retaining the cross term. -/
theorem integral_square_sum (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    (∫ w, ((x + y) w)^2 ∂μ) =
      (∫ w, x w ^ 2 ∂μ) + (∫ w, y w ^ 2 ∂μ) + 2 * ∫ w, (x * y) w ∂μ := by
  have he (w : Ω) : ((x + y) w)^2 = (x w ^ 2 + y w ^ 2) + 2 * (x * y) w := by
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  simp_rw [he]
  have i : Integrable (fun w => x w ^ 2 + y w ^ 2) μ := hx.integrable_sq.add hy.integrable_sq
  rw [integral_add i
    ((hx.integrable_mul hy).const_mul _), integral_add hx.integrable_sq hy.integrable_sq,
    integral_const_mul]

/-- Theorem 3.2. Pull the inherited error out of the conditional
expectation before taking the integral. No arbitrary test functions are needed. -/
theorem conditional_recurrence
    (h : ConditionalNode μ x y z v) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (ex : ∫ w, x w ∂μ = 0) (ey : ∫ w, y w ∂μ = 0) :
    (∫ w, (x + y + z) w ∂μ) = 0 ∧
    (∫ w, (x + y + z) w ^ 2 ∂μ) =
      (∫ w, x w ^ 2 ∂μ) + (∫ w, y w ^ 2 ∂μ) + ∫ w, v w ∂μ := by
  have ix := hx.integrable one_le_two
  have iy := hy.integrable one_le_two
  have iz := h.finite.integrable one_le_two
  obtain ⟨m,sub,known,fresh,second⟩ := h.moments
  letI := mΩ
  have ez : (∫ w, z w ∂μ) = 0 := by
    rw [← integral_condExp sub, integral_congr_ae fresh]
    simp
  have ev : (∫ w, z w ^ 2 ∂μ) = ∫ w, v w ∂μ := by
    rw [← integral_condExp sub, integral_congr_ae second]
  have cross : (∫ w, ((x + y) * z) w ∂μ) = 0 := by
    have hp := condExp_mul_of_stronglyMeasurable_left known
      ((hx.add hy).integrable_mul h.finite) iz
    rw [← integral_condExp sub, integral_congr_ae hp]
    have hz : (x + y) * μ[z | m] =ᵐ[μ] 0 := by
      filter_upwards [fresh] with w hw
      simp [hw]
    rw [integral_congr_ae hz]
    simp
  have pair : (∫ w, (x * y) w ∂μ) = 0 := by
    rw [h.independent.integral_mul_of_integrable ix iy, ex, zero_mul]
  constructor
  · rw [integral_add' (ix.add iy) iz, integral_add' ix iy, ex, ey, ez, add_zero, add_zero]
  · rw [integral_square_sum (hx.add hy) h.finite, integral_square_sum hx hy,
      cross, pair, ev, mul_zero, add_zero, add_zero]

namespace ErrorTree

/-- Exact leaves are represented by the zero function. A product leaf is
required to be centered and square-integrable. -/
def conditioned (μ : Measure Ω) : ErrorTree Ω → Prop
  | leaf e => MemLp e 2 μ ∧ (∫ w, e w ∂μ) = 0
  | join z v l r => l.conditioned μ ∧ r.conditioned μ ∧
      ConditionalNode μ l.error r.error z v

def productVariance (μ : Measure Ω) : ErrorTree Ω → ℝ
  | leaf e => ∫ w, e w ^ 2 ∂μ
  | join _ _ l r => l.productVariance μ + r.productVariance μ

def accumulationVariance (μ : Measure Ω) : ErrorTree Ω → ℝ
  | leaf _ => 0
  | join _ v l r => l.accumulationVariance μ + r.accumulationVariance μ + ∫ w, v w ∂μ

theorem conditional_total (t : ErrorTree Ω) (h : t.conditioned μ) :
    MemLp t.error 2 μ ∧ (∫ w, t.error w ∂μ) = 0 ∧
    (∫ w, t.error w ^ 2 ∂μ) = t.productVariance μ + t.accumulationVariance μ := by
  induction t with
  | leaf e => exact ⟨h.1, h.2, (add_zero _).symm⟩
  | join z v l r il ir =>
    obtain ⟨hl,hr,hv⟩ := h
    obtain ⟨xl,el,vl⟩ := il hl
    obtain ⟨xr,er,vr⟩ := ir hr
    obtain ⟨ec,vc⟩ := conditional_recurrence hv xl xr el er
    refine ⟨(xl.add xr).add hv.finite, ec, ?_⟩
    rw [error, productVariance, accumulationVariance, vc, vl, vr]
    ring

end ErrorTree

/-- Theorem 5.1. Entries can share rounding draws. -/
theorem conditional_gemm {J : Type*} [Fintype J] (t : J → ErrorTree Ω)
    (h : ∀ j, (t j).conditioned μ) :
    (∫ w, ∑ j, (t j).error w ^ 2 ∂μ) =
      (∑ j, (t j).productVariance μ) + ∑ j, (t j).accumulationVariance μ := by
  rw [integral_finset_sum _ (fun j _ => ((t j).conditional_total (h j)).1.integrable_sq),
    ← sum_add_distrib]
  exact sum_congr rfl fun j _ => ((t j).conditional_total (h j)).2.2

/-- Corollary 5.2. The rounding measure is fixed across operands.
The resulting constants use only the four bounds in Assumption 1. -/
theorem conditional_ensemble {D J : Type*} [MeasurableSpace D] [Fintype J]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (t : D → J → ErrorTree Ω)
    (ht : ∀ d j, (t d j).conditioned μ)
    (ip : Integrable (fun d => ∑ j, (t d j).productVariance μ) ρ)
    (ia : Integrable (fun d => ∑ j, (t d j).accumulationVariance μ) ρ)
    {P A l₁ u₁ l₂ u₂ : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hp : ComparableAt (∫ d, ∑ j, (t d j).productVariance μ ∂ρ) P l₁ u₁)
    (ha : ComparableAt (∫ d, ∑ j, (t d j).accumulationVariance μ ∂ρ) A l₂ u₂) :
    ComparableAt (∫ d, ∫ w, ∑ j, (t d j).error w ^ 2 ∂μ ∂ρ)
      (P + A) (min l₁ l₂) (max u₁ u₂) := by
  simp_rw [fun d => conditional_gemm _ (ht d)]
  rw [integral_add ip ia]
  exact gemm_scale hP hA hp ha

end Rounding

namespace Tree

/-- Equations (8) and (16) with a genuine relative big-O term. The factor
is chosen as zero when the leading cost vanishes, including exact summation. -/
theorem homogeneous_asymptotic {J : Type*} {f : Filter J}
    (t : J → Tree) (c ν u : J → ℝ) (B : ℝ)
    (hc : ∀ j, 0 ≤ c j) (hν : ∀ j, 0 ≤ ν j) (hb : ∀ᶠ j in f, ν j ≤ B)
    (hu : Tendsto (fun j => (t j).height * u j ^ 2) f (nhds (0:ℝ))) :
    ∃ ε : J → ℝ, ε =O[f] (fun j => (t j).height * u j ^ 2) ∧
      ∀ j, (t j).variance (c j) (ν j * u j ^ 2) =
        (t j).leading (c j) (ν j * u j ^ 2) * (1 + ε j) := by
  let d := fun j => (t j).height * u j ^ 2
  let a := fun j => ν j * u j ^ 2
  let L := fun j => (t j).leading (c j) (a j)
  let V := fun j => (t j).variance (c j) (a j)
  have ha (j) : 0 ≤ a j := mul_nonneg (hν j) (sq_nonneg _)
  refine ⟨fun j => (V j - L j) / L j, IsBigO.of_bound (2 * B) ?_, ?_⟩
  · have small : Tendsto (fun j => 2 * B * d j) f (nhds 0) := by
      simpa using hu.const_mul (2 * B)
    filter_upwards [hb, small.eventually (gt_mem_nhds zero_lt_one)] with j bj sj
    have dj : 0 ≤ d j := by unfold d; positivity
    have ub : 2 * (t j).height * a j ≤ 2 * B * d j := by
      calc
        _ = 2 * ν j * d j := by unfold a d; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) dj
    obtain ⟨lo,hi⟩ := (t j).relative_error (hc j) (ha j) (ub.trans sj.le)
    have ll : 0 ≤ L j := ((t j).sandwich (hc j) (ha j)).1
    change ‖(V j - L j) / L j‖ ≤ 2 * B * ‖d j‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg dj, abs_of_nonneg (div_nonneg lo ll)]
    rcases ll.eq_or_lt with h | h
    · rw [← h, div_zero]
      exact (mul_nonneg (by positivity : 0 ≤ (2:ℝ) * (t j).height) (ha j)).trans ub
    · exact (div_le_iff₀ h).mpr (hi.trans (mul_le_mul_of_nonneg_right ub ll))
  · intro j
    change V j = L j * (1 + (V j - L j) / L j)
    obtain ⟨ll,lv,vl⟩ := (t j).sandwich (hc j) (ha j)
    change L j ≤ V j at lv
    change V j ≤ _ * L j at vl
    by_cases h : L j = 0
    · rw [h, mul_zero] at vl
      rw [h, zero_mul]
      exact le_antisymm vl (h ▸ lv)
    · rw [mul_add, mul_one, mul_div_cancel₀ _ h]
      ring

end Tree

/-- Appendix 1.1. In log coordinates t = log k the local exponent
is the derivative of the logarithm of the RMS model. -/
theorem logarithmic_rms_derivative (p a k : ℝ) (hp : 0 < p) (ha : 0 < a) (hk : 0 < k) :
    HasDerivAt (fun t => Real.log (Real.sqrt (p * Real.exp t + a * Real.exp t ^ 2 / 2)))
      ((1/2:ℝ) * ((p + a * k) / (p + a * k / 2))) (Real.log k) := by
  have h := (hasDerivAt_id' (Real.log k)).exp
  have g := (h.const_mul p).add (((h.pow 2).const_mul a).div_const 2)
  have hpos : 0 < p * Real.exp (Real.log k) + a * Real.exp (Real.log k) ^ 2 / 2 := by
    positivity
  have hd := (g.sqrt hpos.ne').log (Real.sqrt_pos.mpr hpos).ne'
  simp only [Real.exp_log hk, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  convert hd using 1
  have hv : 0 < p * k + a * k ^ 2 / 2 := by positivity
  rw [div_div, mul_assoc (2:ℝ) (Real.sqrt _), ← pow_two, Real.sq_sqrt hv.le]
  field_simp
  ring

/-- Appendix 1.3. Each unordered pair is counted once, with smaller
index i and larger index j. Cross moments need not vanish. -/
theorem covariance_expansion {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (x : ℕ → Ω → ℝ) (n : ℕ) :
    mse E (∑ j ∈ range n, x j) =
      (∑ j ∈ range n, mse E (x j)) +
        2 * ∑ j ∈ range n, ∑ i ∈ range j, E (fun w => x i w * x j w) := by
  induction n with
  | zero => simp [mse]; exact map_zero E
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, mse_split, ih]
    have he : (fun w => (∑ j ∈ range n, x j) w * x n w) =
        ∑ j ∈ range n, (fun w => x j w * x n w) := by
      ext w
      simp [sum_apply, sum_mul]
    rw [he, map_sum]
    ring

namespace Tree

/-- Uniform bounds on chain costs. Lower bounds apply from two leaves. -/
theorem chain_growth (n : ℕ) :
    (chain n).path ≤ (n+1)^2 ∧ (chain n).sizesSq ≤ (n+1)^3 ∧
    (0 < n → (n+1)^2 ≤ 2 * (chain n).path ∧ (n+1)^3 ≤ 6 * (chain n).sizesSq) := by
  obtain ⟨_,hp,hs⟩ := chain_cost n
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  intro hn
  constructor <;> nlinarith [Nat.one_le_pow 2 n hn, Nat.one_le_pow 3 n hn]

/-- Both cost estimates are valid even for a singleton block or a single block. -/
theorem blocked_growth (m n : ℕ) (hk : 2 ≤ (m+1) * (n+1)) :
    let k := (m+1) * (n+1)
    let p := max (k * (m+1)) (k * (n+1))
    let s := max (k * (m+1)^2 * (n+1)) (k * (n+1)^2)
    let t := substitute (chain n) (chain m)
    (p ≤ 6 * t.path ∧ t.path ≤ 2 * p) ∧
    (s ≤ 6 * t.sizesSq ∧ t.sizesSq ≤ 2 * s) := by
  dsimp only
  rw [(blocked_cost m n).1, (blocked_cost m n).2]
  obtain ⟨mp,ms,ml⟩ := chain_growth m
  obtain ⟨np,ns,nl⟩ := chain_growth n
  have any : 0 < m ∨ 0 < n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h.1, Nat.eq_zero_of_le_zero h.2] at hk
  have ub (x y a b : ℕ) (hx : x ≤ a) (hy : y ≤ b) : x + y ≤ 2 * max b a := by
    rw [two_mul]
    exact Nat.add_le_add (hx.trans (le_max_right _ _)) (hy.trans (le_max_left _ _))
  have pl : (m+1)*(n+1)*(m+1) ≤ 6 * ((m+1)*(chain n).path + (n+1)*(chain m).path) := by
    by_cases h : 0 < m
    · nlinarith [Nat.mul_le_mul_left (n+1) (ml h).1]
    · have e : m = 0 := by omega
      have hn := (nl (any.resolve_left h)).1
      rw [e]
      nlinarith
  have pr : (m+1)*(n+1)*(n+1) ≤ 6 * ((m+1)*(chain n).path + (n+1)*(chain m).path) := by
    by_cases h : 0 < n
    · nlinarith [Nat.mul_le_mul_left (m+1) (nl h).1]
    · have e : n = 0 := by omega
      have hm := (ml (any.resolve_right h)).1
      rw [e]
      nlinarith
  have sl : (m+1)*(n+1)*(m+1)^2*(n+1) ≤
      6 * ((m+1)*(chain n).sizesSq + (n+1)^2*(chain m).sizesSq) := by
    by_cases h : 0 < m
    · nlinarith [Nat.mul_le_mul_left ((n+1)^2) (ml h).2]
    · have e : m = 0 := by omega
      have hn := (nl (any.resolve_left h)).2
      rw [e]
      nlinarith
  have sr : (m+1)*(n+1)*(n+1)^2 ≤
      6 * ((m+1)*(chain n).sizesSq + (n+1)^2*(chain m).sizesSq) := by
    by_cases h : 0 < n
    · nlinarith [Nat.mul_le_mul_left (m+1) (nl h).2]
    · have e : n = 0 := by omega
      have hm := (ml (any.resolve_right h)).2
      rw [e]
      nlinarith
  refine ⟨⟨max_le pl pr, ub _ _ _ _ ?_ ?_⟩, ⟨max_le sl sr, ub _ _ _ _ ?_ ?_⟩⟩
  · nlinarith [Nat.mul_le_mul_left (m+1) np]
  · nlinarith [Nat.mul_le_mul_left (n+1) mp]
  · nlinarith [Nat.mul_le_mul_left (m+1) ns]
  · nlinarith [Nat.mul_le_mul_left ((n+1)^2) ms]

/-- A comparison by fixed constants preserves the larger logarithmic exponent. -/
theorem max_rms_limit {J : Type*} {f : Filter J} {K X U V : J → ℝ} {r s : ℝ}
    (hk : Tendsto K f atTop)
    (hu : Tendsto (fun j => Real.log (U j) / Real.log (K j)) f (nhds r))
    (hv : Tendsto (fun j => Real.log (V j) / Real.log (K j)) f (nhds s))
    (hb : ∀ᶠ j in f, 0 < U j ∧ 0 < V j ∧
      max (U j) (V j) ≤ 6 * X j ∧ X j ≤ 2 * max (U j) (V j)) :
    Tendsto (fun j => (Real.log (X j) / Real.log (K j)) / 2) f (nhds (max r s / 2)) := by
  have hm : Tendsto (fun j => Real.log (max (U j) (V j)) / Real.log (K j))
      f (nhds (max r s)) := by
    apply (hu.max hv).congr'
    filter_upwards [hb,hk.eventually (eventually_gt_atTop 1)] with j h k
    have l := (Real.log_pos k).le
    rcases le_total (U j) (V j) with e | e
    · rw [max_eq_right e, max_eq_right (div_le_div_of_nonneg_right
        (Real.log_le_log h.1 e) l)]
    · rw [max_eq_left e, max_eq_left (div_le_div_of_nonneg_right
        (Real.log_le_log h.2.1 e) l)]
  have hc (c : ℝ) : Tendsto (fun j => Real.log c / Real.log (K j)) f (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hk)
  have lo := hm.sub (hc 6)
  have hi := (hc 2).add hm
  rw [sub_zero] at lo
  rw [zero_add] at hi
  apply Tendsto.div_const _ 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [hb,hk.eventually (eventually_gt_atTop 1)] with j h k
    have p := lt_of_lt_of_le h.1 (le_max_left _ (V j))
    have q : 0 < X j := by linarith [h.2.2.1]
    have g := Real.log_le_log p h.2.2.1
    rw [Real.log_mul (by norm_num) q.ne'] at g
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos k).le
  · filter_upwards [hb,hk.eventually (eventually_gt_atTop 1)] with j h k
    have p := lt_of_lt_of_le h.1 (le_max_left _ (V j))
    have q : 0 < X j := by linarith [h.2.2.1]
    have g := Real.log_le_log q h.2.2.2
    rw [Real.log_mul (by norm_num) p.ne'] at g
    rw [← add_div]
    exact div_le_div_of_nonneg_right g (Real.log_pos k).le

/-- Equation (10) and Proposition 4.2. Let k = (m+1)(n+1) tend to
infinity and let the actual block sizes satisfy log(n+1)/log k → β.
Both endpoints are included. No exact equality with a real power is needed. -/
theorem blocked_exponents {J : Type*} {f : Filter J} (m n : J → ℕ) (β : ℝ)
    (hk : Tendsto (fun j => ((m j + 1 : ℕ) : ℝ) * ((n j + 1 : ℕ) : ℝ)) f atTop)
    (hb : Tendsto (fun j => Real.log (n j + 1 : ℕ) /
      Real.log (((m j + 1 : ℕ) : ℝ) * ((n j + 1 : ℕ) : ℝ))) f (nhds β)) :
    let t := fun j => substitute (chain (n j)) (chain (m j))
    Tendsto (fun j => (t j).exponentAt) f (nhds (max (2-β) (1+β) / 2)) ∧
    Tendsto (fun j => Real.log (t j).sizesSq / Real.log (t j).leaves / 2)
      f (nhds (max (3-β) (1+2*β) / 2)) := by
  let A := fun j => ((m j + 1 : ℕ) : ℝ)
  let B := fun j => ((n j + 1 : ℕ) : ℝ)
  let K := fun j => A j * B j
  let t := fun j => substitute (chain (n j)) (chain (m j))
  have ha (j) : 0 < A j := by unfold A; positivity
  have hn (j) : 0 < B j := by unfold B; positivity
  have he (j) : ((t j).leaves : ℝ) = K j := by
    unfold t K A B
    rw [(substitute_cost _ _).1, (chain_cost _).1, (chain_cost _).1, Nat.cast_mul]
  have gl : ∀ᶠ j in f, 1 < K j := hk.eventually (eventually_gt_atTop 1)
  have ratios (j) (hj : 1 < K j) :
      Real.log (A j) / Real.log (K j) = 1 - Real.log (B j) / Real.log (K j) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add_div, ← Real.log_mul (ha j).ne' (hn j).ne']
    exact div_self (Real.log_pos hj).ne'
  have lk (j) (hj : 1 < K j) : Real.log (K j) / Real.log (K j) = 1 :=
    div_self (Real.log_pos hj).ne'
  have both : ∀ᶠ j in f, (max (K j * A j) (K j * B j) ≤ 6 * (t j).path ∧
      ((t j).path:ℝ) ≤ 2 * max (K j * A j) (K j * B j)) ∧
      (max (K j * A j^2 * B j) (K j * B j^2) ≤ 6 * (t j).sizesSq ∧
      ((t j).sizesSq:ℝ) ≤ 2 * max (K j * A j^2 * B j) (K j * B j^2)) := by
    filter_upwards [hk.eventually (eventually_ge_atTop 2)] with j hj
    unfold K A B t
    have h' : 2 ≤ (m j+1)*(n j+1) := by exact_mod_cast hj
    exact_mod_cast blocked_growth (m j) (n j) h'
  change Tendsto (fun j => Real.log (t j).path / Real.log (t j).leaves / 2) _ _ ∧
    Tendsto (fun j => Real.log (t j).sizesSq / Real.log (t j).leaves / 2) _ _
  simp_rw [he]
  change Tendsto (fun j => Real.log (B j) / Real.log (K j)) f (nhds β) at hb
  change Tendsto K f atTop at hk
  constructor
  · refine max_rms_limit (U := fun j => K j * A j) (V := fun j => K j * B j) hk ?_ ?_ ?_
    · apply (tendsto_const_nhds.sub hb).congr'
      filter_upwards [gl] with j hj
      rw [Real.log_mul (by linarith : K j ≠ 0) (ha j).ne', add_div, lk j hj, ratios j hj]
      ring
    · apply (tendsto_const_nhds.add hb).congr'
      filter_upwards [gl] with j hj
      rw [Real.log_mul (by linarith : K j ≠ 0) (hn j).ne', add_div, lk j hj]
    · exact both.mono fun j h => ⟨mul_pos (mul_pos (ha j) (hn j)) (ha j),
        mul_pos (mul_pos (ha j) (hn j)) (hn j), h.1⟩
  · refine max_rms_limit (U := fun j => K j * A j^2 * B j)
      (V := fun j => K j * B j^2) hk ?_ ?_ ?_
    · apply (tendsto_const_nhds.sub hb).congr'
      filter_upwards [gl] with j hj
      have pa := ha j
      have pb := hn j
      have pk : 0 < K j := by linarith
      rw [Real.log_mul (by positivity : K j * A j ^ 2 ≠ 0) pb.ne', Real.log_mul pk.ne' (by positivity),
        Real.log_pow, Nat.cast_ofNat, add_div, add_div, mul_div_assoc, lk j hj, ratios j hj]
      ring
    · apply (tendsto_const_nhds.add (hb.const_mul 2)).congr'
      filter_upwards [gl] with j hj
      have pb := hn j
      rw [Real.log_mul (by linarith : K j ≠ 0) (by positivity), Real.log_pow,
        Nat.cast_ofNat, add_div, mul_div_assoc, lk j hj]
    · filter_upwards [both] with j h
      have pa := ha j
      have pb := hn j
      have pk : 0 < K j := mul_pos pa pb
      exact ⟨by positivity, by positivity, h.2⟩

end Tree

section RandomInputs

variable {Ω I J V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {d a : ℝ} {x : I × Bool → Ω → ℝ}

/-- One output entry of AB. At index i, false selects A and true selects B.
The copies only need the indicated common moments, with d = τ² and a = 𝔼|X|. -/
structure IndependentDot (μ : Measure Ω) (x : I × Bool → Ω → ℝ) (d a : ℝ) : Prop where
  independent : iIndepFun x μ
  measurable : ∀ i, Measurable (x i)
  finite : ∀ i, MemLp (x i) 2 μ
  centered : ∀ i, (∫ w, x i w ∂μ) = 0
  square : ∀ i, (∫ w, x i w ^ 2 ∂μ) = d
  absolute : ∀ i, (∫ w, |x i w| ∂μ) = a

def dotTerm (x : I × Bool → Ω → ℝ) (i : I) : Ω → ℝ :=
  x (i,false) * x (i,true)

/-- Product moments follow from independence of the two entries. -/
theorem dot_moments (h : IndependentDot μ x d a) (i : I) :
    MemLp (dotTerm x i) 2 μ ∧
    (∫ w, dotTerm x i w ∂μ) = 0 ∧
    (∫ w, dotTerm x i w ^ 2 ∂μ) = d^2 ∧
    (∫ w, |dotTerm x i w| ∂μ) = a^2 := by
  have hind := h.independent.indepFun (show (i,false) ≠ (i,true) by simp)
  have il := (h.finite (i,false)).integrable one_le_two
  have ir := (h.finite (i,true)).integrable one_le_two
  have sq : Measurable (fun t : ℝ => t^2) := measurable_id'.pow_const _
  have ab : Measurable (fun t : ℝ => |t|) := continuous_abs.measurable
  have hs := hind.comp sq sq
  have ha := hind.comp ab ab
  have sl := (h.finite (i,false)).integrable_sq
  have sr := (h.finite (i,true)).integrable_sq
  have eq : (fun w => dotTerm x i w ^ 2) =
      (fun w => x (i,false) w ^ 2) * (fun w => x (i,true) w ^ 2) := by
    ext w
    simp [dotTerm, mul_pow]
  have ea : (fun w => |dotTerm x i w|) =
      (fun w => |x (i,false) w|) * (fun w => |x (i,true) w|) := by
    ext w
    simp [dotTerm, abs_mul]
  have sm : AEStronglyMeasurable (dotTerm x i) μ :=
    ((h.measurable (i,false)).mul (h.measurable (i,true))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq sm, eq, ea]
  refine ⟨hs.integrable_mul sl sr, ?_, ?_, ?_⟩
  · unfold dotTerm
    rw [hind.integral_mul_of_integrable il ir, h.centered, zero_mul]
  · have hh := hs.integral_mul_of_integrable sl sr
    simpa only [Function.comp_def, h.square, pow_two d] using hh
  · have hh := ha.integral_mul_of_integrable il.abs ir.abs
    simpa only [Function.comp_def, h.absolute, pow_two] using hh

/-- Distinct dot-product summands use disjoint sets of coordinates. -/
theorem dot_cross [DecidableEq I] (h : IndependentDot μ x d a) (i j : I) :
    (∫ w, dotTerm x i w * dotTerm x j w ∂μ) = (if i = j then d^2 else 0) ∧
    (∫ w, |dotTerm x i w| * |dotTerm x j w| ∂μ) = (if i = j then d^2 else a^4) := by
  obtain ⟨li,ci,si,ai⟩ := dot_moments h i
  by_cases e : i = j
  · subst j
    simpa only [if_true, ← pow_two, sq_abs] using And.intro si si
  obtain ⟨lj,cj,_,aj⟩ := dot_moments h j
  have ij : IndepFun (dotTerm x i) (dotTerm x j) μ :=
    h.independent.indepFun_mul_mul h.measurable (i,false) (i,true) (j,false) (j,true)
      (by simp [e]) (by simp [e]) (by simp [e]) (by simp [e])
  have il := li.integrable one_le_two
  have ir := lj.integrable one_le_two
  have ab : Measurable (fun t : ℝ => |t|) := continuous_abs.measurable
  rw [if_neg e, if_neg e]
  constructor
  · exact (ij.integral_mul_of_integrable il ir).trans (by rw [ci, zero_mul])
  · refine ((ij.comp ab ab).integral_mul_of_integrable il.abs ir.abs).trans ?_
    simp only [Function.comp_def, ai, aj]
    ring

omit [IsProbabilityMeasure μ] in
/-- An arbitrary finite subtotal with a common diagonal and off-diagonal
moment. Integrability of all products follows from square integrability. -/
theorem subtotal_integral [DecidableEq I] (s : Finset I) (y : I → Ω → ℝ) (D E : ℝ)
    (hy : ∀ i, MemLp (y i) 2 μ)
    (hm : ∀ i j, (∫ w, y i w * y j w ∂μ) = if i = j then D else E) :
    (∫ w, (∑ i ∈ s, y i w)^2 ∂μ) = s.card * D + s.card * ((s.card : ℝ) - 1) * E := by
  have hp (i j) : Integrable (fun w => y i w * y j w) μ := (hy i).integrable_mul (hy j)
  have hg (i) := integrable_finset_sum s (fun j _ => hp i j)
  have row (i) (hi : i ∈ s) : (∫ w, ∑ j ∈ s, y i w * y j w ∂μ) =
      D - E + s.card * E := by
    rw [integral_finset_sum s (fun j _ => hp i j)]
    have he (j) : (∫ w, y i w * y j w ∂μ) = (if i = j then D-E else 0) + E := by
      rw [hm]
      split <;> ring
    simp [he, sum_add_distrib, hi]
  simp only [pow_two, sum_mul]
  simp only [mul_sum]
  rw [integral_finset_sum s (fun i _ => hg i), sum_congr rfl row, sum_const, nsmul_eq_mul]
  ring

variable [Fintype J] [Fintype I] [Fintype V]

def partialScale (x : J → I × Bool → Ω → ℝ) (S : V → Finset I) (w : Ω) : ℝ :=
  ∑ j, ∑ v, (∑ i ∈ S v, dotTerm (x j) i w)^2

def absoluteScale (x : J → I × Bool → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ j, (∑ i, |dotTerm (x j) i w|)^2

/-- Equation (19) for the exact partial matrices and the denominator
moment of Proposition 5.4. Output entries may share operands. -/
theorem matrix_scales (x : J → I × Bool → Ω → ℝ) (S : V → Finset I)
    (h : ∀ j, IndependentDot μ (x j) d a) :
    (∫ w, partialScale x S w ∂μ) =
      (Fintype.card J : ℝ) * (∑ v, (S v).card : ℕ) * d^2 ∧
    (∫ w, absoluteScale x w ∂μ) =
      (Fintype.card J : ℝ) * (Fintype.card I * d^2 +
        Fintype.card I * ((Fintype.card I : ℝ) - 1) * a^4) := by
  classical
  have l (j i) := (dot_moments (h j) i).1
  have ps (j v) := (memLp_finset_sum (S v) (fun i _ => l j i)).integrable_sq
  have ds (j) := (memLp_finset_sum univ (fun i _ => (l j i).abs)).integrable_sq
  constructor
  · have pe (j v) : (∫ w, (∑ i ∈ S v, dotTerm (x j) i w)^2 ∂μ) =
        (S v).card * d^2 := by
      simpa using subtotal_integral (S v) _ (d^2) 0 (l j)
        (fun i k => (dot_cross (h j) i k).1)
    unfold partialScale
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun v _ => ps j v))]
    simp_rw [fun j => integral_finset_sum univ (fun v _ => ps j v), pe]
    rw [sum_const, card_univ, nsmul_eq_mul, ← sum_mul, Nat.cast_sum, mul_assoc]
  · have de (j) := subtotal_integral univ (fun i w => |dotTerm (x j) i w|) (d^2) (a^4)
      (μ := μ) (fun i => (l j i).abs) (fun i k => (dot_cross (h j) i k).2)
    unfold absoluteScale
    have ih (j) : Integrable (fun w => (∑ i, |dotTerm (x j) i w|)^2) μ := ds j
    rw [integral_finset_sum _ (fun j _ => ih j)]
    simp_rw [de]
    rw [sum_const, card_univ, card_univ, nsmul_eq_mul]

end RandomInputs

/-- Sequential accumulation nodes have supports of lengths 2 through n+1. -/
def seqSupport (n : ℕ) (i : Fin n) : Finset (Fin (n+1)) := Iic i.succ

theorem seqSupport_path (n : ℕ) :
    (∑ i, (seqSupport n i).card) = (Tree.chain n).path := by
  simp only [seqSupport, Fin.card_Iic, Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1 + 1)]
  induction n with
  | zero => simp [Tree.chain, Tree.path]
  | succ n ih =>
    rw [sum_range_succ, ih, Tree.chain, Tree.path, (Tree.chain_cost n).1,
      Tree.leaves, Tree.path]
    omega

/-- Uniform dimension estimates. N counts output entries, k is the
inner dimension, and L counts total leaf depth. -/
theorem forward_bounds {N k L d a u X D lo hi : ℝ}
    (hn : 0 < N) (hk : 1 ≤ k) (hl : k^2 ≤ 2 * L) (hu : L ≤ k^2)
    (hd : 0 < d) (ha : 0 < a) (hr : 0 ≤ u)
    (hx : ComparableAt X (u^2 * (N * L * d^2)) lo hi)
    (he : D = N * (k * d^2 + k * (k-1) * a^4)) :
    ComparableAt (Real.sqrt X / Real.sqrt D) u
      (Real.sqrt ((lo * d^2 / 2) / max (d^2) (a^4)))
      (Real.sqrt ((hi * d^2) / min (d^2) (a^4))) := by
  have kp : 0 < k := by linarith
  have h1 := hx.1
  have h2 := hx.2.1
  have s : 0 < N * k^2 := by positivity
  have nx : ComparableAt X (u^2 * (N * k^2)) (lo * d^2 / 2) (hi * d^2) := by
    refine ⟨by positivity, by positivity, ?_, ?_⟩
    · apply le_trans _ hx.2.2.1
      have h := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ lo * d^2 * u^2 * N)
      linarith
    · apply le_trans hx.2.2.2
      have h := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ hi * d^2 * u^2 * N)
      linarith
  have nd : ComparableAt D (N * k^2) (min (d^2) (a^4)) (max (d^2) (a^4)) := by
    rw [he]
    have z : 0 ≤ k * (k-1) := mul_nonneg kp.le (sub_nonneg.mpr hk)
    refine ⟨lt_min (by positivity) (by positivity), lt_max_of_lt_left (by positivity), ?_, ?_⟩
    · rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hn.le
      have p := mul_le_mul_of_nonneg_left (min_le_left (d^2) (a^4)) kp.le
      have q := mul_le_mul_of_nonneg_left (min_le_right (d^2) (a^4)) z
      linarith
    · rw [mul_left_comm (max _ _) N]
      apply mul_le_mul_of_nonneg_left _ hn.le
      have p := mul_le_mul_of_nonneg_left (le_max_left (d^2) (a^4)) kp.le
      have q := mul_le_mul_of_nonneg_left (le_max_right (d^2) (a^4)) z
      linarith
  have pos : 0 ≤ X := (mul_nonneg nx.1.le (mul_nonneg (sq_nonneg _) s.le)).trans nx.2.2.1
  rw [← Real.sqrt_div pos]
  exact rms_ratio s hr nx nd

/-- Proposition 5.4. X is the ensemble error second moment after
Corollary 5.2 with zero separate-product scale. The constants are
independent of both the output shape J and the inner dimension n+1.
For a single leaf the paper's internal-node scale is zero, so n > 0. -/
theorem sequential_rms {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype J] [Nonempty J] {n : ℕ} (hn : 0 < n)
    (x : J → Fin (n+1) × Bool → Ω → ℝ) {d a u X lo hi : ℝ}
    (h : ∀ j, IndependentDot μ (x j) d a) (hd : 0 < d) (ha : 0 < a) (hr : 0 ≤ u)
    (hx : ComparableAt X (u^2 * ∫ w, partialScale x (seqSupport n) w ∂μ) lo hi) :
    ComparableAt (Real.sqrt X / Real.sqrt (∫ w, absoluteScale x w ∂μ)) u
      (Real.sqrt ((lo * d^2 / 2) / max (d^2) (a^4)))
      (Real.sqrt ((hi * d^2) / min (d^2) (a^4))) := by
  obtain ⟨p,e⟩ := matrix_scales x (seqSupport n) h
  rw [p, seqSupport_path] at hx
  rw [Fintype.card_fin] at e
  obtain ⟨hu,_,hl⟩ := Tree.chain_growth n
  apply forward_bounds (N := Fintype.card J) (k := ((n+1:ℕ) : ℝ))
    (L := (Tree.chain n).path) _ _ _ _ hd ha hr hx e
  · exact_mod_cast (Fintype.card_pos (α := J))
  · exact_mod_cast (show 1 ≤ n+1 by omega)
  · exact_mod_cast (hl hn).1
  · exact_mod_cast hu
end Analytic

namespace Code
open Multiset

/-- Assign depths to a multiset of weights, retaining repeated weights. -/
def labels (s : Multiset (ℝ × ℕ)) := s.map Prod.fst

def quantum (d : ℕ) : ℝ := 1 / 2^d

def load (s : Multiset (ℝ × ℕ)) : ℝ := (s.map fun p => quantum p.2).sum

def price (s : Multiset (ℝ × ℕ)) : ℝ := (s.map fun p => p.1 * (p.2:ℝ)).sum

theorem labels_cons (a : ℝ) (d : ℕ) (s : Multiset (ℝ × ℕ)) :
    labels ((a,d) ::ₘ s) = a ::ₘ labels s := by simp [labels]

theorem load_cons (a : ℝ) (d : ℕ) (s : Multiset (ℝ × ℕ)) :
    load ((a,d) ::ₘ s) = quantum d + load s := by simp [load]

theorem price_cons (a : ℝ) (d : ℕ) (s : Multiset (ℝ × ℕ)) :
    price ((a,d) ::ₘ s) = a * d + price s := by simp [price]

theorem load_nonneg (s : Multiset (ℝ × ℕ)) : 0 ≤ load s := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := mem_map.mp hx
  unfold quantum
  positivity

/-- Rearrange a prescribed minimum weight to a deepest position. -/
theorem assign_min {s : Multiset (ℝ × ℕ)} {w : ℝ} {R : Multiset ℝ}
    (hl : labels s = w ::ₘ R) (hw : ∀ x ∈ R, w ≤ x) :
    ∃ d t, labels t = R ∧ (∀ p ∈ t, p.2 ≤ d) ∧
      load s = quantum d + load t ∧ w * d + price t ≤ price s ∧
      ∃ x, (x,d) ∈ s := by
  have hne : s ≠ 0 := by
    intro e
    rw [e] at hl
    simp [labels] at hl
  obtain ⟨⟨a,d⟩,h,hm⟩ := Multiset.exists_max_image Prod.snd hne
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem h
  have hm' (p) (hp : p ∈ u) : p.2 ≤ d := hm p (mem_cons_of_mem hp)
  rw [labels_cons] at hl
  by_cases e : a = w
  · subst a
    refine ⟨d,u,(cons_inj_right _).mp hl,hm',load_cons _ _ _, ?_,w,by simp⟩
    exact (price_cons _ _ _).symm.le
  have hw' : w ∈ labels u := by
    have hh : w ∈ a ::ₘ labels u := hl.symm ▸ mem_cons_self _ _
    exact (mem_cons.mp hh).resolve_left (Ne.symm e)
  obtain ⟨⟨b,k⟩,hk,hb⟩ := mem_map.mp hw'
  change b = w at hb
  subst b
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hk
  have kd := hm' _ hk
  change k ≤ d at kd
  have ha : w ≤ a := hw _ ((mem_cons.mp (show a ∈ w ::ₘ R from
    hl ▸ mem_cons_self _ _)).resolve_left e)
  refine ⟨d,(a,k) ::ₘ v,?_,?_,?_,?_,a,by simp⟩
  · rw [labels_cons] at hl
    rw [cons_swap] at hl
    rw [labels_cons]
    exact (cons_inj_right _).mp hl
  · intro p hp
    rcases mem_cons.mp hp with rfl | h
    · exact kd
    · exact hm' _ (mem_cons_of_mem h)
  · rw [load_cons, load_cons, load_cons]
  · rw [price_cons, price_cons, price_cons]
    linarith [weight_exchange w a k d ha (by exact_mod_cast kd)]

/-- Dyadic discreteness at the second-deepest level. -/
theorem load_integer {s : Multiset (ℝ × ℕ)} {d : ℕ} (h : ∀ p ∈ s, p.2 ≤ d) :
    ∃ n : ℕ, load s * 2^d = n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [load]⟩
  | cons p s ih =>
    obtain ⟨a,k⟩ := p
    obtain ⟨n,hn⟩ := ih (fun p hp => h p (mem_cons_of_mem hp))
    have hk : k ≤ d := h _ (mem_cons_self _ _)
    refine ⟨2^(d-k) + n, ?_⟩
    rw [load_cons, add_mul, hn, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    unfold quantum
    rw [one_div, mul_comm, ← pow_sub₀ (2 : ℝ) (by norm_num) hk]

/-- If one codeword alone is deepest, deleting it leaves room for a
whole quantum at the next occupied depth. -/
theorem load_slack {s : Multiset (ℝ × ℕ)} {d : ℕ}
    (h : ∀ p ∈ s, p.2 ≤ d) (hl : quantum d + load s < 1) :
    2 * quantum d + load s ≤ 1 := by
  obtain ⟨n,hn⟩ := load_integer h
  have hp : 0 < (2:ℝ)^d := by positivity
  have he : quantum d * 2^d = 1 := div_mul_cancel₀ _ hp.ne'
  have hlt := mul_lt_mul_of_pos_right hl hp
  rw [add_mul, he, hn, one_mul] at hlt
  have g : (1:ℕ) + n < 2^d := by exact_mod_cast hlt
  have b : (2:ℝ) + n ≤ 2^d := by exact_mod_cast (show 2+n ≤ 2^d by omega)
  apply (mul_le_mul_iff_of_pos_right hp).mp
  rw [add_mul, mul_assoc, he, hn, mul_one, one_mul]
  exact b

/-- Reduce a feasible depth assignment by one greedy Huffman step. -/
theorem compress {s : Multiset (ℝ × ℕ)} {w v : ℝ} {R : Multiset ℝ}
    (hw : 0 ≤ w) (hmin : ∀ x ∈ v ::ₘ R, w ≤ x) (hnext : ∀ x ∈ R, v ≤ x)
    (hl : labels s = w ::ₘ v ::ₘ R) (hk : load s ≤ 1) :
    ∃ t, labels t = (w+v) ::ₘ R ∧ load t ≤ 1 ∧ price t + (w+v) ≤ price s := by
  obtain ⟨d,u,hu,hd,lu,cu,_⟩ := assign_min hl hmin
  obtain ⟨e,t,ht,he,lt,ct,a,ha⟩ := assign_min hu hnext
  have ed : e ≤ d := hd _ ha
  have ll : quantum e + load t < 1 := by
    have dp : 0 < quantum d := by unfold quantum; positivity
    linarith
  cases e with
  | zero =>
    have q : quantum 0 = 1 := by simp [quantum]
    linarith [load_nonneg t]
  | succ e =>
    refine ⟨(w+v,e) ::ₘ t, by simp [labels] at ht ⊢; exact ht, ?_, ?_⟩
    · have h := load_slack he ll
      rw [load_cons]
      have eq : 2 * quantum (e+1) = quantum e := by
        unfold quantum
        rw [pow_succ]
        field_simp
        ring
      rwa [eq] at h
    · rw [price_cons]
      have b := mul_le_mul_of_nonneg_left (show ((e+1:ℕ):ℝ) ≤ d by exact_mod_cast ed) hw
      push_cast at b ct
      linarith

def alphabet : Tree → Multiset ℝ
  | .leaf w => w ::ₘ 0
  | .node l r => alphabet l + alphabet r

def entries (d : ℕ) : Tree → Multiset (ℝ × ℕ)
  | .leaf w => (w,d) ::ₘ 0
  | .node l r => entries (d+1) l + entries (d+1) r

/-- Kraft equality and the depth objective for a full binary tree. -/
theorem tree_code (t : Tree) (d : ℕ) :
    labels (entries d t) = alphabet t ∧ load (entries d t) = quantum d ∧
    price (entries d t) = t.external d := by
  induction t generalizing d with
  | leaf w => simp [labels,entries,alphabet,load,price,Tree.external]
  | node l r il ir =>
    obtain ⟨ll,kl,pl⟩ := il (d+1)
    obtain ⟨lr,kr,pr⟩ := ir (d+1)
    rw [entries,alphabet,Tree.external]
    unfold labels at ll lr ⊢
    unfold load at kl kr ⊢
    unfold price at pl pr ⊢
    rw [map_add,map_add,map_add,sum_add,sum_add,ll,lr,kl,kr,pl,pr]
    refine ⟨rfl,?_,rfl⟩
    unfold quantum
    rw [pow_succ]
    field_simp
    ring

/-- Expand one occurrence of a merged weight. -/
theorem expand (t : Tree) (d : ℕ) (w v : ℝ) {R : Multiset ℝ}
    (h : alphabet t = (w+v) ::ₘ R) :
    ∃ u : Tree, alphabet u = w ::ₘ v ::ₘ R ∧ u.external d = t.external d + (w+v) := by
  induction t generalizing d R with
  | leaf a =>
    rw [alphabet] at h
    have he : R = 0 := by
      have e := congrArg Multiset.card h
      simpa using e.symm
    subst R
    have ea := (cons_inj_left _).mp h
    subst a
    refine ⟨.node (.leaf w) (.leaf v),by simp [alphabet],?_⟩
    simp only [Tree.external,Nat.cast_add,Nat.cast_one]
    ring
  | node l r il ir =>
    rw [alphabet] at h
    have hh : w+v ∈ alphabet l + alphabet r := by rw [h]; simp
    rcases mem_add.mp hh with hl | hr
    · obtain ⟨s,hs⟩ := exists_cons_of_mem hl
      obtain ⟨u,hu,he⟩ := il (d+1) hs
      rw [hs,cons_add,cons_inj_right] at h
      refine ⟨.node u r, ?_, ?_⟩
      · rw [alphabet,hu,cons_add,cons_add,h]
      · rw [Tree.external,Tree.external,he]
        ring
    · obtain ⟨s,hs⟩ := exists_cons_of_mem hr
      obtain ⟨u,hu,he⟩ := ir (d+1) hs
      rw [hs,add_cons,cons_inj_right] at h
      refine ⟨.node l u, ?_, ?_⟩
      · rw [alphabet,hu,add_cons,add_cons,h]
      · rw [Tree.external,Tree.external,he]
        ring

/-- A run of Huffman's algorithm. Ties are unrestricted. The second
index records the cumulative merge cost. -/
inductive Greedy : Multiset ℝ → ℝ → Prop where
  | single (a : ℝ) : Greedy (a ::ₘ 0) 0
  | step {w v c : ℝ} {R : Multiset ℝ}
      (first : ∀ x ∈ v ::ₘ R, w ≤ x) (second : ∀ x ∈ R, v ≤ x)
      (tail : Greedy ((w+v) ::ₘ R) c) : Greedy (w ::ₘ v ::ₘ R) (c + (w+v))

theorem greedy_exists (S : Multiset ℝ) (hne : S ≠ 0) : ∃ c, Greedy S c := by
  obtain ⟨w,hw,ha⟩ := Multiset.exists_min_image id hne
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hw
  by_cases e : R = 0
  · subst R
    exact ⟨0,.single _⟩
  obtain ⟨v,hv,hb⟩ := Multiset.exists_min_image id e
  obtain ⟨L,rfl⟩ := exists_cons_of_mem hv
  obtain ⟨c,hc⟩ := greedy_exists ((w+v) ::ₘ L) cons_ne_zero
  exact ⟨_,.step (fun x hx => ha x (mem_cons_of_mem hx))
    (fun x hx => hb x (mem_cons_of_mem hx)) hc⟩
termination_by S.card
decreasing_by subst_vars; simp

theorem greedy_tree {S : Multiset ℝ} {c : ℝ} (g : Greedy S c) :
    ∃ t : Tree, alphabet t = S ∧ t.external 0 = c := by
  induction g with
  | single a => exact ⟨.leaf a,rfl,by simp [Tree.external]⟩
  | @step w v c R _ _ _ ih =>
    obtain ⟨t,ht,he⟩ := ih
    rw [← he]
    exact expand t 0 w v ht

/-- Greedy is optimal even against all integer lengths satisfying Kraft's
inequality. In particular zero weights are permitted. -/
theorem greedy_optimal {S : Multiset ℝ} {c : ℝ} (g : Greedy S c)
    (hn : ∀ w ∈ S, 0 ≤ w) (s : Multiset (ℝ × ℕ))
    (h : labels s = S) (hk : load s ≤ 1) : c ≤ price s := by
  induction g generalizing s with
  | single a =>
    apply Multiset.sum_nonneg
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hy
    have hh : p.1 ∈ labels s := mem_map.mpr ⟨p,hp,rfl⟩
    exact mul_nonneg (hn _ (h ▸ hh)) (Nat.cast_nonneg _)
  | @step w v c R first second tail ih =>
    have hw := hn w (by simp)
    have hv := hn v (by simp)
    obtain ⟨t,ht,kt,pt⟩ := compress hw first second h hk
    have hp (x) (hx : x ∈ (w+v) ::ₘ R) : 0 ≤ x := by
      rcases mem_cons.mp hx with rfl | hh
      · exact add_nonneg hw hv
      · exact hn _ (mem_cons_of_mem (mem_cons_of_mem hh))
    exact (add_le_add (ih hp t ht kt) (le_refl (w+v))).trans pt

/-- Proposition 4.4, optimum for an arbitrary finite nonempty multiset. -/
theorem huffman_minimum (S : Multiset ℝ) (hne : S ≠ 0) (hn : ∀ w ∈ S, 0 ≤ w) :
    ∃ t : Tree, alphabet t = S ∧ Greedy S (t.external 0) ∧
      ∀ u : Tree, alphabet u = S → t.external 0 ≤ u.external 0 := by
  obtain ⟨c,g⟩ := greedy_exists S hne
  obtain ⟨t,ht,he⟩ := greedy_tree g
  refine ⟨t,ht,he.symm ▸ g,?_⟩
  intro u hu
  obtain ⟨l,k,p⟩ := tree_code u 0
  rw [he, ← p]
  exact greedy_optimal g hn _ (l.trans hu) (by simp [k,quantum])

/-- Binary entropy of weights normalized by their sum. Each term w/W
contributes (w/W) log₂(W/w), interpreted as zero at w = 0. -/
def entropy (S : Multiset ℝ) : ℝ :=
  (S.map fun w => w * Real.logb 2 (S.sum / w)).sum / S.sum

theorem entropy_one {W w : ℝ} (hW : 0 < W) (hw : 0 ≤ w) (d : ℕ) :
    w * Real.logb 2 (W / w) * Real.log 2 ≤
      w * d * Real.log 2 + W * quantum d - w := by
  have lt : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hw.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul,zero_add,sub_zero]
    unfold quantum
    positivity
  have p : 0 < W / w := div_pos hW h
  have q : 0 < (2:ℝ)^d := by positivity
  have l := Real.log_le_sub_one_of_pos (div_pos p q)
  rw [Real.log_div p.ne' q.ne', Real.log_pow] at l
  have b := mul_le_mul_of_nonneg_left l h.le
  have e : w * (W / w / 2^d) = W * quantum d := by
    unfold quantum
    field_simp
    ring
  unfold Real.logb
  rw [mul_assoc, div_mul_cancel₀ _ lt.ne']
  linarith

theorem entropy_sum {W : ℝ} (hW : 0 < W) (s : Multiset (ℝ × ℕ))
    (hn : ∀ w ∈ labels s, 0 ≤ w) :
    ((labels s).map fun w => w * Real.logb 2 (W/w)).sum * Real.log 2 ≤
      price s * Real.log 2 + W * load s - (labels s).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [labels,price,load]
  | cons p s ih =>
    obtain ⟨w,d⟩ := p
    rw [labels_cons] at hn
    have g := ih (fun x hx => hn x (mem_cons_of_mem hx))
    rw [labels_cons,map_cons,sum_cons,sum_cons,price_cons,load_cons]
    linarith [entropy_one hW (hn w (by simp)) d]

theorem entropy_lower (t : Tree) {S : Multiset ℝ} (hs : alphabet t = S)
    (hn : ∀ w ∈ S, 0 ≤ w) (hW : 0 < S.sum) :
    S.sum * entropy S ≤ t.external 0 := by
  obtain ⟨l,k,p⟩ := tree_code t 0
  rw [hs] at l
  have h := entropy_sum hW (entries 0 t) (by rw [l]; exact hn)
  rw [l,k,p,show quantum 0 = 1 by simp [quantum]] at h
  unfold entropy
  rw [mul_div_cancel₀ _ hW.ne']
  exact (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
    (by linarith)

def shannon (W w : ℝ) : ℕ := ⌈Real.logb 2 (W / w)⌉₊

theorem shannon_one {W w : ℝ} (hw : 0 < w) (hle : w ≤ W) :
    W * quantum (shannon W w) ≤ w ∧
    w * shannon W w < w * Real.logb 2 (W/w) + w := by
  have b : (1:ℝ) < 2 := by norm_num
  have p : 0 < W/w := div_pos (hw.trans_le hle) hw
  have l : 0 ≤ Real.logb 2 (W / w) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg ((one_le_div hw).mpr hle)) (Real.log_pos b).le
  constructor
  · have h := (Real.logb_le_iff_le_rpow b p).mp (Nat.le_ceil (Real.logb 2 (W/w)))
    rw [Real.rpow_natCast] at h
    unfold quantum shannon
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), mul_comm w]
    exact (div_le_iff₀ hw).mp h
  · have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one l) hw
    rwa [mul_add, mul_one] at h

theorem shannon_sum {W : ℝ} (S : Multiset ℝ) (hn : ∀ w ∈ S, 0 < w ∧ w ≤ W) :
    let t := S.map (fun w => (w,shannon W w))
    W * load t ≤ S.sum ∧
    price t ≤ (S.map fun w => w * Real.logb 2 (W / w)).sum + S.sum ∧
    (S ≠ 0 → price t < (S.map fun w => w * Real.logb 2 (W / w)).sum + S.sum) := by
  induction S using Multiset.induction_on with
  | empty => simp [price,load]
  | cons w S ih =>
    obtain ⟨l,u,_⟩ := ih (fun x hx => hn x (mem_cons_of_mem hx))
    obtain ⟨p,h⟩ := hn w (mem_cons_self _ _)
    obtain ⟨q,r⟩ := shannon_one p h
    dsimp only
    rw [map_cons,load_cons,price_cons,map_cons,sum_cons,sum_cons]
    exact ⟨by linarith,by linarith,fun _ => by linarith⟩

/-- Strict upper bound with positive weights, via Shannon lengths and
the stronger comparison against all feasible length assignments. -/
theorem entropy_upper {S : Multiset ℝ} {c : ℝ} (g : Greedy S c)
    (hn : ∀ w ∈ S, 0 < w) (hW : 0 < S.sum) :
    c < S.sum * (entropy S + 1) := by
  have n (w) (hw : w ∈ S) := (hn w hw).le
  have le (w) (hw : w ∈ S) : w ≤ S.sum := by
    obtain ⟨R,rfl⟩ := exists_cons_of_mem hw
    rw [sum_cons]
    exact le_add_of_nonneg_right (Multiset.sum_nonneg (fun x hx => n x (mem_cons_of_mem hx)))
  have he : S ≠ 0 := by intro e; simp [e] at hW
  obtain ⟨l,_,u⟩ := shannon_sum (W := S.sum) S (fun w hw => ⟨hn w hw,le w hw⟩)
  let t := S.map (fun w => (w,shannon S.sum w))
  have ht : labels t = S := by simp [labels,t,Function.comp_def]
  have hk : load t ≤ 1 := (mul_le_mul_iff_of_pos_left hW).mp (by rw [mul_one]; exact l)
  unfold entropy
  rw [mul_add, mul_one, mul_div_cancel₀ _ hW.ne']
  exact (greedy_optimal g n t ht hk).trans_lt (u he)

/-- Corrected Proposition 4.4. -/
theorem huffman_entropy (S : Multiset ℝ) (hn : ∀ w ∈ S, 0 < w) (hW : 0 < S.sum) :
    ∃ t : Tree, alphabet t = S ∧ Greedy S (t.external 0) ∧
      (∀ u : Tree, alphabet u = S → t.external 0 ≤ u.external 0) ∧
      S.sum * entropy S ≤ t.external 0 ∧ t.external 0 < S.sum * (entropy S + 1) := by
  have he : S ≠ 0 := by intro e; simp [e] at hW
  have n (w) (hw : w ∈ S) := (hn w hw).le
  obtain ⟨t,ht,g,m⟩ := huffman_minimum S he n
  exact ⟨t,ht,g,m,entropy_lower t ht n hW,entropy_upper g hn hW⟩

end Code
end Atlas.Trees
