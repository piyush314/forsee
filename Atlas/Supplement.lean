import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Atlas.Preconditioning
open Finset

/-- Proposition 5.1. The rows outside each class are specified by outside.
A uniformly sampled block misses that class iff it is contained in outside.
For g classes of size g take n = g² and m = g² - g. -/
theorem expected_occupancy {I J : Type*} [Fintype J] [DecidableEq I]
    (rows : Finset I) (outside : J → Finset I) (g m : ℕ)
    (hsub : ∀ j, outside j ⊆ rows) (hcard : ∀ j, (outside j).card = m)
    (hpos : (Nat.choose rows.card g : ℝ) ≠ 0) :
    (∑ block ∈ rows.powersetCard g, ∑ j,
      (1 - if block ⊆ outside j then 1 else 0 : ℝ)) / (Nat.choose rows.card g : ℝ) =
      Fintype.card J * (1 - (Nat.choose m g : ℝ) / (Nat.choose rows.card g : ℝ)) := by
  have filt (j : J) :
      (rows.powersetCard g).filter (fun block => block ⊆ outside j) =
      (outside j).powersetCard g := by
    ext block
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (hsub j),h.2⟩,h.1⟩⟩
  rw [sum_comm]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_boole, filt,
    card_powersetCard, hcard, card_univ]
  field_simp
  ring

/-- Remark 7.3. A rank-one change per factor suffices, irrespective of
orthogonality. We count rank as a cardinal, allowing any ambient dimension. -/
theorem reflector_budget {V : Type*} [AddCommGroup V] [Module ℝ V]
    (fs : List (Module.End ℝ V)) (h : ∀ f ∈ fs, LinearMap.rank (f-1) ≤ 1) :
    LinearMap.rank (fs.prod - 1) ≤ fs.length := by
  induction fs with
  | nil => simp
  | cons f tail ih =>
    have hf := h f (List.mem_cons_self ..)
    have ht := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.prod_cons, List.length_cons, Nat.cast_succ]
    have eqn : f * tail.prod - 1 = f * (tail.prod - 1) + (f - 1) := by
      rw [mul_sub, mul_one, sub_add_sub_cancel]
    rw [eqn]
    apply (LinearMap.rank_add_le _ _).trans
    exact add_le_add ((LinearMap.rank_comp_le_right (tail.prod - 1) f).trans ht) hf

/-- Diagonal part of the groupwise clipping surrogate, Section 9.3.
This is the completed square for a fixed active set. -/
theorem clipping_stationary (A B C t : ℝ) (h : 0 < A) :
    A*t^2 - 2*B*t + C = A*(t-B/A)^2 + (C - B^2/A) ∧
    C - B^2/A ≤ A*t^2 - 2*B*t + C := by
  have eqn : A*t^2 - 2*B*t + C = A*(t-B/A)^2 + (C - B^2/A) := by
    field_simp
    ring
  exact ⟨eqn, eqn.symm ▸ le_add_of_nonneg_left (mul_nonneg h.le (sq_nonneg _))⟩

/-- Corollary B.2. Given tail events on a finite probability space, the
failure probability for their union costs at most the sum of the two budgets. -/
theorem union_budget {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (A B bad : Ω → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred bad]
    (cover : ∀ w, bad w → A w ∨ B w) (δ : ℝ)
    (ha : (∑ w, if A w then p w else 0) ≤ δ/2)
    (hb : (∑ w, if B w then p w else 0) ≤ δ/2) :
    (∑ w, if bad w then p w else 0) ≤ δ := by
  have h := add_le_add ha hb
  rw [← sum_add_distrib] at h
  refine le_trans (sum_le_sum ?_) (h.trans (by linarith))
  intro w _
  specialize cover w
  specialize hp w
  split_ifs <;> first | linarith | tauto

/-- Corollary 7.2. Head energy in one coordinate of a normalized Hadamard
target, with q the corresponding row of the selected columns. -/
theorem hadamard_coordinate {I : Type*} [Fintype I] (z q : I → ℝ) (K : ℝ)
    (hq : ∀ i, q i ^ 2 = 1/K) :
    (∑ i, z i * q i)^2 ≤ ((Fintype.card I : ℝ)/K) * ∑ i, z i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ z q
  simp only [hq, sum_const, card_univ, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

/-- Equation (40) in the diagnostic discussion uses 1/ℓ² weights. This
finite estimate applies to any set of nonnegative weights. -/
theorem diagnostic_ceiling {I : Type*} [Fintype I] (w a : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, a i ≤ 1) :
    (∑ i, w i * a i) ≤ ∑ i, w i := by
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (ha i)

/-- Remark 9.3. An integer level times 3/254 cannot equal 1/2. -/
theorem off_grid (z : ℤ) : 3 * z ≠ 127 := by omega

/-- A ranking procedure restricted to a finite list has a best candidate. -/
theorem candidate_minimum {α : Type*} (s : Finset α) (h : s.Nonempty)
    (score : α → ℝ) : ∃ x ∈ s, ∀ y ∈ s, score x ≤ score y :=
  exists_min_image s score h

/-- One additional copy for each distinct representation, Section 3.4. -/
theorem copies {α β : Type*} [DecidableEq β] (s : Finset α) (rep : α → β) :
    (s.image rep).card ≤ s.card ∧
    ((s.image rep).card = s.card ↔ Set.InjOn rep s) :=
  ⟨card_image_le, card_image_iff⟩

open MeasureTheory Set
open scoped Interval

/-- Non-overloading subtractive dither on one cell. The input is a residue
r between adjacent levels 0 and Δ. The dither t is in (-Δ/2, Δ/2].
At a midpoint we choose the lower of the two levels. -/
def ditherResidual (Δ r t : ℝ) : ℝ :=
  if t ≤ Δ/2 - r then -r - t else Δ - r - t

/-- Remark A.1. The error integrates every continuous test function just
like a uniform draw, independently of the residue of the input. -/
theorem dither_integral (Δ r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ Δ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (-Δ/2)..(Δ/2), f (ditherResidual Δ r t)) =
    ∫ t in (-Δ/2)..(Δ/2), f t := by
  let a := -Δ/2
  let b := Δ/2
  let c := Δ/2 - r
  let F (t : ℝ) := f (ditherResidual Δ r t)
  have hac : a ≤ c := by dsimp [a,c]; linarith
  have hcb : c ≤ b := by dsimp [c,b]; linarith
  have l : F =ᵐ[volume.restrict (Ι a c)] (fun t => f (-r-t)) := by
    rw [uIoc_of_le hac]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := c))] with t ht
    exact congrArg f (if_pos ht.2)
  have u : F =ᵐ[volume.restrict (Ι c b)] (fun t => f (Δ-r-t)) := by
    rw [uIoc_of_le hcb]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := c) (b := b))] with t ht
    exact congrArg f (if_neg (not_le_of_gt ht.1))
  have hl : IntervalIntegrable F volume a c :=
    ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _).congr l.symm
  have hu : IntervalIntegrable F volume c b :=
    ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _).congr u.symm
  change (∫ t in a..b, F t) = ∫ t in a..b, f t
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hu,
      intervalIntegral.integral_congr_ae_restrict l,
      intervalIntegral.integral_congr_ae_restrict u,
      intervalIntegral.integral_comp_sub_left f, intervalIntegral.integral_comp_sub_left f]
  have e1 : -r - c = a := by dsimp [a,c]; ring
  have e2 : -r - a = c := by dsimp [a,c]; ring
  have e3 : Δ-r-b = c := by dsimp [b,c]; ring
  have e4 : Δ-r-c = b := by dsimp [b,c]; ring
  rw [e1,e2,e3,e4]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- Scalar mean and variance supplied to the two-sided model. -/
theorem dither_moments (Δ r : ℝ) (hp : 0 < Δ) (h0 : 0 ≤ r) (h1 : r ≤ Δ) :
    (∫ t in (-Δ/2)..(Δ/2), ditherResidual Δ r t) / Δ = 0 ∧
    (∫ t in (-Δ/2)..(Δ/2), ditherResidual Δ r t ^ 2) / Δ = Δ^2 / 12 := by
  have hm := dither_integral Δ r h0 h1 (fun t => t) continuous_id
  have hv := dither_integral Δ r h0 h1 (fun t => t^2) (continuous_id.pow 2)
  rw [hm,hv,integral_id,integral_pow]
  constructor
  · ring
  · norm_num
    field_simp
    ring

end Atlas.Preconditioning
