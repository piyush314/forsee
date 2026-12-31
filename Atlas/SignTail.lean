import Atlas.Nuclear
import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Measure.Real

/-! Coordinate tails by sign symmetrization. The lengths need not be independent. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset Real MeasureTheory
variable {Ω K : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : K → Ω → ℝ)

def expTest (t : ℝ) (s : Finset K) (w : Ω) :=
  exp (∑ i ∈ s, (t * X i w - (t * X i w)^2 / 2))

theorem expTest_meas (hm : ∀ i, Measurable (X i)) (t : ℝ) (s : Finset K) :
    Measurable (expTest X t s) := by
  unfold expTest
  exact Real.measurable_exp.comp (Finset.measurable_sum s fun i _ =>
    (measurable_const.mul (hm i)).sub (((measurable_const.mul (hm i)).pow_const _).div_const _))

theorem expTest_int (hm : ∀ i, Measurable (X i)) (t : ℝ) (s : Finset K) :
    Integrable (expTest X t s) μ := by
  apply (integrable_const (exp (s.card / 2 : ℝ))).mono' (expTest_meas X hm t s).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  unfold expTest
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  calc
    _ ≤ ∑ _i ∈ s, (1/2 : ℝ) := sum_le_sum fun i _ => by nlinarith [sq_nonneg (t * X i w - 1)]
    _ = _ := by simp;ring

theorem sign_mgf (hm : ∀ i, Measurable (X i))
    (flip : ∀ i, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      (∀ w, X i (T w) = - X i w) ∧ ∀ j, j ≠ i → ∀ w, X j (T w) = X j w)
    (t : ℝ) (s : Finset K) : (∫ w, expTest X t s w ∂μ) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expTest]
  | @insert i s hi ih =>
    obtain ⟨T,hT,neg,fix⟩ := flip i
    let f := expTest X t (insert i s)
    have eq : (∫ w, f (T w) ∂μ) = ∫ w, f w ∂μ := by
      rw [← integral_map hT.measurable.aemeasurable (expTest_meas X hm t _).aestronglyMeasurable,
        hT.map_eq]
    have ii : Integrable f μ := expTest_int μ X hm t _
    have it : Integrable (fun w => f (T w)) μ := (hT.integrable_comp ii.aestronglyMeasurable).mpr ii
    have le (w : Ω) : f w + f (T w) ≤ 2 * expTest X t s w := by
      have e : expTest X t s (T w) = expTest X t s w := by
        unfold expTest
        apply congrArg exp
        exact sum_congr rfl fun j hj => by rw [fix j (by rintro rfl; contradiction)]
      have dec (v : Ω) : f v = expTest X t s v * (exp (t * X i v) * exp (-(t*X i v)^2/2)) := by
        unfold f expTest
        rw [sum_insert hi, ← exp_add, ← exp_add]
        congr 1
        ring
      rw [dec,dec,e,neg,mul_neg,neg_sq,← mul_add,← add_mul]
      have c := cosh_le_exp_half_sq (t * X i w)
      rw [cosh_eq] at c
      have p := mul_le_mul_of_nonneg_right (show exp (t*X i w) + exp (-(t*X i w)) ≤
        2 * exp ((t*X i w)^2/2) by linarith) (exp_pos (-(t * X i w)^2/2)).le
      rw [mul_assoc, ← exp_add, show (t*X i w)^2/2 + -(t*X i w)^2/2 = 0 by ring, exp_zero, mul_one] at p
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left p (exp_pos _).le
    have hsum := integral_mono (ii.add it) ((expTest_int μ X hm t s).const_mul 2) le
    simp only [Pi.add_apply] at hsum
    rw [integral_add ii it, eq,integral_const_mul] at hsum
    change (∫ w, f w ∂μ) ≤ 1
    linarith

variable [Fintype K]

theorem sign_tail (hm : ∀ i, Measurable (X i))
    (flip : ∀ i, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      (∀ w, X i (T w) = - X i w) ∧ ∀ j, j ≠ i → ∀ w, X j (T w) = X j w)
    (en : ∀ w, ∑ i, (X i w)^2 ≤ 1) (L : ℝ) (hL : 0 ≤ L) :
    μ.real {w | 2*L < (∑ i, X i w)^2} ≤ 2 * exp (-L) := by
  let r := √(2*L)
  have hr : 0 ≤ r := sqrt_nonneg _
  have rr : r^2 = 2*L := sq_sqrt (by positivity)
  let bad := fun t : ℝ => {w | exp L ≤ expTest X t univ w}
  have b (t : ℝ) : μ.real (bad t) ≤ exp (-L) := by
    have m := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun w => (exp_pos _).le) (expTest_int μ X hm t univ) (exp L)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    exact m.trans (sign_mgf μ X hm flip t univ)
  have cert (w : Ω) (t : ℝ) (ht : t^2 = 2*L) (hg : 2*L ≤ t * ∑ i, X i w) :
      w ∈ bad t := by
    apply exp_le_exp.mpr
    simp only [sum_sub_distrib, mul_pow, ← sum_div, ← mul_sum, ht]
    nlinarith [mul_le_mul_of_nonneg_left (en w) hL]
  rw [two_mul (exp (-L))]
  refine (measureReal_mono (s₂ := bad r ∪ bad (-r)) ?_).trans ((measureReal_union_le _ _).trans (add_le_add (b r) (b (-r))))
  intro w hw
  change 2*L < (∑ i, X i w)^2 at hw
  rcases le_total r (∑ i, X i w) with h|h
  · exact Or.inl (cert _ _ rr (by nlinarith))
  · have hn : ∑ i, X i w ≤ -r := by
      by_contra! hc
      nlinarith
    exact Or.inr (cert _ _ (by rw [neg_sq, rr]) (by nlinarith))


omit [IsProbabilityMeasure μ] in
theorem log_union {P : Type*} [Fintype P] [Nonempty P]
    (bad : P → ℝ → Set Ω)
    (tail : ∀ p t, 0 ≤ t → μ.real (bad p t) ≤ 2 * exp (-t))
    (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    μ.real (⋃ p, bad p (log (2*Fintype.card P / δ))) ≤ δ := by
  have hc : (1:ℝ) ≤ Fintype.card P := by exact_mod_cast Fintype.card_pos
  have ht : 0 ≤ log (2*Fintype.card P / δ) := log_nonneg ((one_le_div hδ).mpr (by linarith))
  refine (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum fun p _ => tail p _ ht).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,exp_neg,exp_log (by positivity)]
  field_simp
  apply (div_le_iff₀ (by positivity)).mpr
  exact le_of_eq (by ring)

end Atlas.Preconditioning
