import Atlas.Concentration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Integration
import Mathlib.Probability.Independence.Basic

/-! One-coordinate estimate for the upper Hanson–Wright bound.
The scalar input is a square-exponential moment, not a quadratic-form tail. -/
noncomputable section
namespace Atlas.Preconditioning.HW
open Real MeasureTheory

theorem remainder_bound (z : ℝ) :
    exp z ≤ 1 + z + 2*z^2 * exp |z| := by
  have a := add_one_le_exp |z|
  have b := le_abs_self z
  have c := neg_le_abs z
  by_cases h : |z| ≤ 1
  · have e := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    nlinarith only [e, mul_le_mul_of_nonneg_left (show 1 ≤ exp |z| by linarith [abs_nonneg z])
      (sq_nonneg z),sq_nonneg z]
  · have hh : 1 ≤ z^2 := by nlinarith [sq_abs z]
    nlinarith only [exp_le_exp.mpr b, mul_le_mul_of_nonneg_right hh (exp_pos |z|).le, a, c]

theorem absorb_powers (b x : ℝ) (h : 0 < b) :
    x^2 ≤ 2*b * exp (x^2/(2*b)) ∧ x^4 ≤ 16*b^2 * exp (x^2/(2*b)) := by
  have aux (d : ℝ) (hd : 0 < d) : x^2 ≤ d*exp (x^2/d) := by
    rw [mul_comm, ← div_le_iff₀ hd]
    linarith only [add_one_le_exp (x^2/d)]
  refine ⟨aux _ (by positivity),?_⟩
  have t := pow_le_pow_left₀ (sq_nonneg x) (aux (4*b) (by positivity)) 2
  rw [mul_pow, sq (exp _), ← exp_add,show x^2/(4*b)+x^2/(4*b) = x^2/(2*b) by ring] at t
  linarith only [t]

theorem square_remainder (b x u v : ℝ) (hb : 0 < b) :
    (u*x^2 + 2*v*x)^2 ≤ (32*b^2*u^2 + 16*b*v^2) * exp (x^2/(2*b)) := by
  have h := absorb_powers b x hb
  nlinarith only [mul_le_mul_of_nonneg_right h.1 (sq_nonneg v),
    mul_le_mul_of_nonneg_right h.2 (sq_nonneg u), sq_nonneg (u*x^2 - 2*v*x)]

theorem exponent_bound (b x u v : ℝ) (hb : 0 < b) (hu : 0 ≤ u) (hs : 4*b*u ≤ 1) :
    |u*x^2 + 2*v*x| ≤ x^2/(2*b) + 4*b*v^2 := by
  rw [abs_le]
  constructor
  · field_simp
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg (x + 4*b*v),sq_nonneg x,mul_nonneg (mul_nonneg hb.le hu) (sq_nonneg x)]
  · field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg x), sq_nonneg (x - 4*b*v)]

theorem scalar_majorant (b x u v : ℝ) (hb : 0 < b) (hu : 0 ≤ u) (hs : 4*b*u ≤ 1) :
    exp (u*x^2 + 2*v*x) ≤ (1 + u*x^2 + 2*v*x) +
      ((64*b^2*u^2 + 32*b*v^2)*exp (4*b*v^2))*exp (x^2/b) := by
  apply (remainder_bound _).trans
  rw [← add_assoc 1]
  apply add_le_add le_rfl
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (square_remainder b x u v hb) (by norm_num : (0:ℝ) ≤ 2))
    (exp_le_exp.mpr (exponent_bound b x u v hb hu hs)) (exp_pos _).le (by positivity)).trans_eq ?_
  rw [← mul_assoc (2:ℝ) (_ + _) _, mul_assoc ((2:ℝ) * (_ + _)), ← exp_add,
      show x^2/(2*b) + (x^2/(2*b) + 4*b*v^2) = 4*b*v^2 + x^2/b by ring, exp_add]
  ring

def charge (b : ℝ) := 128*b^2

theorem charge_ge (b : ℝ) (hb : 1 ≤ b) : b ≤ charge b := by
  unfold charge
  nlinarith

theorem scalar_cost (b u v : ℝ) (hb : 1 ≤ b) (hu : 0 ≤ u) :
    1 + u + (64*b^2*u^2+32*b*v^2)*exp (4*b*v^2)*2 ≤
      exp (u + charge b*u^2 + charge b*v^2) := by
  have hb0 : 0 ≤ b := by linarith
  have hp : 1 ≤ exp (4*b*v^2) := one_le_exp (by positivity)
  have he := mul_le_mul_of_nonneg_right
    (add_one_le_exp (u+128*b^2*u^2+64*b*v^2)) (exp_pos (4*b*v^2)).le
  rw [← exp_add] at he
  refine le_trans ?_ (he.trans (exp_le_exp.mpr ?_))
  · linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+u by linarith)]
  · unfold charge
    nlinarith only [mul_le_mul_of_nonneg_right (show 68*b ≤ 128*b^2 by nlinarith) (sq_nonneg v)]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The witness b is the square of an admissible Orlicz scale. A deterministic
zero can replace a standardized coordinate of zero variance. -/
structure Input (X : Ω → ℝ) (b : ℝ) : Prop where
  meas : Measurable X
  int : Integrable X μ
  int2 : Integrable (fun w => X w ^ 2) μ
  mean : (∫ w, X w ∂μ) = 0
  variance : (∫ w, X w ^ 2 ∂μ) ≤ 1
  expInt : Integrable (fun w => exp (X w ^ 2 / b)) μ
  expBound : (∫ w, exp (X w ^ 2 / b) ∂μ) ≤ 2

variable [IsProbabilityMeasure μ]

theorem scalar_mgf {X : Ω → ℝ} {b : ℝ} (h : Input μ X b) (hb : 1 ≤ b)
    (u v : ℝ) (hu : 0 ≤ u) (hs : 4*b*u ≤ 1) :
    Integrable (fun w => exp (u*X w^2 + 2*v*X w)) μ ∧
    (∫ w, exp (u*X w^2 + 2*v*X w) ∂μ) ≤ exp (u + charge b*u^2 + charge b*v^2) := by
  let C := (64*b^2*u^2+32*b*v^2)*exp (4*b*v^2)
  have bp : 0 < b := by linarith
  have i1 := (integrable_const (μ := μ) (1:ℝ)).add (h.int2.const_mul u)
  have i2 := h.int.const_mul (2*v)
  have i3 := h.expInt.const_mul C
  have i4 := (i1.add i2).add i3
  have ii : Integrable (fun w => exp (u*X w^2 + 2*v*X w)) μ := by
    apply i4.mono'
    · have m := h.meas
      apply Measurable.aestronglyMeasurable
      fun_prop
    · exact Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact scalar_majorant b _ u v bp hu hs
  refine ⟨ii,(integral_mono ii i4 (fun w => scalar_majorant b (X w) u v bp hu hs)).trans ?_⟩
  rw [integral_add' (i1.add i2) i3, integral_add' i1 i2,
    integral_add' (integrable_const _) (h.int2.const_mul u), integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul, h.mean]
  simp only [show μ.real Set.univ = 1 by simp,one_smul,mul_zero,add_zero]
  apply le_trans _ (scalar_cost b u v hb hu)
  exact add_le_add (add_le_add le_rfl ((mul_le_mul_of_nonneg_left h.variance hu).trans_eq (mul_one _)))
    (mul_le_mul_of_nonneg_left h.expBound (by unfold C; positivity))

end Atlas.Preconditioning.HW
