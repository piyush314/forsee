import Atlas.HWIntegral

/-! Rectangular Hanson–Wright, with an explicit dimension-free constant.
The trace, squared Frobenius energy and Rayleigh cap refer to MᵀM. -/
noncomputable section
namespace Atlas.Preconditioning.HW
open Atlas.Nuclear Finset Real Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

variable {K J I Ω : Type*} [Fintype K] [Fintype J]

theorem quad_matrix (A : Matrix K K ℝ) (x : K → ℝ) :
    quad univ A x = x ⬝ᵥ (A *ᵥ x) := by
  unfold quad Matrix.mulVec dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem gram_identity (M : Matrix K J ℝ) (x : K → ℝ) :
    quad univ (M*Mᵀ) x = mag univ (x ᵥ* M) := by
  rw [quad_matrix,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
  simp only [dotProduct,mag,sq]

theorem flip_cap (M : Matrix K J ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hl : rayleighLE (Mᵀ*M) L) (x : K → ℝ) :
    mag univ (x ᵥ* M) ≤ L * mag univ x := by
  let y := x ᵥ* M
  have h : mag univ (M *ᵥ y) ≤ L * mag univ y := by
    have e := gram_identity Mᵀ y
    rw [Matrix.transpose_transpose,Matrix.vecMul_transpose,quad_matrix] at e
    rw [← e]
    exact hl y
  have id : x ⬝ᵥ (M *ᵥ y) = mag univ y := by
    rw [Matrix.dotProduct_mulVec]
    change y ⬝ᵥ y = _
    simp [dotProduct,mag,sq]
  have cs : (x ⬝ᵥ (M *ᵥ y))^2 ≤ mag univ x * mag univ (M *ᵥ y) :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  rw [id] at cs
  rcases (mag_nonneg univ y).eq_or_lt with z|hp
  · change mag univ y ≤ _
    rw [← z]
    exact mul_nonneg hL (mag_nonneg _ _)
  apply le_of_mul_le_mul_right _ hp
  exact le_trans (le_of_eq (sq _).symm) (cs.trans ((mul_le_mul_of_nonneg_left h
    (mag_nonneg _ _)).trans_eq (by ring)))

def tilt (M : Matrix K J ℝ) (u : ℝ) : K → K → ℝ :=
  fun i j => u * (M*Mᵀ) i j

theorem tilt_quad (M : Matrix K J ℝ) (u : ℝ) (x : K → ℝ) :
    quad univ (tilt M u) x = u * mag univ (x ᵥ* M) := by
  rw [← gram_identity]
  unfold quad tilt
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem tilt_bounded (M : Matrix K J ℝ) {L r u : ℝ} (hL : 0 ≤ L)
    (hl : rayleighLE (Mᵀ*M) L) (hu : 0 ≤ u) (small : u*L ≤ r) :
    Bounded univ (tilt M u) r := by
  constructor
  · intro i j
    simp only [tilt,Matrix.mul_apply,transpose_apply]
    exact congrArg (u * ·) (sum_congr rfl fun k _ => mul_comm _ _)
  · intro x; rw [tilt_quad];exact mul_nonneg hu (mag_nonneg _ _)
  · intro x
    rw [tilt_quad]
    exact (mul_le_mul_of_nonneg_left (flip_cap M hL hl x) hu).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right small (mag_nonneg _ _))

theorem tilt_budget (M : Matrix K J ℝ) (u c : ℝ) :
    diagSum univ (tilt M u) + c*sqSum univ (tilt M u) =
    u*trace (Mᵀ*M) + c*u^2*energy (Mᵀ*M) := by
  rw [← (kernel_proxy M).1,← (kernel_proxy M).2]
  simp only [diagSum,sqSum,tilt,mul_pow,← mul_sum,energy,trace,diag_apply,mul_assoc]

/-- Choose the exponential tilt without dividing by a zero scale. -/
theorem chernoff_parameters (F c L t : ℝ) (hf : 0 ≤ F) (hc : 1 ≤ c)
    (hl : 0 < L) (ht : 0 < t) :
    ∃ u : ℝ, 0 < u ∧ u*L ≤ 1/(4*c) ∧
      c*u^2*F + t ≤ u*(8*c*(√(F*t)+L*t)) := by
  let D := √(F*t) + L*t
  have cp : 0 < c := by linarith
  have dp : 0 < D := by unfold D; positivity
  let u := t/(4*c*D)
  have up : 0 < u := by unfold u; positivity
  have eq : 4*c*u*D = t := by unfold u;field_simp;ring
  refine ⟨u,up,?_,?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 4*c)).mpr
    apply le_of_mul_le_mul_right _ ht
    have hd : L*t ≤ D := le_add_of_nonneg_left (sqrt_nonneg _)
    linarith only [eq,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4*c*u)]
  · have hsq : F*t ≤ D^2 :=
      (sq_sqrt (by positivity : 0 ≤ F*t)).symm.le.trans
        (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right (by positivity : 0 ≤ L*t)) 2)
    have hmul : c*u^2*F ≤ t := by
      apply le_of_mul_le_mul_right _ ht
      calc
        _ = c*(u^2*(F*t)) := by ring
        _ ≤ (4*c)^2*(u^2*D^2) := mul_le_mul (by nlinarith)
          (mul_le_mul_of_nonneg_left hsq (sq_nonneg u)) (by positivity) (sq_nonneg _)
        _ = t*t := by rw [← mul_pow, ← mul_pow,← mul_assoc,eq,sq]
    change _ ≤ u * (8*c*D)
    nlinarith only [hmul,eq]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem quadratic_tail (g : Ω → K → ℝ) (b : ℝ) (hb : 1 ≤ b)
    (inp : ∀ i, Input μ (fun w => g w i) b)
    (ind : iIndepFun (fun i w => g w i) μ)
    (M : Matrix K J ℝ) (L t : ℝ) (hl : rayleighLE (Mᵀ*M) L) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    μ.real {w | trace (Mᵀ*M) + 8*charge b*(√(energy (Mᵀ*M)*t)+L*t) <
      mag univ (g w ᵥ* M)} ≤ exp (-t) := by
  classical
  rcases ht.eq_or_lt with he|hp
  · rw [← he,neg_zero,exp_zero];exact measureReal_le_one
  rcases hL.eq_or_lt with he|lp
  · have htr : 0 ≤ trace (Mᵀ*M) := (energy_trace' M) ▸ energy_nonneg M
    refine le_trans (measureReal_mono (s₂ := ∅) ?_ (measure_ne_top _ _)) (by rw [measureReal_empty]; exact (exp_pos _).le)
    intro w hw
    have mz := flip_cap M hL hl (g w)
    rw [← he,zero_mul] at mz
    have pos : 0 ≤ trace (Mᵀ*M) + 8*charge b*(√(energy (Mᵀ*M)*t)+L*t) := by
      unfold charge
      positivity
    exact (not_lt_of_ge (mz.trans pos)) hw
  let c := charge b
  have hc : 1 ≤ c := hb.trans (charge_ge _ hb)
  have cp : 0 < c := by linarith
  obtain ⟨u,up,small,hcost⟩ := chernoff_parameters _ _ _ _ (energy_nonneg (Mᵀ*M)) hc lp hp
  let r := 1/(4*c)
  have hr : 0 < r := by unfold r; positivity
  have hqr := tilt_bounded M hL hl up.le small
  have hmg := quadratic_mgf μ hb hr (show 4*c*r=1 by unfold r;field_simp)
    (fun i w => g w i) inp ind univ _ hqr
  simp only [tilt_quad,tilt_budget] at hmg
  let D := trace (Mᵀ*M) + 8*c*(√(energy (Mᵀ*M)*t)+L*t)
  have mk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hmg.1 (exp (u*D))
  apply le_of_mul_le_mul_left _ (exp_pos (u*D))
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
    (exp_pos _).le) (mk.trans (hmg.2.trans ?_))
  · intro w hw
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hw) up.le)
  · rw [← exp_add]
    apply exp_le_exp.mpr
    unfold D c
    unfold c at hcost
    linarith only [hcost]

theorem factor_tail [Fintype I] (g : Ω → K × I → ℝ) (b : ℝ) (hb : 1 ≤ b)
    (inp : ∀ i, Input μ (fun w => g w i) b)
    (ind : iIndepFun (fun i w => g w i) μ) (J : Type*) [Fintype J] :
    factorTail μ g (8*charge b) J := by
  intro M L t hl hL ht
  exact (quadratic_tail μ g b hb inp ind M L t hl hL ht).trans (by linarith [exp_pos (-t)])

end Atlas.Preconditioning.HW
