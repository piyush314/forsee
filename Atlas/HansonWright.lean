import Atlas.HWBound

/-! Theorem B.1 from independent, centered, standardized sub-Gaussian entries.
For a zero noise scale the standardized entry may simply be zero. -/
noncomputable section
namespace Atlas.Preconditioning.HW
open Real MeasureTheory ProbabilityTheory Matrix Finset Atlas.Nuclear
open scoped Matrix
variable {Ω I K J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Integrability is explicit because an undefined Bochner integral in Lean is zero. -/
def scales (X : Ω → ℝ) : Set ℝ :=
  {s | 0 < s ∧ Integrable (fun w => exp (X w ^ 2 / s ^ 2)) μ ∧
    (∫ w, exp (X w ^ 2 / s ^ 2) ∂μ) ≤ 2}

def psiTwo (X : Ω → ℝ) := sInf (scales μ X)

structure Standardized (X : Ω → ℝ) (κ : ℝ) : Prop where
  measurable : Measurable X
  centered : (∫ w, X w ∂μ) = 0
  unit : (∫ w, X w^2 ∂μ) ≤ 1
  finiteScale : (scales μ X).Nonempty
  bound : psiTwo μ X ≤ κ

variable [IsProbabilityMeasure μ]

theorem scale_input {X : Ω → ℝ} {κ : ℝ} (h : Standardized μ X κ) (hk : 0 ≤ κ) :
    Input μ X ((κ+1)^2) := by
  obtain ⟨s,⟨hs,is',le⟩,lt⟩ := exists_lt_of_csInf_lt h.finiteScale
    (show sInf (scales μ X) < κ+1 from h.bound.trans_lt (by linarith))
  let b := (κ+1)^2
  have hb : 0 < b := by unfold b; positivity
  have hm := h.measurable
  have cmp (w : Ω) : exp (X w^2 / b) ≤ exp (X w^2 / s^2) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hs.le lt.le 2))
  have ie : Integrable (fun w => exp (X w^2 / b)) μ := by
    apply is'.mono'
    · apply Measurable.aestronglyMeasurable
      fun_prop
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact cmp w
  have i2 : Integrable (fun w => X w^2) μ := by
    apply (ie.const_mul b).mono' (hm.pow_const _).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),mul_comm,← div_le_iff₀ hb]
    linarith only [add_one_le_exp (X w^2/b)]
  have i1 : Integrable X μ := by
    apply ((integrable_const (μ := μ) (1:ℝ)).add i2).mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun w => ?_
    change ‖X w‖ ≤ 1 + X w^2
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (X w+1),sq_nonneg (X w-1)]
  exact ⟨hm,i1,i2,h.centered,h.unit,ie,(integral_mono ie is' cmp).trans le⟩

/-- A common constant for all dimensions, with no need to attain the infimum
in the definition of the Orlicz norm. -/
def constant (κ : ℝ) := 1024 * (κ+1)^4

theorem constant_eq (κ : ℝ) : constant κ = 8 * charge ((κ+1)^2) := by
  unfold constant charge;ring

variable [Fintype K] [Fintype J] [Fintype I]

/-- A positive-semidefinite one-sided Hanson–Wright inequality. It gives
exp(−t) in place of the allowed 2 exp(−t) for each single tail. -/
theorem hanson_wright (X : Ω → K → ℝ) (κ : ℝ) (hk : 0 ≤ κ)
    (hX : ∀ i, Standardized μ (fun w => X w i) κ)
    (hind : iIndepFun (fun i w => X w i) μ)
    (M : Matrix K J ℝ) (L t : ℝ) (hl : rayleighLE (Mᵀ*M) L) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    μ.real {w | trace (Mᵀ*M) + constant κ*(√(energy (Mᵀ*M)*t)+L*t) <
      ∑ j, (∑ i, X w i * M i j)^2} ≤ exp (-t) := by
  rw [constant_eq]
  exact quadratic_tail μ X _ (by nlinarith [sq_nonneg κ] : 1 ≤ (κ+1)^2)
    (fun i => scale_input μ (hX i) hk) hind M L t hl hL ht

theorem orlicz_factor_tail (g : Ω → K × I → ℝ) (κ : ℝ) (hk : 0 ≤ κ)
    (hX : ∀ i, Standardized μ (fun w => g w i) κ)
    (hind : iIndepFun (fun i w => g w i) μ) (J : Type*) [Fintype J] :
    factorTail μ g (constant κ) J := by
  rw [constant_eq]
  exact factor_tail μ g _ (by nlinarith [sq_nonneg κ] : 1 ≤ (κ+1)^2)
    (fun i => scale_input μ (hX i) hk) hind J

/-- Equation (47). The row noises are dᵢₖ times standardized entries gᵢₖ.
The block Rayleigh caps can be taken equal to the largest covariance norm. -/
theorem theorem_B1 [DecidableEq I] (g : Ω → I → K → ℝ)
    (d : I → K → ℝ) (B : Matrix K J ℝ) (κ L t : ℝ) (hk : 0 ≤ κ)
    (hg : ∀ i k, Standardized μ (fun w => g w i k) κ)
    (hind : iIndepFun (fun (p : K × I) w => g w p.2 p.1) μ)
    (hl : ∀ i, rayleighLE ((weightedRows d B i)ᵀ * weightedRows d B i) L)
    (hL : 0 ≤ L) (ht : 0 ≤ t) :
    let S := fun i => (weightedRows d B i)ᵀ * weightedRows d B i
    μ.real {w | (∑ i, trace (S i)) + constant κ * (√((∑ i, energy (S i)) * t) + L*t) <
      energy ((of fun i k => d i k * g w i k) * B)} ≤ 2*exp (-t) :=
  row_concentration μ g d B (constant κ) L t
    (orlicz_factor_tail μ _ κ hk (fun p => hg p.2 p.1) hind J) hl hL ht

/-- The right-hand factor by transposition. -/
theorem column_tail [DecidableEq J] (g : Ω → K → J → ℝ)
    (d : K → J → ℝ) (A : Matrix I K ℝ) (κ L t : ℝ) (hk : 0 ≤ κ)
    (hg : ∀ k j, Standardized μ (fun w => g w k j) κ)
    (hind : iIndepFun (fun (p : K × J) w => g w p.1 p.2) μ)
    (hl : ∀ j, let W := weightedRows (fun j k => d k j) Aᵀ j
               rayleighLE (Wᵀ * W) L)
    (hL : 0 ≤ L) (ht : 0 ≤ t) :
    let W := weightedRows (fun j k => d k j) Aᵀ
    let S := fun j => (W j)ᵀ * W j
    μ.real {w | (∑ j, trace (S j)) + constant κ * (√((∑ j, energy (S j)) * t) + L*t) <
      energy (A * of fun k j => d k j * g w k j)} ≤ 2*exp (-t) := by
  have h := theorem_B1 μ (fun w j k => g w k j) (fun j k => d k j) Aᵀ κ L t hk
    (fun j k => hg k j) hind hl hL ht
  have e (w : Ω) : energy (A * of fun k j => d k j * g w k j) =
      energy ((of fun j k => d k j * g w k j) * Aᵀ) := by
    rw [← energy_transpose,transpose_mul]
    rfl
  simp only [e]
  exact h

end Atlas.Preconditioning.HW
