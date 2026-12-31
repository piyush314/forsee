import Atlas.Preconditioning
import Atlas.Nuclear
import Mathlib.Analysis.Matrix
import Mathlib.MeasureTheory.Measure.Real

/-! Matrix reduction of Theorem B.1 and proof of Corollary B.2.
The external probability inequality is an explicit argument of the reduction. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset Matrix MeasureTheory Real
open Atlas.Nuclear
open scoped Matrix
variable {I K J Ω : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- Upper spectral bound on a covariance matrix, in Rayleigh form. -/
def rayleighLE (S : Matrix J J ℝ) (L : ℝ) :=
  ∀ x : J → ℝ, (∑ j, x j * ∑ l, S j l * x l) ≤ L * ∑ j, x j ^ 2

def weightedRows (d : I → K → ℝ) (B : Matrix K J ℝ) (i : I) : Matrix K J ℝ :=
  of fun k j => d i k * B k j

omit [Fintype I] [Fintype J] in
theorem covariance_entry (d : I → K → ℝ) (B : Matrix K J ℝ) (i : I) (j l : J) :
    ((weightedRows d B i)ᵀ * weightedRows d B i) j l =
      ∑ k, B k j * d i k ^ 2 * B k l := by
  simp only [mul_apply, transpose_apply, weightedRows, of_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem kernel_proxy (M : Matrix K J ℝ) :
    trace (M*Mᵀ) = trace (Mᵀ*M) ∧ energy (M*Mᵀ) = energy (Mᵀ*M) := by
  refine ⟨trace_mul_comm _ _, ?_⟩
  rw [energy_trace, energy_trace, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc M, trace_mul_comm M]
  simp only [Matrix.mul_assoc]

section Blocks
variable [DecidableEq I]

omit [Fintype J] in
theorem covariance_blocks (M : I → Matrix K J ℝ) :
    (blockDiagonal M)ᵀ * blockDiagonal M = blockDiagonal (fun i => (M i)ᵀ * M i) := by
  rw [blockDiagonal_transpose, blockDiagonal_mul]

theorem block_energy (S : I → Matrix J J ℝ) :
    energy (blockDiagonal S) = ∑ i, energy (S i) := by
  rw [energy_trace, blockDiagonal_transpose, ← blockDiagonal_mul, trace_blockDiagonal]
  exact sum_congr rfl fun i _ => (energy_trace _).symm

theorem block_rayleigh (S : I → Matrix J J ℝ) (L : ℝ) (h : ∀ i, rayleighLE (S i) L) :
    rayleighLE (blockDiagonal S) L := by
  intro x
  simp only [Fintype.sum_prod_type, blockDiagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [sum_comm, sum_comm (f := fun j i => x (j,i) ^ 2), mul_sum]
  exact sum_le_sum fun i _ => h i (fun j => x (j,i))

/-- Flatten the standardized entries in the same order as the diagonal blocks. -/
theorem block_action (g d : I → K → ℝ) (B : Matrix K J ℝ) :
    (∑ y, ((∑ x : K × I, g x.2 x.1 * blockDiagonal (weightedRows d B) x y))^2) =
      energy ((of fun i k => d i k * g i k) * B) := by
  simp only [Fintype.sum_prod_type, blockDiagonal_apply, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, if_true, energy, mul_apply, of_apply, weightedRows]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  refine congrArg (fun t : ℝ => t^2) (sum_congr rfl fun k _ => ?_)
  ring


/-- Hanson–Wright in rectangular factor form. This is a hypothesis about g
for *every* linear map M of the given dimensions, with explicit constant C.
HW.factor_tail proves it from independence and entrywise Orlicz bounds. -/
def factorTail [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → K × I → ℝ) (C : ℝ) (J : Type*) [Fintype J] :=
  ∀ (M : Matrix (K × I) (J × I) ℝ) (L t : ℝ), rayleighLE (Mᵀ*M) L → 0 ≤ L → 0 ≤ t →
    μ.real {ω | trace (Mᵀ*M) + C * (√(energy (Mᵀ*M) * t) + L*t) <
      ∑ y, (∑ x, g ω x * M x y)^2} ≤ 2*exp (-t)

/-- The exact statistics of (45) after the reduction. Apply to transposes for (46). -/
theorem row_concentration [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → I → K → ℝ)
    (d : I → K → ℝ) (B : Matrix K J ℝ) (C L t : ℝ)
    (hw : factorTail μ (fun ω x => g ω x.2 x.1) C J)
    (hl : ∀ i, rayleighLE ((weightedRows d B i)ᵀ * weightedRows d B i) L) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    let S := fun i => (weightedRows d B i)ᵀ * weightedRows d B i
    μ.real {ω | (∑ i, trace (S i)) + C * (√((∑ i, energy (S i)) * t) + L*t) <
      energy ((of fun i k => d i k * g ω i k) * B)} ≤ 2*exp (-t) := by
  intro S
  have r := hw (blockDiagonal (weightedRows d B)) L t
    (by rw [covariance_blocks]; exact block_rayleigh S L hl) hL ht
  simp only [covariance_blocks, trace_blockDiagonal, block_energy, block_action] at r
  exact r

end Blocks
variable [MeasurableSpace Ω]
section Certificate
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem frobenius_energy (M : Matrix I J ℝ) : ‖M‖ = √(energy M) := by
  simp only [frobenius_norm_def, Real.norm_eq_abs, Real.rpow_two, sq_abs, energy, sqrt_eq_rpow]

theorem halfstep_energy (E d : Matrix I J ℝ) (h : ∀ i j, |E i j| ≤ d i j) :
    ‖E‖ ≤ √(energy d) := by
  rw [frobenius_energy]
  exact sqrt_le_sqrt (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sq_le_sq.mpr ((h i j).trans (le_abs_self _)))

theorem product_ceiling (A E da : Matrix I K ℝ) (B F db : Matrix K J ℝ)
    (he : ∀ i k, |E i k| ≤ da i k) (hf : ∀ k j, |F k j| ≤ db k j)
    (U V : ℝ) (hu : energy (E*B) ≤ U) (hv : energy (A*F) ≤ V) :
    energy ((A+E)*(B+F) - A*B) ≤ (√U + √V + √(energy da)*√(energy db))^2 := by
  rw [error_expansion, ← Real.sq_sqrt (energy_nonneg _), ← frobenius_energy]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((frobenius_norm_mul E F).trans (mul_le_mul (halfstep_energy E da he)
      (halfstep_energy F db hf) (norm_nonneg _) (sqrt_nonneg _))))
  · rw [frobenius_energy]; exact sqrt_le_sqrt hu
  · rw [frobenius_energy]; exact sqrt_le_sqrt hv

end Certificate

theorem tail_budget (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1) :
    0 ≤ log (4/δ) ∧ 2 * exp (-log (4/δ)) = δ/2 := by
  refine ⟨log_nonneg ((one_le_div hδ).mpr (by linarith)), ?_⟩
  rw [exp_neg, exp_log (by positivity)]
  field_simp
  ring

/-- Equation (48), stated using the failure event. The two tail bounds can
be dependent. Their rates may be instantiated by (47) on each side. -/
theorem full_certificate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A da : Matrix I K ℝ) (B db : Matrix K J ℝ) (E : Ω → Matrix I K ℝ) (F : Ω → Matrix K J ℝ)
    (he : ∀ ω i k, |E ω i k| ≤ da i k) (hf : ∀ ω k j, |F ω k j| ≤ db k j)
    (U V : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1)
    (hu : ∀ t, 0 ≤ t → μ.real {ω | U t < energy (E ω * B)} ≤ 2*exp (-t))
    (hv : ∀ t, 0 ≤ t → μ.real {ω | V t < energy (A * F ω)} ≤ 2*exp (-t)) :
    let t := log (4/δ)
    μ.real {ω | (√(U t) + √(V t) + √(energy da)*√(energy db))^2 <
      energy ((A+E ω)*(B+F ω) - A*B)} ≤ δ := by
  intro t
  obtain ⟨ht,eq⟩ := tail_budget δ hδ h1
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hu t ht) (hv t ht)).trans ?_))
  · intro ω h
    change U t < energy (E ω * B) ∨ V t < energy (A * F ω)
    by_contra! hh
    exact not_lt_of_ge (product_ceiling A (E ω) da B (F ω) db (he ω) (hf ω)
      _ _ hh.1 hh.2) h
  · change 2*exp (-log (4/δ)) + 2*exp (-log (4/δ)) ≤ δ
    rw [eq]; linarith

end Atlas.Preconditioning
