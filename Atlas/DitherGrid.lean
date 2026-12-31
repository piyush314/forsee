import Atlas.RoundingExtensions
import Atlas.Quantizers

/-! Subtractive dither on the finite grid. At the decision boundary choose
the lower integer. The endpoint ties form a null set. -/
noncomputable section
namespace Atlas.Preconditioning
open MeasureTheory Set Atlas.Discrepancy

def boundedResidual (q k : ℤ) (d r u : ℝ) :=
  let index := if u ≤ d/2-r then k else k+1
  (max (-q) (min q index) : ℤ) * d - u - (k*d + r)

theorem finite_cell (q k : ℤ) (d r u : ℝ) (hd : 0 < d)
    (hr : 0 ≤ r) (hr' : r < d) (h : |k*d + r| ≤ q*d) (hu : u ∈ Ioo (-d/2) (d/2)) :
    boundedResidual q k d r u = ditherError d r u := by
  rw [abs_le] at h
  have low : -q ≤ k := by
    by_contra! e
    have a : (k:ℝ) + 1 ≤ -(q:ℝ) := by exact_mod_cast (show k+1 ≤ -q by omega)
    nlinarith [mul_le_mul_of_nonneg_right a hd.le]
  have up : k ≤ q := by
    by_contra! e
    have a : (q:ℝ) < k := by exact_mod_cast e
    nlinarith
  unfold boundedResidual ditherError
  split_ifs with hs <;> dsimp only
  · rw [min_eq_right up,max_eq_right low];ring
  · have rpos : 0 < r := by linarith [hu.2]
    have uk : k + 1 ≤ q := by
      apply Int.add_one_le_iff.mpr
      exact lt_of_le_of_ne up (by intro e; rw [e] at h;linarith)
    rw [min_eq_right uk, max_eq_right (show -q ≤ k+1 by omega)]
    push_cast
    ring

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem interior_ae {d : ℝ} (hd : 0 < d) {U : Ω → ℝ} (hU : CellUniform μ d U) :
    ∀ᵐ w ∂μ, U w ∈ Ioo (-d/2) (d/2) := by
  rw [ae_iff]
  change μ (U ⁻¹' Ioo (-d/2) (d/2))ᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [measureReal_compl (hU.1 measurableSet_Ioo),show μ.real univ = 1 by simp,
    cell_event μ hd hU _ measurableSet_Ioo]
  have e : (∫ u in (-d/2)..(d/2), (Ioo (-d/2) (d/2)).indicator (1 : ℝ → ℝ) u) =
      ∫ _u in (-d/2)..(d/2), (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ x ∂volume, x ≠ d/2 from ae_iff.mpr (by simp)] with x hx h
    rw [uIoc_of_le (by linarith : -d/2 ≤ d/2)] at h
    exact indicator_of_mem (show x ∈ Ioo (-d/2) (d/2) from ⟨h.1,lt_of_le_of_ne h.2 hx⟩) _
  rw [e,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  field_simp

theorem bounded_dither_law (q : ℤ) (x d : ℝ) (hd : 0 < d) (hx : |x| ≤ q*d)
    {U : Ω → ℝ} (hU : CellUniform μ d U) :
    let k := ⌊x/d⌋
    let r := x - k*d
    CellUniform μ d (fun w => boundedResidual q k d r (U w)) := by
  intro k r
  have hr : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hd).mp (Int.floor_le (x/d)))
  have hr' : r < d := by
    have e : x < ((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/d))
    unfold r; linarith
  have eq : (k:ℝ)*d + r = x := by unfold r;ring
  have same : (fun w => boundedResidual q k d r (U w)) =ᵐ[μ] fun w => ditherError d r (U w) := by
    filter_upwards [interior_ae μ hd hU] with w hw
    exact finite_cell q k d r _ hd hr hr' (by rw [eq];exact hx) hw
  constructor
  · have e : (fun w => boundedResidual q k d r (U w)) =
        fun w => if U w ≤ d/2-r then (max (-q) (min q k) : ℤ)*d-U w-(k*d+r)
          else (max (-q) (min q (k+1)) : ℤ)*d-U w-(k*d+r) := by
      funext w
      unfold boundedResidual
      split <;> rfl
    rw [e]
    exact Measurable.ite (measurableSet_le hU.1 measurable_const)
      ((measurable_const.sub hU.1).sub_const _) ((measurable_const.sub hU.1).sub_const _)
  · intro f hm hf
    refine (integral_congr_ae ?_).trans ((dither_uniform μ hU hr hr'.le).2 f hm hf)
    exact same.mono fun _ h => congrArg f h

end Atlas.Preconditioning
