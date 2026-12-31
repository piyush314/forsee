import Atlas.Preconditioning
import Atlas.Supplement
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Endpoint convention and the four-dimensional transform comparison. -/
noncomputable section
namespace Atlas.Preconditioning
open Matrix Finset

/-- Strict half-step dither excludes the two boundary ties. -/
theorem dither_headroom (q : ℤ) (x d Δ : ℝ) (hp : 0 < Δ)
    (hx : |x| ≤ q*Δ) (hd : |d| < Δ/2) :
    let k := ⌊(x+d)/Δ + 1/2⌋;
    -q ≤ k ∧ k ≤ q ∧ |(k:ℝ)*Δ - d| ≤ q*Δ + Δ/2 := by
  intro k
  rw [abs_le] at hx
  rw [abs_lt] at hd
  have hl : -q ≤ k := by
    apply Int.le_floor.mpr
    rw [Int.cast_neg, ← sub_le_iff_le_add, le_div_iff₀ hp]
    linarith
  have hr : k < q+1 := by
    apply Int.floor_lt.mpr
    rw [Int.cast_add, Int.cast_one, ← lt_sub_iff_add_lt, div_lt_iff₀ hp]
    linarith
  have hu : k ≤ q := by omega
  refine ⟨hl,hu,abs_le.mpr ?_⟩
  have a : -(q:ℝ) ≤ k := by exact_mod_cast hl
  have b : (k:ℝ) ≤ q := by exact_mod_cast hu
  constructor <;> linarith [mul_le_mul_of_nonneg_right a hp.le, mul_le_mul_of_nonneg_right b hp.le]

/-- RTN at a signed INT8 grid with known positive peak R. -/
def round127 (R z : ℝ) := (⌊z * 127 / R + 1/2⌋ : ℤ) * (R/127)

theorem round127_value (r z : ℝ) (k : ℤ) (h : (k:ℝ) ≤ z*127/r+1/2 ∧ z*127/r+1/2 < (k:ℝ)+1) :
    round127 r z = (k:ℝ)*(r/127) := by
  rw [round127, Int.floor_eq_iff.mpr h]

theorem grid0 : round127 1 1 = (127:ℝ)*(1/127) := by
  rw [round127_value _ _ (127) (by norm_num)]
  norm_num

theorem grid1 : round127 1 0 = (0:ℝ)*(1/127) := by
  rw [round127_value _ _ (0) (by norm_num)]
  norm_num

theorem grid2 : round127 (1/2) (1/2) = (127:ℝ)*((1/2)/127) := by
  rw [round127_value _ _ (127) (by norm_num)]
  norm_num

theorem grid3 : round127 (1/2) (-(1/2)) = (-127:ℝ)*((1/2)/127) := by
  rw [round127_value _ _ (-127) (by norm_num)]
  norm_num

theorem grid4 : round127 (3/2) (1/2) = (42:ℝ)*((3/2)/127) := by
  rw [round127_value _ _ (42) (by norm_num)]
  norm_num

theorem grid5 : round127 (3/2) (-(1/2)) = (-42:ℝ)*((3/2)/127) := by
  rw [round127_value _ _ (-42) (by norm_num)]
  norm_num

theorem grid6 : round127 (3/2) (3/2) = (127:ℝ)*((3/2)/127) := by
  rw [round127_value _ _ (127) (by norm_num)]
  norm_num

def sample4 : Fin 4 → ℝ := ![1,1,1,0]
def walsh4 : Matrix (Fin 4) (Fin 4) ℝ := !![
  1/2,  1/2,  1/2,  1/2;
  1/2, -1/2,  1/2, -1/2;
  1/2,  1/2, -1/2, -1/2;
  1/2, -1/2, -1/2,  1/2]

theorem sample_rotated : vecMul sample4 walsh4 = ![3/2,1/2,1/2,-1/2] := by
  funext i
  fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_succ, sample4, walsh4]

theorem walsh_exact : walsh4ᵀ = walsh4 ∧ walsh4.map (round127 (1/2)) = walsh4 ∧
    walsh4 * walsh4 = 1 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [transpose_apply, Matrix.map_apply, walsh4, grid0, grid1, grid2, grid3, grid4, grid5, grid6, mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply]

theorem sample_exact :
    vecMul (fun i => round127 1 (sample4 i))
      ((1 : Matrix (Fin 4) (Fin 4) ℝ).map (round127 1)) = sample4 := by
  have e : (1 : Matrix (Fin 4) (Fin 4) ℝ).map (round127 1) = 1 := by
    ext i j
    by_cases h : i = j <;> norm_num [Matrix.one_apply, h, grid0, grid1]
  rw [e, vecMul_one]
  funext i
  fin_cases i <;> norm_num [sample4, grid0, grid1]

theorem sample_error :
    (∑ j, (vecMul (fun i => round127 (3/2) (vecMul sample4 walsh4 i))
       (walsh4ᵀ.map (round127 (1/2))) j - sample4 j)^2) = 3/64516 := by
  rw [sample_rotated, walsh_exact.1, walsh_exact.2.1]
  norm_num [vecMul, dotProduct, Fin.sum_univ_succ, sample4, walsh4,grid4,grid5,grid6]

/-- Dither loss on the same 1×4 by 4×4 pair. The two arguments are the
row peak and the common column peak. -/
def sampleDither (r s c : ℝ) :=
  c * (r^2 * 4 + 4*s^2 * 3) + 4*c^2*r^2*(4*s^2)

theorem quantizer_reversal (c : ℝ) (hc : 0 < c) :
    sampleDither (3/2) (1/2) c < sampleDither 1 1 c ∧
    0 < ∑ j, (vecMul (fun i => round127 (3/2) (vecMul sample4 walsh4 i))
       (walsh4ᵀ.map (round127 (1/2))) j - sample4 j)^2 := by
  rw [sample_error]
  exact ⟨by unfold sampleDither; linarith [ranking c hc], by norm_num⟩

end Atlas.Preconditioning
