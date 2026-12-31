import Atlas.Search
import Mathlib.Data.Fin.Tuple.Basic

/-! A rational formulation of the bounded two-sided geometric program.
The right factor is stored by columns, i.e. as Bᵀ. All ranges are tight. -/
namespace Atlas.Preconditioning.Fold
open Finset
variable {I J K F : Type*} [Fintype I] [Fintype J] [Fintype K] [Nonempty K]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def peak (a : K → F) := univ.sup' univ_nonempty (fun k => a k ^ 2)
def ranges (A : I → K → F) := ∑ i, peak (A i)
def power (A : I → K → F) := ∑ i, ∑ k, A i k ^ 2
def scale (A : I → K → F) (h : K → F) := fun i k => A i k * h k
def unscale (B : J → K → F) (h : K → F) := fun j k => B j k / h k

/-- e = 0 gives the leading score and e = Kc² the full score. -/
def objective (A : I → K → F) (B : J → K → F) (c e : F) (h : K → F) :=
  let X := scale A h
  let Y := unscale B h
  c * (ranges X * power Y + ranges Y * power X) + e * (ranges X * ranges Y)

omit [Fintype I] [Fintype J] [Nonempty K] [IsStrictOrderedRing F] in
theorem fold_preserves (A : I → K → F) (B : J → K → F) (h : K → F)
    (pos : ∀ k, 0 < h k) (i : I) (j : J) :
    (∑ k, scale A h i k * unscale B h j k) = ∑ k, A i k * B j k := by
  refine sum_congr rfl fun k _ => ?_
  unfold scale unscale
  have p := pos k
  field_simp
  ring

theorem ranges_nn (A : I → K → F) : 0 ≤ ranges A := by
  let k := Classical.choice ‹Nonempty K›
  exact sum_nonneg fun i _ => le_sup'_of_le (fun j => A i j ^ 2) (mem_univ k) (sq_nonneg _)

omit [Nonempty K] in
theorem power_nn (A : I → K → F) : 0 ≤ power A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem envelope_domination (A B : I → K → F) (v : F) (hv : 0 ≤ v)
    (bound : ∀ i k, A i k ^ 2 ≤ v * B i k ^ 2) :
    ranges A ≤ v * ranges B ∧ power A ≤ v * power B := by
  unfold ranges power
  rw [mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun i _ => sup'_le _ _ (fun k hk => ?_)
    exact (bound i k).trans (mul_le_mul_of_nonneg_left
      (le_sup' (fun l => B i l ^ 2) hk) hv)
  · refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun k _ => bound i k

/-- Only one side incurs the grid loss because every scale is rounded down.
No derivative estimate is needed, including when peak coordinates tie. -/
theorem fold_factor (A : I → K → F) (B : J → K → F) (c e ρ : F)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hρ : 1 ≤ ρ)
    (g h : K → F) (close : ∀ k, 0 < g k ∧ g k ≤ h k ∧ h k ≤ ρ*g k) :
    objective A B c e g ≤ ρ^2 * objective A B c e h := by
  have va := envelope_domination (scale A g) (scale A h) 1 zero_le_one (by
    intro i k
    obtain ⟨p,le,_⟩ := close k
    simp only [scale,mul_pow,one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le le 2) (sq_nonneg _))
  rw [one_mul,one_mul] at va
  have vb := envelope_domination (unscale B g) (unscale B h) (ρ^2) (sq_nonneg _) (by
    intro j k
    obtain ⟨p,le,b⟩ := close k
    have ph := p.trans_le le
    have pr : 0 ≤ ρ := zero_le_one.trans hρ
    simp only [unscale,div_pow]
    rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos p) (sq_pos_of_pos ph)]
    have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ph.le b 2) (sq_nonneg (B j k))
    exact s.trans_eq (by ring))
  have h1 := mul_le_mul va.1 vb.2 (power_nn _) (ranges_nn _)
  have h2 := mul_le_mul va.2 vb.1 (ranges_nn _) (power_nn _)
  have h3 := mul_le_mul va.1 vb.1 (ranges_nn _) (ranges_nn _)
  unfold objective
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc,
    mul_le_mul_of_nonneg_left h3 he]

theorem cast_peak (x : K → ℚ) :
    (↑(peak x) : ℝ) = peak (fun k => (x k : ℝ)) := by
  unfold peak
  obtain ⟨k,hk,e⟩ := exists_mem_eq_sup' univ_nonempty (fun i => x i ^ 2)
  apply le_antisymm
  · rw [e,Rat.cast_pow]
    exact le_sup' (fun i => (x i : ℝ)^2) hk
  · refine sup'_le _ _ fun i hi => ?_
    rw [← Rat.cast_pow]
    exact Rat.cast_mono (le_sup' (fun j => x j^2) hi)

theorem cast_objective (A : I → K → ℚ) (B : J → K → ℚ) (c e : ℚ) (h : K → ℚ) :
    (↑(objective A B c e h) : ℝ) = objective (fun i k => (A i k : ℝ))
      (fun j k => (B j k : ℝ)) (c:ℝ) (e:ℝ) (fun k => (h k:ℝ)) := by
  simp only [objective,ranges,power,scale,unscale,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,cast_peak,
    Rat.cast_div,Rat.cast_pow]
  rfl

end Atlas.Preconditioning.Fold
