import Atlas.JacobiRate
import Atlas.StructuredSpectrum

/-! Explicit rational budgets for the original spectralRun. One block of
K² rotations at least halves the squared off-diagonal mass while it
exceeds the precision floor. The tolerance controls the Frobenius norm
itself and therefore the absolute error of each ordered eigenvalue. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {k : ℕ}

def dyadicBudget (x : ℚ) := (⌈x⌉₊).log2 + 1

def precisionBudget (M : SquareQ k) (ε : ℚ) : ℕ :=
  dyadicBudget (32*(k+1:ℕ)*(frobMass M+1)/ε)

def rotationBudget (M : SquareQ k) (ε : ℚ) : ℕ :=
  (k+1)^2 * dyadicBudget (offMass M / ε^2)

theorem dyadic_large {x : ℚ} {b : ℕ} (hb : dyadicBudget x ≤ b) : x ≤ 2^b := by
  have ht : ⌈x⌉₊ < 2^(dyadicBudget x) := Nat.lt_log2_self
  have ht' : (⌈x⌉₊:ℚ) < 2^(dyadicBudget x) := by exact_mod_cast ht
  exact ((Nat.le_ceil x).trans ht'.le).trans (pow_le_pow_right₀ (by norm_num) hb)

theorem half_block (k : ℕ) : decayQ k ^ ((k+1)^2) ≤ (1:ℚ)/2 := by
  have hc := zero_lt_one.trans_le (cells_one k)
  let u := 1/cellsQ k
  have hu : 0 < u := by unfold u;positivity
  have hu' : 1 + cellsQ k*u = 2 := by unfold u;field_simp;ring
  have hb : (2:ℚ) ≤ (1+u)^((k+1)^2) := by
    rw [←hu']
    exact one_add_mul_le_pow (by linarith) _
  have hs : 0 ≤ decayQ k := (decay_range k).1
  have h : decayQ k*(1+u) ≤ 1 := by
    change (1-u)*(1+u) ≤ 1
    nlinarith [sq_nonneg u]
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<2)]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hs _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hs (by positivity)) h

theorem rotation_accuracy (M : SquareQ k) {ε : ℚ} (he : 0 < ε)
    {fuel : ℕ} (hf : rotationBudget M ε ≤ fuel) :
    decayQ k ^ fuel * offMass M ≤ ε^2 := by
  let n := dyadicBudget (offMass M / ε^2)
  have h : decayQ k ^ fuel ≤ 1 / (2:ℚ)^n := by
    refine (pow_le_pow_of_le_one (decay_range k).1 (decay_range k).2.le hf).trans ?_
    change decayQ k ^ ((k+1)^2*n) ≤ _
    rw [pow_mul,← one_pow n (M := ℚ),← div_pow]
    exact pow_le_pow_left₀ (pow_nonneg (decay_range k).1 _) (half_block k) _
  refine (mul_le_mul_of_nonneg_right h (off_nonnegative M)).trans ?_
  have hx : offMass M / ε^2 ≤ 2^n := dyadic_large (le_refl _)
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm (ε^2)]
  exact (div_le_iff₀ (by positivity)).mp hx

theorem precision_accuracy (M : SquareQ k) {ε : ℚ} (he : 0 < ε)
    {bits : ℕ} (hb : precisionBudget M ε ≤ bits) :
    maxResidualQ M bits ≤ ε^2 := by
  let K : ℚ := (k+1:ℕ)
  let T := 16*(frobMass M+1)/2^bits
  have hp : 0 ≤ frobMass M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h : 32*K*(frobMass M+1)/ε ≤ 2^bits := dyadic_large hb
  have h' : 2*K*T ≤ ε := by
    unfold T
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ he).mp h]
  have h'' : 0 ≤ 2*K*T := by unfold K T;positivity
  calc
    _ = 2*K^2*T^2 := by unfold maxResidualQ cellsQ;rw [Nat.cast_pow]
    _ ≤ (2*K*T)^2 := by nlinarith [sq_nonneg (K*T)]
    _ ≤ _ := pow_le_pow_left₀ h'' h' _

theorem spectral_accuracy (M : SquareQ k) (hm : Mᵀ = M) (t : ℕ)
    {ε : ℚ} (he : 0 < ε) {bits fuel : ℕ}
    (hb : precisionBudget M ε ≤ bits) (hf : rotationBudget M ε ≤ fuel) :
    (spectralRun M t bits fuel).residualSq ≤ ε^2 :=
  (spectral_rate M hm t bits fuel).trans
    (max_le (precision_accuracy M he hb) (rotation_accuracy M he hf))

theorem cast_hermitian (M : SquareQ k) (hm : Mᵀ = M) : (castR M).IsHermitian := by
  unfold IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,← lift_transpose,hm]

theorem eigenvalue_accuracy (M : SquareQ k) (hm : Mᵀ = M) (t : ℕ)
    {ε : ℚ} (he : 0 < ε) {bits fuel : ℕ}
    (hb : precisionBudget M ε ≤ bits) (hf : rotationBudget M ε ≤ fuel)
    (i : Fin (k+1)) :
    |ranked (cast_hermitian M hm) i - ((spectralRun M t bits fuel).diagonal i : ℝ)| ≤
    (ε : ℝ) := by
  apply abs_le_of_sq_le_sq _ (Rat.cast_pos.mpr he).le
  have h := spectral_accuracy M hm t he hb hf
  simp only [spectralRun,storeMatrix_eq,materialize_eq] at h ⊢
  exact (compression_error M _ _ (ordered_frame _ _ _).1 i).trans
    (by exact_mod_cast h)

end Atlas.Preconditioning.Fold.Structured
