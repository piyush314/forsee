import Atlas.NuclearExtensions
import Atlas.SignTail

/-!
# Probabilistic finite-set flattening

Use a fixed orthogonal matrix with one constant row. Left invariance turns
independent coordinate reflections in this basis into symmetries of the
Haar law. The same tail estimate applies to the randomized Hadamard map.
-/

noncomputable section
namespace Atlas.Nuclear
open Matrix Finset MeasureTheory
open scoped Matrix BigOperators
variable {I K Ω : Type*} [Fintype I] [Fintype K] [Nonempty K]
  [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A chosen row of an orthogonal matrix can be made constant. -/
theorem uniform_row [DecidableEq K] (j : K) :
    ∃ B : Matrix K K ℝ, B * Bᵀ = 1 ∧ ∀ i, B j i = 1 / Real.sqrt (Fintype.card K) := by
  let U : Matrix K Unit ℝ := Matrix.of fun _ _ => 1 / Real.sqrt (Fintype.card K)
  have hd : 0 < (Fintype.card K : ℝ) := by positivity
  have hu : Uᵀ * U = 1 := by
    ext i k
    have he : i = k := Subsingleton.elim _ _
    simp only [Matrix.mul_apply, transpose_apply, U, of_apply, ← sq, div_pow,
      Real.sq_sqrt hd.le, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, he, Matrix.one_apply_eq]
    field_simp
  obtain ⟨L, e, hl, he⟩ := align_columns U hu
  let f := Equiv.swap j (e ())
  refine ⟨L.submatrix f id, ?_, fun i => ?_⟩
  · rw [transpose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.mul_eq_one_comm.mp hl, submatrix_one_equiv]
  · have h : Lᵀ * (L * U) = U := by rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
    have hh := congrArg (fun M : Matrix K Unit ℝ => M i ()) h
    change L (f j) i = _
    rw [show f j = e () from Equiv.swap_apply_left _ _]
    change (Lᵀ * (L * U)) i () = _ at hh
    rw [Matrix.mul_apply] at hh
    simp only [he] at hh
    simpa [U] using hh

/-- Transfer a sign-symmetric sum of energy at most E to a coordinate
scaled by 1/√d. Zero energy gives the empty failure event. -/
theorem normalized_tail (X : K → Ω → ℝ) (Y : Ω → ℝ) (E : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hf : ∀ i, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      (∀ w, X i (T w) = - X i w) ∧ ∀ j, j ≠ i → ∀ w, X j (T w) = X j w)
    (he : ∀ w, (∑ i, X i w ^ 2) ≤ E)
    (hs : ∀ w, (∑ i, X i w) = Real.sqrt (Fintype.card K) * Y w)
    (L : ℝ) (hL : 0 ≤ L) :
    μ.real {w | 2 * L / Fintype.card K * E < Y w ^ 2} ≤ 2 * Real.exp (-L) := by
  let r := Real.sqrt E
  let Z : K → Ω → ℝ := fun i w => X i w / r
  have hz (i : K) : ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      (∀ w, Z i (T w) = - Z i w) ∧ ∀ j, j ≠ i → ∀ w, Z j (T w) = Z j w := by
    obtain ⟨T, ht, hi, hj⟩ := hf i
    exact ⟨T, ht, fun w => by simp [Z, hi, neg_div], fun j h w => by simp [Z, hj j h]⟩
  have hen (w : Ω) : (∑ i, Z i w ^ 2) ≤ 1 := by
    have hp : 0 ≤ E := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans (he w)
    simp only [Z, div_pow, ← Finset.sum_div, r, Real.sq_sqrt hp]
    rcases hp.eq_or_lt with h|h
    · simp [← h]
    · exact (div_le_iff₀ h).mpr (by simpa using he w)
  apply le_trans _ (Atlas.Preconditioning.sign_tail μ Z
    (fun i => (hm i).div_const r) hz hen L hL)
  refine measureReal_mono ?_
  intro w hw
  change 2 * L / Fintype.card K * E < Y w ^ 2 at hw
  change 2 * L < (∑ i, Z i w) ^ 2
  have hd : 0 < (Fintype.card K : ℝ) := by positivity
  have hp : 0 ≤ E := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans (he w)
  rcases hp.eq_or_lt with h|h
  · have h0 (i : K) : X i w = 0 := by
      have hi := Finset.single_le_sum (f := fun j => X j w ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm ((hi.trans (he w)).trans_eq h.symm) (sq_nonneg _))
    have h1 := hs w
    simp only [h0, Finset.sum_const_zero] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left (Real.sqrt_pos.mpr hd).ne'
    simp [h2, ← h] at hw
  · simp only [Z, ← Finset.sum_div, hs, div_pow, mul_pow, Real.sq_sqrt hd.le, r,
      Real.sq_sqrt h.le]
    rw [lt_div_iff₀ h]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd, mul_comm (Y w ^ 2)] at hw
    exact hw

variable [DecidableEq K]

/-- Left invariance of the orthogonal random matrix, as realized for
example by left multiplication on the group with its Haar law. -/
def LeftSymmetric (W : Ω → Matrix K K ℝ) : Prop :=
  ∀ R : Matrix K K ℝ, R * Rᵀ = 1 →
    ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ ∀ w, W (T w) = R * W w

theorem haar_coordinate (W : Ω → Matrix K K ℝ)
    (hm : ∀ i j, Measurable (fun w => W w i j))
    (ho : ∀ w, W w * (W w)ᵀ = 1) (hl : LeftSymmetric μ W)
    (x : K → ℝ) (j : K) (L : ℝ) (hL : 0 ≤ L) :
    μ.real {w | 2 * L / Fintype.card K * (∑ i, x i ^ 2) < ((W w *ᵥ x) j) ^ 2} ≤
      2 * Real.exp (-L) := by
  obtain ⟨B, hb, hbj⟩ := uniform_row j
  have hbt := Matrix.mul_eq_one_comm.mp hb
  let X := fun i w => (Bᵀ *ᵥ (W w *ᵥ x)) i
  apply normalized_tail μ X _ _ _ _ _ _ L hL
  · intro i
    unfold X
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul
      (Finset.measurable_sum _ fun p _ => (hm k p).mul_const _)
  · intro i
    let v := fun k => if k = i then (-1 : ℝ) else 1
    let D := diagonal v
    have hd : D * Dᵀ = 1 := by
      unfold D
      rw [diagonal_transpose, diagonal_mul_diagonal]
      have h : (fun k => v k * v k) = (fun _ => (1 : ℝ)) := by
        funext k
        unfold v
        split <;> simp
      rw [h, diagonal_one]
    have hr : B * D * Bᵀ * (B * D * Bᵀ)ᵀ = 1 := by
      rw [transpose_mul, transpose_transpose, transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ Bᵀ B, hbt, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc B D,
        hd, Matrix.mul_one, hb]
    obtain ⟨T, ht, hw⟩ := hl _ hr
    have hx (k : K) (w : Ω) : X k (T w) = v k * X k w := by
      unfold X
      rw [hw, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hbt, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec]
    exact ⟨T, ht, fun w => by simp [hx, v], fun k hk w => by simp [hx, v, hk]⟩
  · intro w
    change (∑ k, (Bᵀ *ᵥ (W w *ᵥ x)) k ^ 2) ≤ _
    rw [frame_isometry B hb]
    have h := frame_isometry (W w)ᵀ (by rw [transpose_transpose, Matrix.mul_eq_one_comm.mp (ho w)]) x
    rw [transpose_transpose] at h
    exact h.le
  · intro w
    have h : B *ᵥ (Bᵀ *ᵥ (W w *ᵥ x)) = W w *ᵥ x := by
      rw [Matrix.mulVec_mulVec, hb, Matrix.one_mulVec]
    have ht : (∑ i, (1 / Real.sqrt (Fintype.card K)) * X i w) = (W w *ᵥ x) j := by
      simpa only [Matrix.mulVec, dotProduct, hbj, X] using congrFun h j
    rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul] at ht
    have hd : 0 < Real.sqrt (Fintype.card K) := by positivity
    exact (div_eq_iff hd.ne').mp ht |>.trans (mul_comm _ _)

/-- Independent fair signs through their coordinate-flip symmetries. -/
def SignSymmetric (s : K → Ω → ℝ) : Prop :=
  (∀ i, Measurable (s i)) ∧ (∀ i w, s i w ^ 2 = 1) ∧
  ∀ i, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    (∀ w, s i (T w) = - s i w) ∧ ∀ j, j ≠ i → ∀ w, s j (T w) = s j w

omit [DecidableEq K] in
theorem random_hadamard_coordinate (s : K → Ω → ℝ) (hs : SignSymmetric μ s)
    (H : Matrix K K ℝ) (hh : ∀ i j, H i j ^ 2 = 1 / (Fintype.card K : ℝ))
    (x : K → ℝ) (j : K) (L : ℝ) (hL : 0 ≤ L) :
    μ.real {w | 2 * L / Fintype.card K * (∑ i, x i ^ 2) <
      (∑ i, H j i * x i * s i w) ^ 2} ≤ 2 * Real.exp (-L) := by
  let X := fun i w => Real.sqrt (Fintype.card K) * (H j i * x i * s i w)
  apply normalized_tail μ X _ _ _ _ _ _ L hL
  · exact fun i => measurable_const.mul (measurable_const.mul (hs.1 i))
  · intro i
    obtain ⟨T, ht, hi, hk⟩ := hs.2.2 i
    exact ⟨T, ht, fun w => by simp [X, hi], fun k h w => by simp [X, hk k h]⟩
  · intro w
    have hd : 0 < (Fintype.card K : ℝ) := by positivity
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [X, mul_pow, Real.sq_sqrt hd.le, hh, hs.2.1, mul_one]
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_self hd.ne', one_mul]
  · intro w
    exact (Finset.mul_sum _ _ _).symm

variable [Nonempty I]

/-- Simultaneous Haar estimate for all observed vectors and coordinates,
including any zero inputs. Failure probability is bounded by δ. -/
theorem haar_family (W : Ω → Matrix K K ℝ)
    (hm : ∀ i j, Measurable (fun w => W w i j))
    (ho : ∀ w, W w * (W w)ᵀ = 1) (hl : LeftSymmetric μ W)
    (x : I → K → ℝ) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    let L := Real.log (2 * Fintype.card (I × K) / δ)
    μ.real (⋃ p : I × K, {w | 2 * L / Fintype.card K * (∑ i, x p.1 i ^ 2) <
      ((W w *ᵥ x p.1) p.2) ^ 2}) ≤ δ :=
  Atlas.Preconditioning.log_union μ (fun (p : I × K) t =>
    {w | 2 * t / Fintype.card K * (∑ i, x p.1 i ^ 2) < ((W w *ᵥ x p.1) p.2) ^ 2})
    (fun p => haar_coordinate μ W hm ho hl (x p.1) p.2) δ hδ h1

omit [DecidableEq K] in
/-- Simultaneous random-sign estimate for the same threshold. -/
theorem random_hadamard_family (s : K → Ω → ℝ) (hs : SignSymmetric μ s)
    (H : Matrix K K ℝ) (hh : ∀ i j, H i j ^ 2 = 1 / (Fintype.card K : ℝ))
    (x : I → K → ℝ) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    let L := Real.log (2 * Fintype.card (I × K) / δ)
    μ.real (⋃ p : I × K, {w | 2 * L / Fintype.card K * (∑ i, x p.1 i ^ 2) <
      (∑ i, H p.2 i * x p.1 i * s i w) ^ 2}) ≤ δ :=
  Atlas.Preconditioning.log_union μ (fun (p : I × K) t =>
    {w | 2 * t / Fintype.card K * (∑ i, x p.1 i ^ 2) < (∑ i, H p.2 i * x p.1 i * s i w) ^ 2})
    (fun p => random_hadamard_coordinate μ s hs H hh (x p.1) p.2) δ hδ h1

end Atlas.Nuclear
