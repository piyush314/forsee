import Atlas.StructuredJacobi
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! A posteriori certificate for rational spectral screening.
The cross-block mass of an orthogonal matrix between the first q+1 columns
and the complement of the first q rows is at least one. Applied to the
change of basis, this bounds each ordered eigenvalue error by the Frobenius
norm of the off-diagonal residual, including repeated eigenvalues. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {m n k : ℕ}
abbrev SquareR (k : ℕ) := Matrix (Fin (k+1)) (Fin (k+1)) ℝ

theorem axis_norm (U : SquareR k) (h : U*Uᵀ = 1) (i : Fin (k+1)) :
    ∑ j, U i j ^ 2 = 1 := by
  simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,if_true,sq]
    using congrFun (congrFun h i) i

theorem cross_mass (U : SquareR k) (h : U*Uᵀ = 1) (q : Fin (k+1)) :
    1 ≤ ∑ i ∈ (Iio q)ᶜ, ∑ j ∈ Iic q, U i j ^ 2 := by
  have hc : ∀ j, ∑ i, U i j ^ 2 = 1 :=
    axis_norm Uᵀ (by rw [transpose_transpose]; exact Matrix.mul_eq_one_comm.mp h)
  have ht : ∑ i, ∑ j ∈ Iic q, U i j ^ 2 = (q.val : ℝ) + 1 := by
    rw [sum_comm]
    simp [hc,Fin.card_Iic]
  have hp : ∑ i ∈ Iio q, ∑ j ∈ Iic q, U i j ^ 2 ≤ (q.val : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Iio q, ∑ j, U i j ^ 2 := sum_le_sum fun _ _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = _ := by simp [axis_norm U h,Fin.card_Iio]
  linarith only [sum_compl_add_sum (Iio q) (fun i => ∑ j ∈ Iic q, U i j ^ 2),ht,hp]

theorem ordered_upper {d e : Fin (k+1) → ℝ} (hd : Antitone d) (he : Antitone e)
    (U : SquareR k) (h : U*Uᵀ = 1) (q : Fin (k+1)) (hq : d q ≤ e q) :
    (e q - d q)^2 ≤ ∑ i, ∑ j, ((e j - d i)*U i j)^2 := by
  calc
    _ ≤ (e q - d q)^2 * ∑ i ∈ (Iio q)ᶜ, ∑ j ∈ Iic q, U i j ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (cross_mass U h q)
    _ ≤ ∑ i ∈ (Iio q)ᶜ, ∑ j ∈ Iic q, ((e j - d i)*U i j)^2 := by
      simp only [mul_sum]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have h1 : q ≤ i := not_lt.mp (by simpa using hi)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hq)
        (sub_le_sub (he (mem_Iic.mp hj)) (hd h1)) _) (sq_nonneg _)
    _ ≤ ∑ i ∈ (Iio q)ᶜ, ∑ j, ((e j - d i)*U i j)^2 :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _

theorem ordered_difference {d e : Fin (k+1) → ℝ} (hd : Antitone d) (he : Antitone e)
    (U : SquareR k) (h : U*Uᵀ = 1) (q : Fin (k+1)) :
    (e q - d q)^2 ≤ ∑ i, ∑ j, ((e j - d i)*U i j)^2 := by
  rcases le_total (d q) (e q) with hq|hq
  · exact ordered_upper hd he U h q hq
  have h' := ordered_upper he hd Uᵀ
    (by rw [transpose_transpose];exact Matrix.mul_eq_one_comm.mp h) q hq
  rw [sub_sq_comm,sum_comm] at h'
  simp only [transpose_apply,mul_pow] at h' ⊢
  exact h'.trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => by rw [sub_sq_comm])

noncomputable def castR (M : SquareQ k) : SquareR k := M.map (fun x => (x : ℝ))

theorem lift_product (M N : SquareQ k) : castR (M*N) = castR M * castR N := by
  ext
  simp [castR,Matrix.mul_apply]

theorem lift_transpose (M : SquareQ k) : castR Mᵀ = (castR M)ᵀ := rfl

theorem lift_orthogonal (U : Rotation k) : castR U.mat * (castR U.mat)ᵀ = 1 := by
  rw [← lift_transpose,← lift_product,U.rowsUnit]
  exact Matrix.map_one _ (by simp) (by simp)

theorem gram_hermitian (A : Rows m k) (B : Rows n k) :
    (castR (gramQ A B)).IsHermitian := by
  unfold IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,← lift_transpose,gram_symmetric]

noncomputable def ranked {G : SquareR k} (h : G.IsHermitian) (i : Fin (k+1)) :=
  h.eigenvalues (descending h.eigenvalues i)

theorem ranked_frame {G : SquareR k} (h : G.IsHermitian) :
    ∃ V : SquareR k, V*Vᵀ = 1 ∧ G*V = V*diagonal (ranked h) := by
  let W := (h.eigenvectorUnitary : SquareR k)
  have hw : W*star W = 1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] at hw
  let r := descending h.eigenvalues
  refine ⟨W.submatrix id r,?_,?_⟩
  · rw [transpose_submatrix,← Matrix.submatrix_mul _ _ _ r _ (descending_bijective _),hw]
    rfl
  ext i j
  rw [Matrix.mul_diagonal,mul_comm]
  exact congrFun (h.mulVec_eigenvectorBasis (r j)) i

theorem residual_mass (D : SquareQ k) (U : SquareR k) (h : U * Uᵀ = 1)
    (e : Fin (k+1) → ℝ) (he : castR D * U = U * diagonal e) :
    ∑ i, ∑ j, ((e j - (castR D).diag i)*U i j)^2 = (offMass D : ℝ) := by
  let normSq := fun M : SquareR k => trace (M*Mᵀ)
  let R := castR D - diagonal (castR D).diag
  have hs (M : SquareR k) : normSq M = ∑ i, ∑ j, M i j ^ 2 := by
    simp only [normSq,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]
  calc
    _ = normSq (R*U) := by
      rw [hs]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show R*U = _ from Matrix.sub_mul _ _ _,he,Matrix.sub_apply,Matrix.mul_diagonal,
          Matrix.diagonal_mul,sub_mul,mul_comm (e j)]
    _ = normSq R := by
      unfold normSq
      rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc R U,h,Matrix.mul_one]
    _ = _ := by
      rw [hs]
      simp only [offMass,Rat.cast_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h' : i = j <;> simp [R,castR,Matrix.diagonal_apply,h']

theorem compression_error (M : SquareQ k) (h : (castR M).IsHermitian)
    (U : Rotation k) (hs : Antitone (compressQ M U).diag) (i : Fin (k+1)) :
    (ranked h i - ((compressQ M U).diag i : ℝ))^2 ≤ (offMass (compressQ M U) : ℝ) := by
  obtain ⟨V,hV,he⟩ := ranked_frame h
  let Q := castR U.mat
  have hQ : Q*Qᵀ = 1 := lift_orthogonal U
  have hT : (Qᵀ*V)*(Qᵀ*V)ᵀ = 1 := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V,hV,Matrix.one_mul]
    exact Matrix.mul_eq_one_comm.mp hQ
  have hE : castR (compressQ M U) * (Qᵀ*V) = (Qᵀ*V) * diagonal (ranked h) := by
    rw [compress_eq,lift_product,lift_product,lift_transpose]
    change (Qᵀ * castR M * Q) * (Qᵀ*V) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,hQ,Matrix.one_mul,Matrix.mul_assoc,he,Matrix.mul_assoc]
  have hd : Antitone (castR (compressQ M U)).diag := fun _ _ hij => Rat.cast_le.mpr (hs hij)
  rw [←residual_mass _ _ hT _ hE]
  exact ordered_difference hd (descending_order _) _ hT i

/-- Every reported sorted value is certified against the corresponding
true eigenvalue of the real weighted Gram. No gap or convergence hypothesis. -/
theorem spectral_certificate (A : Rows m k) (B : Rows n k) (t bits fuel : ℕ) (s : SpectrumQ k)
    (hs : spectralData A B t bits fuel = some s) (i : Fin (k+1)) :
    (ranked (gram_hermitian A B) i - (s.diagonal i : ℝ))^2 ≤ (s.residualSq : ℝ) := by
  unfold spectralData at hs
  split at hs
  · contradiction
  obtain rfl := Option.some.inj hs
  simp only [spectralRun,storeMatrix_eq,materialize_eq]
  exact compression_error _ _ _ (ordered_frame _ _ _).1 i

/-- The reported mass is also the sum of the squared residuals of the
eigenvector equations, in the unrotated coordinates. -/
theorem frame_residual (M : SquareQ k) (t bits fuel : ℕ) :
    let s := spectralRun M t bits fuel
    let W := s.basis.mat
    ∑ i, ∑ j, ((M*W) i j - W i j * s.diagonal j)^2 = s.residualSq := by
  simp only [spectralRun,storeMatrix_eq,materialize_eq]
  let U := orderedFrame M bits fuel
  let W := U.mat
  let D := compressQ M U
  let R := D - diagonal D.diag
  have hs (X : SquareQ k) : trace (X*Xᵀ) = ∑ i, ∑ j, X i j ^ 2 := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]
  have hR : W*R = M*W - W*diagonal D.diag := by
    have hD : W*D = M*W := by
      change U.mat * compressQ M U = M * U.mat
      rw [compress_eq,←Matrix.mul_assoc,←Matrix.mul_assoc,U.rowsUnit,Matrix.one_mul]
    rw [show W*R = _ from Matrix.mul_sub _ _ _,hD]
  change ∑ i, ∑ j, ((M*W) i j - W i j * D.diag j)^2 = offMass D
  calc
    _ = trace ((W*R)*(W*R)ᵀ) := by
      rw [hs,hR]
      simp only [Matrix.sub_apply,Matrix.mul_diagonal]
    _ = trace (R*Rᵀ) := by
      have hw : Wᵀ * W = 1 := U.columnsUnit
      rw [trace_mul_comm,transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc _ Wᵀ,hw,
        Matrix.mul_one,trace_mul_comm]
    _ = _ := by
      rw [hs]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [R,Matrix.diagonal_apply,h]

theorem zero_residual_exact (M : SquareQ k) (t bits fuel : ℕ)
    (h : (spectralRun M t bits fuel).residualSq = 0) :
    let s := spectralRun M t bits fuel
    M * s.basis.mat = s.basis.mat * diagonal s.diagonal := by
  let s := spectralRun M t bits fuel
  let W := s.basis.mat
  let f := fun i j => ((M*W) i j - W i j * s.diagonal j)^2
  have hs : ∑ i, ∑ j, f i j = 0 := (frame_residual M t bits fuel).trans h
  ext i j
  rw [Matrix.mul_diagonal]
  have h1 : f i j ≤ ∑ l, f i l := single_le_sum (f := f i) (fun _ _ => sq_nonneg _) (mem_univ _)
  have h2 : ∑ l, f i l ≤ ∑ r, ∑ l, f r l :=
    single_le_sum (f := fun r => ∑ l, f r l)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ((h1.trans h2).trans_eq hs) (sq_nonneg _)))

end Atlas.Preconditioning.Fold.Structured
