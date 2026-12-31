import Atlas.Nuclear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.StarOrdered
import Mathlib.Topology.Order.Lattice
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# Existence and singular gauges

Diagonalize the right Gram matrix and retain precisely its positive modes.
This permits a second proof of the balancing infimum. The proof splits the
latent space and scales its unused components in opposite directions.
-/

noncomputable section
namespace Atlas.Nuclear
open Matrix Finset Filter Topology
open scoped Matrix BigOperators

section Spectral
variable {I J K D : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

/-- Orthogonal eigenvectors of the Gram matrix give pairwise orthogonal columns,
including zero columns, of the rotated input. -/
theorem gram_rotation [DecidableEq J] (C : Matrix I J ℝ) :
    ∃ (W : Matrix J J ℝ) (μ : J → ℝ), Wᵀ * W = 1 ∧ (∀ j, 0 ≤ μ j) ∧
      (C * W)ᵀ * (C * W) = diagonal μ := by
  have hp := posSemidef_conjTranspose_mul_self C
  let W : Matrix J J ℝ := hp.1.eigenvectorUnitary
  refine ⟨W, hp.1.eigenvalues, ?_, hp.eigenvalues_nonneg, ?_⟩
  · apply Matrix.mul_eq_one_comm.mp
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hp.1.eigenvectorUnitary.2)
  · rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Wᵀ]
    simpa [W, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using hp.1.star_mul_self_mul_eq_diagonal

/-- The real thin SVD exists even for a rank-zero rectangular matrix. -/
theorem thin_exists [DecidableEq J] (C : Matrix I J ℝ) :
    ∃ (s : Finset J) (sv : ThinSVD C s), ∀ d, 0 < sv.σ d := by
  obtain ⟨W, μ, hw, hm, hc⟩ := gram_rotation C
  let Z := C * W
  let s := univ.filter (fun i => μ i ≠ 0)
  let σ : s → ℝ := fun i => Real.sqrt (μ i)
  have hp (i : s) : 0 < σ i :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (hm i) (mem_filter.mp i.property).2.symm)
  let U : Matrix I s ℝ := Matrix.of fun i j => Z i j / σ j
  let V : Matrix J s ℝ := Matrix.of fun i j => W i j
  have hz (j : J) (hj : μ j = 0) (i : I) : Z i j = 0 := by
    have h : (∑ k, Z k j ^ 2) = 0 := by
      simpa only [Z, sq, Matrix.mul_apply, transpose_apply, diagonal_apply_eq, hj] using
        congrArg (fun M : Matrix J J ℝ => M j j) hc
    have hi := Finset.single_le_sum (f := fun k => Z k j ^ 2) (fun k _ => sq_nonneg _) (mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hi.trans_eq h) (sq_nonneg _))
  have hu : Uᵀ * U = 1 := by
    ext i j
    have h : (∑ k, Z k i * Z k j) = if i = j then μ i else 0 := by
      simpa only [Matrix.mul_apply, transpose_apply, Z, diagonal_apply, Subtype.val_inj] using
        congrArg (fun M : Matrix J J ℝ => M i j) hc
    simp only [Matrix.mul_apply, transpose_apply, U, of_apply, div_mul_div_comm,
      ← Finset.sum_div, h, Matrix.one_apply]
    split
    · subst j
      rw [← sq, show σ i ^ 2 = μ i from Real.sq_sqrt (hm i),
        div_self (mem_filter.mp i.property).2]
    · exact zero_div _
  have hv : Vᵀ * V = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, transpose_apply, V, of_apply, Matrix.one_apply,
      Subtype.val_inj] using congrArg (fun M : Matrix J J ℝ => M i j) hw
  refine ⟨s, ⟨U, V, σ, fun i => (hp i).le, hu, hv, ?_⟩, hp⟩
  have hzw : C = Z * Wᵀ := by
    rw [show Z = C * W from rfl, Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hw, Matrix.mul_one]
  ext i j
  apply Eq.trans (congrArg (fun M : Matrix I J ℝ => M i j) hzw)
  change (Z * Wᵀ) i j = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, U, V, of_apply,
    div_mul_cancel₀ _ (hp _).ne']
  symm
  rw [Finset.sum_coe_sort s (fun k => Z i k * W j k)]
  refine Fintype.sum_subset fun k hk => mem_filter.mpr ⟨mem_univ _, fun he => hk ?_⟩
  rw [hz k he, zero_mul]

variable [DecidableEq D]

/-- A positive thin decomposition has exactly as many modes as the rank. -/
theorem thin_rank {C : Matrix I J ℝ} (sv : ThinSVD C D) (hp : ∀ d, 0 < sv.σ d) :
    C.rank = Fintype.card D := by
  have h : sv.Uᵀ * C * sv.V = diagonal sv.σ := by
    rw [congrArg (fun M => sv.Uᵀ * M) sv.factor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sv.orthU, Matrix.one_mul,
      Matrix.mul_assoc, sv.orthV, Matrix.mul_one]
  have hd : (diagonal sv.σ).rank = Fintype.card D := by
    rw [Matrix.rank_diagonal]
    apply Fintype.card_congr
    exact ⟨Subtype.val, fun d => ⟨d, (hp d).ne'⟩, fun d => rfl, fun d => rfl⟩
  apply le_antisymm
  · rw [sv.factor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · rw [← hd, ← h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Coordinate padding in any feasible width. -/
theorem row_embedding [DecidableEq K] (h : Fintype.card D ≤ Fintype.card K) :
    ∃ H : Matrix D K ℝ, H * Hᵀ = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨(1 : Matrix K K ℝ).submatrix e id, ?_⟩
  rw [transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.one_mul, submatrix_one_embedding]

/-- Equation (10) as a minimum, for every width at least the rank. -/
theorem nuclear_minimum [DecidableEq K] {C : Matrix I J ℝ} (sv : ThinSVD C D)
    (hp : ∀ d, 0 < sv.σ d) (hk : C.rank ≤ Fintype.card K) :
    IsLeast {v | ∃ (X : Matrix I K ℝ) (Y : Matrix K J ℝ),
      X * Y = C ∧ v = energy X * energy Y} ((∑ d, sv.σ d) ^ 2) := by
  rw [thin_rank sv hp] at hk
  obtain ⟨H, hh⟩ := row_embedding hk
  obtain ⟨hc, he, hf⟩ := optimal_factors sv H hh
  refine ⟨⟨_, _, hc, ?_⟩, ?_⟩
  · rw [he, hf, sq]
  · rintro _ ⟨X, Y, h, rfl⟩
    exact svd_energy_bound sv X Y h

theorem thin_sum_sq_le {C : Matrix I J ℝ} {S : Type*} [Fintype S] [DecidableEq S]
      (v : ThinSVD C D) (u : ThinSVD C S) : (∑ i, v.σ i)^2 ≤ (∑ i, u.σ i)^2 := by
    obtain ⟨h, hx, hy⟩ := optimal_factors u (1 : Matrix S S ℝ) (by simp)
    have hb := svd_energy_bound v _ _ h
    rwa [hx, hy, ← sq] at hb

/-- The sum of the singular values is intrinsic. Zero modes do not change it. -/
theorem thin_sum_unique {E : Type*} [Fintype E] [DecidableEq E] {C : Matrix I J ℝ}
    (sv : ThinSVD C D) (w : ThinSVD C E) :
    (∑ d, sv.σ d) = ∑ e, w.σ e := by
  have hv := Finset.sum_nonneg (s := univ) (fun i _ => sv.nonnegative i)
  have hw := Finset.sum_nonneg (s := univ) (fun i _ => w.nonnegative i)
  exact (sq_eq_sq₀ hv hw).mp (le_antisymm (thin_sum_sq_le sv w) (thin_sum_sq_le w sv))

/-- The column projector factors through the original matrix. -/
theorem range_projector [DecidableEq J] (B : Matrix K J ℝ) :
    ∃ G : Matrix K K ℝ, G * G = G ∧ Gᵀ = G ∧ G * B = B ∧
      ∃ N : Matrix J K ℝ, G = B * N := by
  obtain ⟨s, w, hp⟩ := thin_exists B
  let M := diagonal (fun d => (w.σ d)⁻¹)
  have hi : diagonal w.σ * M = 1 := by
    unfold M
    rw [diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hp _).ne']
  refine ⟨w.U * w.Uᵀ, ?_, ?_, ?_, w.V * M * w.Uᵀ, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc w.U w.Uᵀ, w.orthU, Matrix.mul_one]
  · rw [transpose_mul, transpose_transpose]
  · apply Eq.trans _ w.factor.symm
    rw [congrArg (fun Z => w.U * w.Uᵀ * Z) w.factor, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc w.U w.Uᵀ, w.orthU, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, congrArg (fun Z => Z * w.V) w.factor,
      Matrix.mul_assoc _ w.Vᵀ, w.orthV, Matrix.mul_one, Matrix.mul_assoc w.U _ M, hi,
      Matrix.mul_one]

/-- A right inverse produces an orthonormal basis of the row space. -/
theorem row_polar [DecidableEq K] (Y : Matrix D K ℝ) (X : Matrix K D ℝ)
    (hyx : Y * X = 1) :
    ∃ R : Matrix K D ℝ, Rᵀ * R = 1 ∧ R * Rᵀ * (1 - X * Y) = 0 := by
  obtain ⟨s, w, hp⟩ := thin_exists Y
  let M := diagonal (fun d => (w.σ d)⁻¹)
  have hi : M * diagonal w.σ = 1 := by
    unfold M
    rw [diagonal_mul_diagonal]
    simp [inv_mul_cancel₀ (hp _).ne']
  have hu : w.U * w.Uᵀ = 1 := by
    have hc : w.U * w.Uᵀ * Y = Y := by
      apply Eq.trans _ w.factor.symm
      rw [congrArg (fun Z => w.U * w.Uᵀ * Z) w.factor, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc w.U w.Uᵀ, w.orthU, Matrix.mul_one]
    have h := congrArg (fun Z => Z * X) hc
    simpa only [Matrix.mul_assoc, hyx, Matrix.mul_one] using h
  let R := w.V * w.Uᵀ
  have ht : Rᵀ = w.U * M * w.Uᵀ * Y := by
    rw [congrArg (fun Z => w.U * M * w.Uᵀ * Z) w.factor, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ w.Uᵀ, w.orthU, Matrix.mul_one,
      Matrix.mul_assoc w.U M, hi, Matrix.mul_one]
    simp only [R, transpose_mul, transpose_transpose]
  refine ⟨R, ?_, ?_⟩
  · unfold R
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc w.U,
      w.orthV, Matrix.mul_one, hu]
  · have hz : Y * (1 - X * Y) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hyx, Matrix.one_mul, sub_self]
    rw [ht, Matrix.mul_assoc R, Matrix.mul_assoc (w.U * M * w.Uᵀ), hz, Matrix.mul_zero,
      Matrix.mul_zero]

/-- Split the transformed product into its singular block and an unused residual. -/
theorem singular_split (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) D) (hp : ∀ d, 0 < sv.σ d) :
    ∃ (X : Matrix K D ℝ) (Y : Matrix D K ℝ), Y * X = 1 ∧
      A * X = sv.U * roots sv.σ ∧ Y * B = roots sv.σ * sv.Vᵀ := by
  let M := diagonal fun i => (Real.sqrt (sv.σ i))⁻¹
  have hi : roots sv.σ * M = 1 := by
    unfold roots M
    rw [diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp _)).ne']
  have ih := Matrix.mul_eq_one_comm.mp hi
  have hf : A * B = sv.U * (roots sv.σ * roots sv.σ) * sv.Vᵀ := by
    rw [roots_sq _ sv.nonnegative]
    exact sv.factor
  let X := B * sv.V * M
  let Y := M * sv.Uᵀ * A
  have hx : A * X = sv.U * roots sv.σ := by
    unfold X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, congrArg (fun Z => Z * sv.V) hf,
      Matrix.mul_assoc _ sv.Vᵀ, sv.orthV, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.mul_assoc _ (roots sv.σ), hi, Matrix.mul_one]
  refine ⟨X, Y, ?_, hx, ?_⟩
  · unfold Y
    rw [Matrix.mul_assoc, hx, ← Matrix.mul_assoc, Matrix.mul_assoc M,
      sv.orthU, Matrix.mul_one, ih]
  · unfold Y
    rw [Matrix.mul_assoc, congrArg (fun Z => M * sv.Uᵀ * Z) hf,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc M,
      sv.orthU, Matrix.mul_one, ← Matrix.mul_assoc M, ih, Matrix.one_mul]

variable [DecidableEq K]

omit [DecidableEq K] in
/-- Scale two orthogonal complementary projectors in opposite directions. -/
theorem paired_scaling (H G : Matrix K K ℝ) (hh : H * H = H) (hg : G * G = G)
    (h1 : H * G = 0) (h2 : G * H = 0) {t : ℝ} (ht : t ≠ 0) :
    (t • H + t⁻¹ • G) * (t⁻¹ • H + t • G) = H + G := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hh, hg, h1, h2, smul_zero, add_zero, zero_add, smul_smul, mul_inv_cancel₀ ht,
    inv_mul_cancel₀ ht, one_smul]

/-- A path of invertible inner transforms whose *factors* have affine limits.
No rank restriction or Gram inverse at the singular endpoint is needed.
The direction associated with the residual of B expands in T and contracts in S. -/
theorem singular_path [DecidableEq J] (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) D) (hp : ∀ d, 0 < sv.σ d) :
    ∃ (R : Matrix K D ℝ) (E : Matrix I K ℝ) (F : Matrix K J ℝ),
      Rᵀ * R = 1 ∧ ∀ t : ℝ, t ≠ 0 → ∃ T S : Matrix K K ℝ, T * S = 1 ∧
        A * T = sv.U * (roots sv.σ * Rᵀ) + t • E ∧
        S * B = (sv.V * (roots sv.σ * Rᵀ))ᵀ + t • F := by
  obtain ⟨X, Y, hyx, hx, hy⟩ := singular_split A B sv hp
  obtain ⟨R, hr, hrp⟩ := row_polar Y X hyx
  let P := 1 - X * Y
  let F := P * B
  have hf : A * F = 0 := by
    unfold F P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc X,
      ← Matrix.mul_assoc A X, hx, hy, ← Matrix.mul_assoc, Matrix.mul_assoc sv.U,
      roots_sq _ sv.nonnegative]
    exact sub_eq_zero.mpr sv.factor
  obtain ⟨G, hg, hgt, hgf, N, hn⟩ := range_projector F
  have hag : A * G = 0 := by rw [hn, ← Matrix.mul_assoc, hf, Matrix.zero_mul]
  have hrf : R * Rᵀ * F = 0 := by
    unfold F P
    rw [← Matrix.mul_assoc, hrp, Matrix.zero_mul]
  have hrg : Rᵀ * G = 0 := by
    have hz : R * Rᵀ * G = 0 := by rw [hn, ← Matrix.mul_assoc, hrf, Matrix.zero_mul]
    have h := congrArg (fun Z => Rᵀ * Z) hz
    simpa only [← Matrix.mul_assoc, hr, Matrix.one_mul, Matrix.mul_zero] using h
  have hgr : G * R = 0 := by
    simpa only [transpose_mul, transpose_transpose, hgt, transpose_zero] using
      congrArg Matrix.transpose hrg
  let H := 1 - R * Rᵀ - G
  have hhr : H * R = 0 := by
    unfold H
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      hr, Matrix.mul_one, hgr, sub_self, sub_zero]
  have hrh : Rᵀ * H = 0 := by
    unfold H
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hr, Matrix.one_mul, hrg, sub_self, sub_zero]
  have hhg : H * G = 0 := by
    unfold H
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      hrg, Matrix.mul_zero, hg, sub_zero, sub_self]
  have hgh : G * H = 0 := by
    unfold H
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hgr, Matrix.zero_mul, hg, sub_zero, sub_self]
  have hhh : H * H = H := by
    change H * (1 - R * Rᵀ - G) = H
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hhr, Matrix.zero_mul, hhg, sub_zero, sub_zero]
  have hhf : H * F = 0 := by
    unfold H
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hrf, hgf, sub_zero, sub_self]
  refine ⟨R, A * H, F, hr, fun t ht => ?_⟩
  let Q := t • H + t⁻¹ • G
  let Z := t⁻¹ • H + t • G
  have hq : Q * Z = 1 - R * Rᵀ :=
    (paired_scaling H G hhh hg hhg hgh ht).trans (sub_add_cancel _ _)
  have hqr : Q * R = 0 := by
    simp only [Q, Matrix.add_mul, Matrix.smul_mul, hhr, hgr, smul_zero, add_zero]
  have hrz : Rᵀ * Z = 0 := by
    simp only [Z, Matrix.mul_add, Matrix.mul_smul, hrh, hrg, smul_zero, add_zero]
  refine ⟨X * Rᵀ + Q, R * Y + Z * P, ?_, ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_assoc _ R Y, Matrix.mul_assoc X Rᵀ R, hr, Matrix.mul_one,
      ← Matrix.mul_assoc _ Z P, Matrix.mul_assoc X Rᵀ Z, hrz, Matrix.mul_zero, Matrix.zero_mul,
      ← Matrix.mul_assoc Q R, hqr, Matrix.zero_mul, ← Matrix.mul_assoc Q Z, hq,
      Matrix.sub_mul, Matrix.one_mul, hrp, sub_zero, add_zero, zero_add]
    exact add_sub_cancel _ _
  · simp only [Q, Matrix.mul_add, Matrix.mul_smul, hag, smul_zero, add_zero,
      ← Matrix.mul_assoc A X, hx, Matrix.mul_assoc sv.U]
  · rw [Matrix.add_mul, Matrix.mul_assoc, hy, Matrix.mul_assoc Z P]
    change _ + Z * F = _
    simp only [Z, Matrix.add_mul, Matrix.smul_mul, hhf, hgf, smul_zero, zero_add,
      transpose_mul, transpose_transpose, roots, diagonal_transpose, Matrix.mul_assoc]

/-- A bound along every positive parameter value persists at the endpoint. -/
theorem endpoint_bound {f : ℝ → ℝ} {v : ℝ} (hc : Continuous f)
    (h : ∀ t : ℝ, t ≠ 0 → v ≤ f t) : v ≤ f 0 := by
  apply ge_of_tendsto ((hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  exact Filter.mem_of_superset self_mem_nhdsWithin fun t ht =>
    h t (ne_of_gt (show 0 < t from ht))

omit [DecidableEq K] in
theorem energy_continuous {α : Type*} [TopologicalSpace α] {X : α → Matrix I K ℝ}
    (h : Continuous X) : Continuous (fun t => energy (X t)) :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (h.matrix_elem i j).pow 2

omit [DecidableEq K] in
theorem ranges_continuous [Nonempty K] {α : Type*} [TopologicalSpace α]
    {X : α → Matrix I K ℝ} (h : Continuous X) : Continuous (fun t => ranges (X t)) :=
  continuous_finset_sum _ fun i _ => Continuous.finset_sup'_apply
    (f := fun k t => X t i k ^ 2) univ_nonempty fun k _ => (h.matrix_elem i k).pow 2

/-- Lemma 5.1, equation (15), including all singular cases. The infimum is
taken over pairs of mutually inverse real matrices, encoded by one product. -/
theorem balance_infimum [DecidableEq J] (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) D) :
    IsGLB {v | ∃ T S : Matrix K K ℝ, T * S = 1 ∧ v = energy (A * T) * energy (S * B)}
      ((∑ i, sv.σ i) ^ 2) := by
  constructor
  · rintro _ ⟨T, S, hs, rfl⟩
    apply svd_energy_bound sv
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T S, hs, Matrix.one_mul]
  · intro v hv
    obtain ⟨s, w, hp⟩ := thin_exists (A * B)
    rw [thin_sum_unique sv w]
    obtain ⟨R, E, F, hr, h⟩ := singular_path A B w hp
    obtain ⟨_, he, hf⟩ := optimal_factors w Rᵀ (by rwa [transpose_transpose])
    let X := w.U * (roots w.σ * Rᵀ)
    let Y := (w.V * (roots w.σ * Rᵀ))ᵀ
    have hc : Continuous (fun t : ℝ => energy (X + t • E) * energy (Y + t • F)) :=
      (energy_continuous (continuous_const.add (continuous_id'.smul continuous_const))).mul
        (energy_continuous (continuous_const.add (continuous_id'.smul continuous_const)))
    have hl := endpoint_bound (v := v) hc (by
      intro t ht
      obtain ⟨T, S, hs, hT, hS⟩ := h t ht
      exact hv ⟨T, S, hs, by rw [hT, hS]⟩)
    simpa only [X, Y, zero_smul, add_zero, he, hf, sq] using hl

omit [Fintype D] in
/-- An orthogonal change of coordinates sends any column isometry to
distinct coordinate vectors. The embedding need not use the first indices. -/
theorem align_columns [DecidableEq I] (U : Matrix I D ℝ) (hu : Uᵀ * U = 1) :
    ∃ (L : Matrix I I ℝ) (e : D ↪ I), Lᵀ * L = 1 ∧
      ∀ i d, (L * U) i d = if e d = i then 1 else 0 := by
  classical
  let v : D → EuclideanSpace ℝ I := fun d => (WithLp.equiv 2 (I → ℝ)).symm (Uᵀ d)
  have hv : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
      Matrix.one_apply, eq_comm] using congrArg (fun M : Matrix D D ℝ => M j i) hu
  have hi := hv.linearIndependent.injective
  obtain ⟨u, b, hsub, hb⟩ :=
    ((orthonormal_subtype_range hi).mpr hv).exists_orthonormalBasis_extension
  let e : u ≃ I := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b.toBasis).symm.trans finrank_euclideanSpace)
  let B := b.reindex e
  let f : D ↪ I := ⟨fun d => e ⟨v d, hsub ⟨d, rfl⟩⟩,
    fun i j h => hi (congrArg Subtype.val (e.injective h))⟩
  have he (d : D) : B (f d) = v d := by
    simp [B, f, OrthonormalBasis.reindex_apply, hb]
  let L : Matrix I I ℝ := Matrix.of fun i j => B i j
  have hl : L * Lᵀ = 1 := by
    ext i j
    simpa [L, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
      Matrix.one_apply, eq_comm] using orthonormal_iff_ite.mp B.orthonormal j i
  refine ⟨L, f, Matrix.mul_eq_one_comm.mp hl, fun i d => ?_⟩
  have hd := orthonormal_iff_ite.mp B.orthonormal (f d) i
  rw [he] at hd
  simpa [L, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply] using hd

/-- Both outer alignments in Theorem 6.1 can be constructed. -/
theorem padding_exists [DecidableEq I] (U : Matrix I D ℝ) (hu : Uᵀ * U = 1) :
    ∃ L : Matrix I I ℝ, Lᵀ * L = 1 ∧ Padding (L * U) := by
  obtain ⟨L, e, hl, he⟩ := align_columns U hu
  refine ⟨L, hl, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hl, Matrix.one_mul, hu]
  · intro i
    by_cases h : ∃ d, e d = i
    · obtain ⟨d, rfl⟩ := h
      exact Or.inr ⟨d, fun j => by simp only [he, e.injective.eq_iff]⟩
    · exact Or.inl fun d => by rw [he, if_neg (fun hd => h ⟨d, hd⟩)]

omit [Fintype D] in
/-- Rotate R so that its transpose selects complete rows of H. -/
theorem select_spread (R : Matrix K D ℝ) (hr : Rᵀ * R = 1)
    (H : Matrix K K ℝ) (hh : H * Hᵀ = 1) {f : ℝ} (hm : ∀ i j, H i j ^ 2 ≤ f) :
    ∃ W : Matrix K K ℝ, W * Wᵀ = 1 ∧ ∀ d k, (Rᵀ * W) d k ^ 2 ≤ f := by
  obtain ⟨L, e, hl, he⟩ := align_columns R hr
  refine ⟨Lᵀ * H, ?_, fun d k => ?_⟩
  · rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Lᵀ,
      hh, Matrix.mul_one, hl]
  · rw [← Matrix.mul_assoc, ← transpose_mul]
    simpa only [Matrix.mul_apply, transpose_apply, he, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, mem_univ, if_true] using
      (show (∑ j, (if e d = j then (1 : ℝ) else 0) * H j k) ^ 2 ≤ f by
        simpa using hm (e d) k)

variable [Nonempty K]

omit [DecidableEq K] in
/-- The sum for w = 1 gives the complete error, w = 0 gives its leading term. -/
def weighted_cost (X : Matrix I K ℝ) (Y : Matrix K J ℝ) (a b w : ℝ) :=
  leading X Y a b + w * bilinear X Y a b

omit [DecidableEq K] in
theorem cost_continuous {α : Type*} [TopologicalSpace α] {X : α → Matrix I K ℝ}
    {Y : α → Matrix K J ℝ} (hx : Continuous X) (hy : Continuous Y) (a b w : ℝ) :
    Continuous (fun t => weighted_cost (X t) (Y t) a b w) := by
  have hr := ranges_continuous hy.matrix_transpose
  have hs := ranges_continuous hx
  exact (((continuous_const.mul (energy_continuous hy)).mul hs).add
    ((continuous_const.mul (energy_continuous hx)).mul hr)).add
      (continuous_const.mul ((continuous_const.mul hs).mul hr))

variable [DecidableEq I] [DecidableEq J]

/-- Feasible costs over orthogonal outer and invertible inner changes of basis. -/
def gauge_costs (A : Matrix I K ℝ) (B : Matrix K J ℝ) (a b w : ℝ) : Set ℝ :=
  {v | ∃ (L : Matrix I I ℝ) (M : Matrix J J ℝ) (T S : Matrix K K ℝ),
    Lᵀ * L = 1 ∧ M * Mᵀ = 1 ∧ T * S = 1 ∧ v = weighted_cost (L * A * T) (S * B * M) a b w}

theorem weighted_floor (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) D) {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    ((a + b + w * a * b) / Fintype.card K * (∑ d, sv.σ d) ^ 2) ∈
      lowerBounds (gauge_costs A B a b w) := by
  rintro _ ⟨L, M, T, S, hl, hm, hts, rfl⟩
  have hg := gauge_energy_bound sv _ _ L M hl hm (gauge_product A B L T S M hl hts hm)
  obtain ⟨hx, hy⟩ := range_floor _ _ ha hb hg
  apply le_trans _ (add_le_add hx (mul_le_mul_of_nonneg_left hy hw))
  exact le_of_eq (by ring)

/-- Theorem 6.1 and Remark 6.2. This inequality holds for every lower
bound, in particular the greatest lower bound. The orthogonal maps and
all invertible approximants are constructed in the proof. -/
theorem spread_upper (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) D) (hp : ∀ d, 0 < sv.σ d)
    (H : Matrix K K ℝ) (hh : H * Hᵀ = 1) {f : ℝ} (hm : ∀ i j, H i j ^ 2 ≤ f)
    {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    {v : ℝ} (hv : v ∈ lowerBounds (gauge_costs A B a b w)) :
    v ≤ f * (a + b) * (∑ d, sv.σ d) ^ 2 +
      w * (Fintype.card K * f ^ 2 * a * b * (∑ d, sv.σ d) ^ 2) := by
  obtain ⟨L, hl, hlu⟩ := padding_exists sv.U sv.orthU
  obtain ⟨M, hM, hmv⟩ := padding_exists sv.V sv.orthV
  obtain ⟨R, E, F, hr, hpath⟩ := singular_path A B sv hp
  obtain ⟨W, hw1, hwm⟩ := select_spread R hr H hh hm
  let X := sv.U * (roots sv.σ * Rᵀ)
  let Y := (sv.V * (roots sv.σ * Rᵀ))ᵀ
  let x := fun t : ℝ => L * (X + t • E) * W
  let y := fun t : ℝ => Wᵀ * (Y + t • F) * Mᵀ
  have hx : Continuous x := (continuous_const.matrix_mul
    (continuous_const.add (continuous_id'.smul continuous_const))).matrix_mul continuous_const
  have hy : Continuous y := (continuous_const.matrix_mul
    (continuous_const.add (continuous_id'.smul continuous_const))).matrix_mul continuous_const
  have hv0 := endpoint_bound (v := v) (cost_continuous hx hy a b w) (by
    intro t ht
    obtain ⟨T, S, hts, ht, hs⟩ := hpath t ht
    refine hv ⟨L, Mᵀ, T * W, Wᵀ * S, hl, by rwa [transpose_transpose], ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, hw1, Matrix.one_mul, hts]
    · rw [Matrix.mul_assoc L A, ← Matrix.mul_assoc A, ht, Matrix.mul_assoc Wᵀ S, hs]
      simp only [x, y, X, Y, Matrix.mul_assoc])
  let Z := roots sv.σ * (Rᵀ * W)
  have hzz : Rᵀ * W * (Rᵀ * W)ᵀ = 1 := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Rᵀ,
      hw1, Matrix.mul_one, hr]
  have he : energy Z = ∑ d, sv.σ d := by
    rw [energy_trace, roots_gram _ sv.nonnegative _ hzz, trace_diagonal]
  have hfl := spread_roots _ sv.nonnegative _ hzz hwm
  have h1 : x 0 = (L * sv.U) * Z := by
    simp only [x, X, Z, zero_smul, add_zero, Matrix.mul_assoc]
  have h2 : y 0 = ((M * sv.V) * Z)ᵀ := by
    simp only [y, Y, Z, zero_smul, add_zero, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [h1, h2] at hv0
  have h := flat_bounds ((L * sv.U) * Z) ((M * sv.V) * Z)ᵀ ha hb
    (pad_flat hlu Z hfl) (by rw [transpose_transpose]; exact pad_flat hmv Z hfl)
  rw [energy_transpose, isometry_energy _ hlu.orth, isometry_energy _ hmv.orth, he, ← sq] at h
  exact hv0.trans (add_le_add h.1 (mul_le_mul_of_nonneg_left h.2 hw))

/-- The exact full-gauge infimum at Hadamard dimensions. This includes
singular products and all nonnegative weights on the bilinear term. -/
theorem hadamard_glb (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) D) (H : Matrix K K ℝ) (hh : H * Hᵀ = 1)
    (hm : ∀ i j, H i j ^ 2 = 1 / (Fintype.card K : ℝ))
    {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    IsGLB (gauge_costs A B a b w)
      ((a + b + w * a * b) / Fintype.card K * (∑ d, sv.σ d) ^ 2) := by
  refine ⟨weighted_floor A B sv ha hb hw, ?_⟩
  intro v hv
  obtain ⟨s, u, hp⟩ := thin_exists (A * B)
  rw [thin_sum_unique sv u]
  apply (spread_upper A B u hp H hh (fun i j => (hm i j).le) ha hb hw hv).trans
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  exact le_of_eq (by field_simp; ring)

section DCT

open Real

/-- The cosine sampled at half-integer positions, before row normalization. -/
def cosine_mode (n k j : ℕ) : ℝ := cos ((k * π / n) * (j + 1 / 2 : ℝ))

/-- Cancellation of all nonconstant modes needed for the DCT-II Gram matrix. -/
theorem cosine_cancel {n k : ℕ} (hk : 0 < k) (hn : k < 2 * n) :
    (∑ j : Fin n, cosine_mode n k j) = 0 := by
  let θ := k * π / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkn : (k : ℝ) < 2 * n := by exact_mod_cast hn
  have ht : 0 < θ / 2 := by unfold θ; positivity
  have hlt : θ / 2 < π := by
    unfold θ
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hn']
    linarith only [mul_lt_mul_of_pos_right hkn pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi ht hlt
  have htwo : 0 < 2 * sin (θ / 2) := by positivity
  apply mul_left_cancel₀ htwo.ne'
  rw [mul_zero, Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  let g := fun j : ℕ => sin (θ * j)
  have hstep (j : ℕ) : 2 * sin (θ / 2) * cosine_mode n k j = g (j + 1) - g j := by
    change 2 * sin (θ / 2) * cos (θ * (j + 1 / 2 : ℝ)) =
      sin (θ * ((j + 1 : ℕ) : ℝ)) - sin (θ * j)
    rw [sin_sub_sin, Nat.cast_add, Nat.cast_one]
    ring_nf
  simp only [hstep, Finset.sum_range_sub]
  simp [g, θ, div_mul_cancel₀ _ hn'.ne', sin_nat_mul_pi]

theorem cosine_dot {n p q : ℕ} (hq : q ≤ p) :
    2 * (∑ j : Fin n, cosine_mode n p j * cosine_mode n q j) =
      (∑ j : Fin n, cosine_mode n (p + q) j) + ∑ j : Fin n, cosine_mode n (p - q) j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cosine_mode
  rw [cos_add_cos, Nat.cast_add, Nat.cast_sub hq]
  ring_nf

def cosine_scale (n p : ℕ) : ℝ := √((if p = 0 then 1 else 2 : ℝ) / n)

/-- A normalized DCT-II in arbitrary positive dimension. -/
def dct (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p j => cosine_scale n p * cosine_mode n p j

theorem dct_orth (n : ℕ) : dct n * (dct n)ᵀ = 1 := by
  have hzero : (∑ j : Fin n, cosine_mode n 0 j) = (n : ℝ) := by simp [cosine_mode]
  have aux (p q : Fin n) (h : q.val ≤ p.val) :
      (dct n * (dct n)ᵀ) p q = if p = q then 1 else 0 := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt p.isLt
    have hf : (dct n * (dct n)ᵀ) p q =
        cosine_scale n p * cosine_scale n q *
          (∑ j : Fin n, cosine_mode n p j * cosine_mode n q j) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dct, of_apply, transpose_apply]
      ring
    rw [hf]
    have hdot := cosine_dot (n := n) h
    by_cases he : p = q
    · subst q
      rw [if_pos rfl, ← sq, cosine_scale, Real.sq_sqrt (by split <;> positivity)]
      rw [Nat.sub_self, hzero] at hdot
      by_cases hz : p.val = 0
      · rw [hz, zero_add, hzero] at hdot
        rw [if_pos hz, hz]
        field_simp
        linarith
      · rw [cosine_cancel (by omega) (by omega)] at hdot
        rw [if_neg hz]
        field_simp
        linarith
    · have hne : p.val ≠ q.val := fun h' => he (Fin.ext h')
      rw [cosine_cancel (k := p.val + q.val) (by omega) (by omega),
        cosine_cancel (k := p.val - q.val) (by omega) (by omega)] at hdot
      rw [if_neg he, show (∑ j : Fin n, cosine_mode n p j * cosine_mode n q j) = 0 by
        linarith, mul_zero]
  ext p q
  rw [Matrix.one_apply]
  rcases le_total q.val p.val with h|h
  · exact aux p q h
  · simpa only [Matrix.mul_apply, transpose_apply, mul_comm, eq_comm] using aux q p h

theorem dct_peak (n : ℕ) (p j : Fin n) : dct n p j ^ 2 ≤ 2 / (n : ℝ) := by
  have hs : 0 ≤ ((if p.val = 0 then 1 else 2 : ℝ) / n) := by split <;> positivity
  simp only [dct, of_apply, mul_pow, cosine_scale, Real.sq_sqrt hs]
  unfold cosine_mode
  apply le_trans (mul_le_mul_of_nonneg_left (cos_sq_le_one _) hs)
  rw [mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split <;> norm_num

/-- The factor two in Theorem 6.1, without a dimension constraint. -/
theorem dct_upper (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (sv : ThinSVD (A * B) D) {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    {v : ℝ} (hv : v ∈ lowerBounds (gauge_costs A B a b w)) :
    v ≤ (2 * (a + b) + 4 * w * a * b) / Fintype.card K * (∑ d, sv.σ d) ^ 2 := by
  let e := Fintype.equivFin K
  let H := (dct (Fintype.card K)).submatrix e e
  have hh : H * Hᵀ = 1 := by
    unfold H
    rw [transpose_submatrix, submatrix_mul_equiv, dct_orth, submatrix_one_equiv]
  obtain ⟨s, u, hp⟩ := thin_exists (A * B)
  rw [thin_sum_unique sv u]
  apply (spread_upper A B u hp H hh (fun i j => dct_peak _ (e i) (e j)) ha hb hw hv).trans
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  exact le_of_eq (by field_simp; ring)

end DCT
end Spectral
variable {I J K D : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

section Gram
variable [DecidableEq K]

/-- Proportional latent Gram matrices are a sufficient optimality certificate. -/
theorem equal_gram_optimal (X : Matrix I K ℝ) (Y : Matrix K J ℝ)
    {c : ℝ} (hc : 0 < c) (h : Xᵀ * X = c • (Y * Yᵀ))
    (R W : Matrix K K ℝ) (hr : R * W = 1) :
    energy X * energy Y ≤ energy (X * R) * energy (W * Y) := by
  have he : energy X = c * energy Y := by
    rw [energy_trace', h, trace_smul, smul_eq_mul, ← energy_trace]
  have hf : energy (W * Xᵀ) = c * energy (W * Y) := by
    rw [energy_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc W Xᵀ, h, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      energy_trace (W * Y), transpose_mul]
    simp only [Matrix.mul_assoc]
  have hz := trace_sq_le_energy (X * R) (W * Xᵀ)
  rw [← Matrix.mul_assoc, Matrix.mul_assoc X R, hr, Matrix.mul_one, ← energy_trace, hf] at hz
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc, mul_comm c, mul_assoc (energy X), he, ← sq]
  rw [he, mul_left_comm] at hz
  exact hz

/-- Real PSD square roots used in (16) and (19). -/
theorem real_gram_root {P : Matrix K K ℝ} (hp : P.PosSemidef) :
    hp.sqrtᵀ = hp.sqrt ∧ hp.sqrt * hp.sqrt = P :=
  ⟨by simpa only [conjTranspose_eq_transpose_of_trivial] using hp.posSemidef_sqrt.1.eq,
    hp.sqrt_mul_self⟩

/-- The matrices in (16). H is the positive Gram root, N its inverse,
and Z the positive square root of the whitened Gram product. -/
def GramFormula (P Q T : Matrix K K ℝ) (β : ℝ) : Prop :=
  ∃ H N Z : Matrix K K ℝ, H.PosSemidef ∧ Z.PosSemidef ∧
    H * H = P ∧ H * N = 1 ∧ Z * Z = H * Q * H ∧ T * Tᵀ = β • (N * Z * N)

/-- Construct the gauge (19) from positive Gram data. -/
theorem gram_formula_exists {P Q : Matrix K K ℝ} (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ T S : Matrix K K ℝ, T * S = 1 ∧ GramFormula P Q T 1 := by
  let H := hp.posSemidef.sqrt
  obtain ⟨ht, hh⟩ := real_gram_root hp.posSemidef
  have hu : IsUnit H := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ (0 : ℕ)), pow_two, hh]
    exact hp.isUnit
  obtain ⟨N, hn⟩ : ∃ N : Matrix K K ℝ, H * N = 1 :=
    ⟨H⁻¹, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)⟩
  have hnt : Nᵀ = N := by
    have nh := Matrix.mul_eq_one_comm.mp hn
    have hnh : Nᵀ * H = 1 := by
      simpa only [transpose_mul, H, ht, transpose_one] using congrArg Matrix.transpose hn
    rw [← Matrix.mul_one Nᵀ, ← hn, ← Matrix.mul_assoc, hnh, Matrix.one_mul]
  have hq' : (H * Q * H).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, H, ht] using
      hq.posSemidef.conjTranspose_mul_mul_same H
  let Z := hq'.sqrt
  have hz : Z * Z = H * Q * H := hq'.sqrt_mul_self
  let D := hq'.posSemidef_sqrt.sqrt
  obtain ⟨hd, hdd⟩ := real_gram_root hq'.posSemidef_sqrt
  have huZ : IsUnit Z := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ (0 : ℕ)), pow_two, hz]
    exact (hu.mul hq.isUnit).mul hu
  have huD : IsUnit D := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ (0 : ℕ)), pow_two, hdd]
    exact huZ
  obtain ⟨E, he⟩ : ∃ E : Matrix K K ℝ, D * E = 1 :=
    ⟨D⁻¹, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huD)⟩
  refine ⟨N * D, E * H, ?_, H, N, Z, hp.posSemidef.posSemidef_sqrt,
    hq'.posSemidef_sqrt, hh, hn, hz, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc N, he, Matrix.mul_one, Matrix.mul_eq_one_comm.mp hn]
  · rw [one_smul, transpose_mul, hnt, hd, ← Matrix.mul_assoc, Matrix.mul_assoc N, hdd]

/-- Formula (16) implies the scaled Gram equality, without a commutativity hypothesis. -/
theorem gram_formula_balance {P Q T S : Matrix K K ℝ} {β : ℝ}
    (hg : GramFormula P Q T β) (ht : T * S = 1) :
    Tᵀ * P * T = β ^ 2 • (S * Q * Sᵀ) := by
  obtain ⟨H, N, Z, _, _, hh, hn, hz, hf⟩ := hg
  have nh := Matrix.mul_eq_one_comm.mp hn
  have he : T * Tᵀ * P * (T * Tᵀ) = β ^ 2 • Q := by
    rw [hf, ← hh, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    congr 1
    rw [← Matrix.mul_assoc _ H, Matrix.mul_assoc _ N H, nh, Matrix.mul_one,
      Matrix.mul_assoc _ H _, ← Matrix.mul_assoc H, ← Matrix.mul_assoc H N, hn,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc N Z Z, hz,
      ← Matrix.mul_assoc N (H * Q), ← Matrix.mul_assoc N H, nh, Matrix.one_mul, Matrix.mul_assoc, hn, Matrix.mul_one]
  have hs := Matrix.mul_eq_one_comm.mp ht
  have hs' : Tᵀ * Sᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hs
  have hw := congrArg (fun M => S * M * Sᵀ) he
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hs, Matrix.one_mul] at hw
  rw [Matrix.mul_assoc _ Tᵀ, hs', Matrix.mul_one] at hw
  exact hw

/-- The trace objective written in terms of the two Gram matrices. -/
def gram_cost (P Q T S : Matrix K K ℝ) : ℝ := trace (Tᵀ * P * T) * trace (S * Q * Sᵀ)

omit [DecidableEq K] in
theorem gram_energy (A : Matrix I K ℝ) (B : Matrix K J ℝ) (T S : Matrix K K ℝ) :
    gram_cost (Aᵀ * A) (B * Bᵀ) T S = energy (A * T) * energy (S * B) := by
  simp only [gram_cost, energy_trace' (A * T), energy_trace (S * B), transpose_mul, Matrix.mul_assoc]

/-- Any gauge satisfying (16) is globally minimizing. -/
theorem gram_formula_min {P Q T S : Matrix K K ℝ} {β : ℝ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hb : 0 < β)
    (hg : GramFormula P Q T β) (ht : T * S = 1) (R W : Matrix K K ℝ) (hr : R * W = 1) :
    gram_cost P Q T S ≤ gram_cost P Q R W := by
  have h := gram_formula_balance hg ht
  have hx := real_gram_root hp
  have hy := real_gram_root hq
  have he : (hp.sqrt * T)ᵀ * (hp.sqrt * T) = β ^ 2 • (S * hq.sqrt * (S * hq.sqrt)ᵀ) := by
    rw [transpose_mul, transpose_mul, hx.1, hy.1, ← Matrix.mul_assoc, Matrix.mul_assoc Tᵀ,
      hx.2, ← Matrix.mul_assoc (S * hq.sqrt), Matrix.mul_assoc S, hy.2, h]
  have hrw : S * R * (W * T) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc S R, hr, Matrix.mul_one, Matrix.mul_eq_one_comm.mp ht]
  have hm := equal_gram_optimal _ _ (sq_pos_of_pos hb) he _ _ hrw
  rw [Matrix.mul_assoc hp.sqrt, ← Matrix.mul_assoc T S, ht, Matrix.one_mul,
    ← Matrix.mul_assoc (W * T), Matrix.mul_assoc W T, ht, Matrix.mul_one, ← gram_energy,
    ← gram_energy, hx.1, hy.1, hx.2, hy.2] at hm
  exact hm

/-- Positive shifts make both Gram matrices invertible. -/
theorem shifted_grams (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    {t : ℝ} (ht : 0 < t) :
    (Aᵀ * A + t • (1 : Matrix K K ℝ)).PosDef ∧
    (B * Bᵀ + t • (1 : Matrix K K ℝ)).PosDef := by
  have hi : (t • (1 : Matrix K K ℝ)).PosDef := by
    rw [← diagonal_one, ← diagonal_smul]
    exact Matrix.PosDef.diagonal fun _ => by simp [ht]
  constructor
  · apply Matrix.PosDef.posSemidef_add _ hi
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  · apply Matrix.PosDef.posSemidef_add _ hi
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B

theorem shifted_cost (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (T S : Matrix K K ℝ) (t : ℝ) :
    gram_cost (Aᵀ * A + t • (1 : Matrix K K ℝ)) (B * Bᵀ + t • (1 : Matrix K K ℝ)) T S =
      (energy (A * T) + t * energy T) * (energy (S * B) + t * energy S) := by
  simp only [gram_cost, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, trace_add, trace_smul, smul_eq_mul,
    energy_trace' (A * T), energy_trace (S * B), energy_trace' T, energy_trace S,
    transpose_mul, Matrix.mul_assoc]

/-- Equation (19) as a family of positive-parameter witnesses. -/
def Regularized (A : Matrix I K ℝ) (B : Matrix K J ℝ) (T S : ℝ → Matrix K K ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → T t * S t = 1 ∧
    GramFormula (Aᵀ * A + t • (1 : Matrix K K ℝ)) (B * Bᵀ + t • (1 : Matrix K K ℝ)) (T t) 1

theorem regularized_exists (A : Matrix I K ℝ) (B : Matrix K J ℝ) :
    ∃ T S, Regularized A B T S := by
  have h (t : ℝ) : ∃ T S : Matrix K K ℝ, 0 < t → T * S = 1 ∧
      GramFormula (Aᵀ * A + t • (1 : Matrix K K ℝ)) (B * Bᵀ + t • (1 : Matrix K K ℝ)) T 1 := by
    by_cases ht : 0 < t
    · obtain ⟨hp, hq⟩ := shifted_grams A B ht
      obtain ⟨T, S, h⟩ := gram_formula_exists hp hq
      exact ⟨T, S, fun _ => h⟩
    · exact ⟨1, 1, fun hh => (ht hh).elim⟩
  choose T S hh using h
  exact ⟨T, S, hh⟩

/-- Convergence for every choice of (19). Compare with one fixed gauge
near the unregularized infimum. This avoids a matrix-root continuity lemma. -/
theorem regularized_tendsto [DecidableEq D] [DecidableEq J]
    {A : Matrix I K ℝ} {B : Matrix K J ℝ} (sv : ThinSVD (A * B) D)
    {T S : ℝ → Matrix K K ℝ} (h : Regularized A B T S) :
    Tendsto (fun t => energy (A * T t) * energy (S t * B)) (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ d, sv.σ d) ^ 2)) := by
  have hglb := balance_infimum A B sv
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro z hz
    filter_upwards [hpos] with t ht
    exact hz.trans_le (hglb.1 ⟨T t, S t, (h t ht).1, rfl⟩)
  · intro z hz
    obtain ⟨_, ⟨R, W, hrw, rfl⟩, _, hz'⟩ := hglb.exists_between hz
    have hc : Continuous (fun t : ℝ =>
        (energy (A * R) + t * energy R) * (energy (W * B) + t * energy W)) :=
      (continuous_const.add (continuous_id'.mul continuous_const)).mul
        (continuous_const.add (continuous_id'.mul continuous_const))
    have hev := (hc.tendsto 0).eventually (gt_mem_nhds (b := z) (by simpa using hz'))
    filter_upwards [hpos, hev.filter_mono nhdsWithin_le_nhds] with t ht htz
    obtain ⟨hp, hq⟩ := shifted_grams A B ht
    have hmin := gram_formula_min hp.posSemidef hq.posSemidef one_pos
      (h t ht).2 (h t ht).1 R W hrw
    rw [shifted_cost, shifted_cost] at hmin
    have h1 := le_add_of_nonneg_right (a := energy (A * T t)) (mul_nonneg ht.le (energy_nonneg (T t)))
    have h2 := le_add_of_nonneg_right (a := energy (S t * B)) (mul_nonneg ht.le (energy_nonneg (S t)))
    exact ((mul_le_mul h1 h2 (energy_nonneg _) ((energy_nonneg _).trans h1)).trans hmin).trans_lt htz

/-- Multiplication on the right by an orthogonal matrix preserves energy. -/
theorem right_energy (X : Matrix I K ℝ) (W : Matrix K K ℝ) (hw : W * Wᵀ = 1) :
    energy (X * W) = energy X := by
  rw [energy_trace, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X W, hw,
    Matrix.mul_one, ← energy_trace]

/-- Theorem 6.3 for the precise regularization in (19) and every family
of rotations satisfying (20) with f = L/K. -/
theorem inner_asymptotic [DecidableEq D] [DecidableEq J] [Nonempty K]
    {A : Matrix I K ℝ} {B : Matrix K J ℝ} (sv : ThinSVD (A * B) D)
    {T S : ℝ → Matrix K K ℝ} (h : Regularized A B T S)
    (W : ℝ → Matrix K K ℝ) (hw : ∀ t, 0 < t → W t * (W t)ᵀ = 1)
    {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ t, 0 < t → ∀ i, peak ((A * T t * W t) i) ≤ f * ∑ k, (A * T t) i k ^ 2)
    (hy : ∀ t, 0 < t → ∀ j, peak (((W t)ᵀ * (S t * B))ᵀ j) ≤ f * ∑ k, (S t * B)ᵀ j k ^ 2) :
    ∃ rem : ℝ → ℝ, Tendsto rem (𝓝[>] 0) (𝓝 0) ∧ ∀ t, 0 < t →
      leading (A * T t * W t) ((W t)ᵀ * (S t * B)) a b ≤
        f * (a + b) * (∑ d, sv.σ d) ^ 2 + rem t := by
  let c := (∑ d, sv.σ d) ^ 2
  let g := fun t => energy (A * T t) * energy (S t * B)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 c) := regularized_tendsto sv h
  refine ⟨fun t => f * (a + b) * (g t - c), ?_, ?_⟩
  · simpa using (hg.sub (tendsto_const_nhds (x := c))).const_mul (f * (a + b))
  · intro t ht
    have h1 : ranges (A * T t * W t) ≤ f * energy (A * T t) := by
      unfold ranges energy
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hx t ht i
    have h2 : ranges ((W t)ᵀ * (S t * B))ᵀ ≤ f * energy (S t * B) := by
      rw [← energy_transpose (S t * B)]
      unfold ranges energy
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hy t ht j
    unfold leading
    have hwt : (W t)ᵀᵀ * (W t)ᵀ = 1 := by rw [transpose_transpose, hw t ht]
    rw [right_energy _ _ (hw t ht), isometry_energy _ hwt]
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha (energy_nonneg _)))
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg hb (energy_nonneg _))))
    exact le_of_eq (by unfold g c; ring)

end Gram

section Inner
variable [DecidableEq K] [Nonempty K] [Nonempty (I ⊕ J)]

/-- One deterministic sign vector controls the two factor families together. -/
theorem joint_rotation (X : Matrix I K ℝ) (Y : Matrix K J ℝ)
    (H : Matrix K K ℝ) (hh : H * Hᵀ = 1)
    (hm : ∀ i j, H i j ^ 2 = 1 / (Fintype.card K : ℝ)) :
    let τ := threshold (Fintype.card (I ⊕ J)) (Fintype.card K)
    ∃ W : Matrix K K ℝ, W * Wᵀ = 1 ∧
      (∀ i, peak ((X * W) i) ≤ τ ^ 2 * ∑ k, X i k ^ 2) ∧
      (∀ j, peak ((Wᵀ * Y)ᵀ j) ≤ τ ^ 2 * ∑ k, Yᵀ j k ^ 2) := by
  let τ := threshold (Fintype.card (I ⊕ J)) (Fintype.card K)
  let z := Sum.elim (fun i => X i) (fun j => Yᵀ j)
  obtain ⟨u, hu, hf⟩ := flatten H z hm
  let W := diagonal u * Hᵀ
  have hw : W * Wᵀ = 1 := by
    unfold W
    rw [transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (diagonal u), Matrix.mul_eq_one_comm.mp hh, Matrix.mul_one,
      diagonal_mul_diagonal]
    have hs : (fun i => u i * u i) = (fun _ => (1 : ℝ)) :=
      funext fun i => by rcases hu i with h|h <;> simp [h]
    rw [hs, diagonal_one]
  have h (p : I ⊕ J) (j : K) :
      (∑ i, z p i * W i j) ^ 2 ≤ τ ^ 2 * ∑ i, z p i ^ 2 := by
    have he : (∑ i, z p i * W i j) = ∑ i, H j i * z p i * u i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [W, diagonal_mul, transpose_apply]
      ring
    rw [he, ← sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (hf p j) 2)
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_comm]
  refine ⟨W, hw, fun i => Finset.sup'_le _ _ (fun j _ => ?_), fun j => ?_⟩
  · exact h (Sum.inl i) j
  · rw [transpose_mul, transpose_transpose]
    apply Finset.sup'_le
    exact fun k _ => h (Sum.inr j) k

/-- Deterministic part of (22) for arbitrary ranks at Hadamard dimensions.
The infimum can be taken before forming the product-error ratio, hence
a zero product also satisfies the statement. -/
theorem inner_log_upper [DecidableEq J] [DecidableEq D] (A : Matrix I K ℝ)
    (B : Matrix K J ℝ) (sv : ThinSVD (A * B) D)
    (H : Matrix K K ℝ) (hh : H * Hᵀ = 1)
    (hm : ∀ i j, H i j ^ 2 = 1 / (Fintype.card K : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {v : ℝ}
    (hv : ∀ T S : Matrix K K ℝ, T * S = 1 → v ≤ leading (A * T) (S * B) a b) :
    v ≤ threshold (Fintype.card (I ⊕ J)) (Fintype.card K) ^ 2 *
      (a + b) * (∑ d, sv.σ d) ^ 2 := by
  obtain ⟨T, S, hreg⟩ := regularized_exists A B
  have hc : ∀ t, ∃ W : Matrix K K ℝ, W * Wᵀ = 1 ∧
      (∀ i, peak ((A * T t * W) i) ≤
        threshold (Fintype.card (I ⊕ J)) (Fintype.card K) ^ 2 * ∑ k, (A * T t) i k ^ 2) ∧
      (∀ j, peak ((Wᵀ * (S t * B))ᵀ j) ≤
        threshold (Fintype.card (I ⊕ J)) (Fintype.card K) ^ 2 * ∑ k, (S t * B)ᵀ j k ^ 2) :=
    fun t => joint_rotation _ _ H hh hm
  choose W hw hx hy using hc
  obtain ⟨r, hr, hbnd⟩ := inner_asymptotic sv hreg W (fun t _ => hw t) ha hb
    (fun t _ => hx t) (fun t _ => hy t)
  let z := threshold (Fintype.card (I ⊕ J)) (Fintype.card K) ^ 2 * (a + b) * (∑ d, sv.σ d) ^ 2
  have hl : Tendsto (fun t => z + r t) (𝓝[>] 0) (𝓝 z) := by simpa using hr.const_add z
  apply ge_of_tendsto hl
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  apply le_trans _ (hbnd t ht)
  rw [Matrix.mul_assoc A, ← Matrix.mul_assoc (W t)ᵀ]
  apply hv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W t), hw, Matrix.one_mul, (hreg t ht).1]

end Inner

section Frame

/-- The coefficient bound with c = λ₀/√n. -/
def Kashin (F : Matrix I K ℝ) (c : ℝ) : Prop :=
  ∀ x : I → ℝ, ∃ a : K → ℝ, (∀ i, ∑ k, F i k * a k = x i) ∧
    (∀ k, |a k| ≤ c * Real.sqrt (∑ i, x i ^ 2))

/-- The support test suffices. Strict separation from the compact image
of the cube would give a linear functional violating the test. -/
theorem frame_duality (F : Matrix I K ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Kashin F c ↔ ∀ y : I → ℝ,
      Real.sqrt (∑ i, y i ^ 2) ≤ c * ∑ k, |(Fᵀ *ᵥ y) k| := by
  classical
  refine ⟨fun h => frame_necessity F hc h, ?_⟩
  intro h
  apply (frame_unit_equiv F hc).mpr
  intro x hx
  let U := Set.Icc (fun _ : K => -c) (fun _ => c)
  let V := F.mulVecLin '' U
  have hcv : Convex ℝ V := (convex_Icc _ _).linear_image F.mulVecLin
  have hcl : IsClosed V := (isCompact_Icc.image F.mulVecLin.continuous_of_finiteDimensional).isClosed
  suffices x ∈ V by
    obtain ⟨a, ha, rfl⟩ := this
    exact ⟨a, fun _ => rfl, fun k => abs_le.mpr ⟨ha.1 k, ha.2 k⟩⟩
  by_contra hn
  obtain ⟨l, u, hu, hux⟩ := geometric_hahn_banach_closed_point hcv hcl hn
  let y := fun i => l (Pi.single i 1)
  have hl (t : I → ℝ) : l t = y ⬝ᵥ t := by
    calc
      _ = l (∑ i, t i • (Pi.single i (1 : ℝ) : I → ℝ)) := by
        simp_rw [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, y, dotProduct, mul_comm]
  obtain ⟨a, ha, hs⟩ := (cube_support (Fᵀ *ᵥ y)).1
  have ha' : c • a ∈ U := by
    have hh (k : K) : |c * a k| ≤ c := by
      rw [abs_mul, abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left (ha k) hc).trans (mul_one c).le
    exact ⟨fun k => (abs_le.mp (hh k)).1, fun k => (abs_le.mp (hh k)).2⟩
  have ht := hu _ ⟨c • a, ha', rfl⟩
  have he : l (F.mulVecLin (c • a)) = c * ∑ k, |(Fᵀ *ᵥ y) k| := by
    rw [map_smul, map_smul, smul_eq_mul, hl, mulVecLin_apply, dotProduct_mulVec,
      ← mulVec_transpose, hs]
    rfl
  have hnorm : Real.sqrt (∑ i, x i ^ 2) ≤ 1 := by simpa using Real.sqrt_le_sqrt hx
  rw [he] at ht
  rw [hl] at hux
  apply (not_lt_of_ge _ hux)
  exact ((Real.sum_mul_le_sqrt_mul_sqrt univ y x).trans
    ((mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans
      ((mul_one _).le.trans ((h y).trans ht.le))))

variable [DecidableEq I]

theorem frame_isometry (F : Matrix I K ℝ) (hf : F * Fᵀ = 1) (y : I → ℝ) :
    (∑ k, (Fᵀ *ᵥ y) k ^ 2) = ∑ i, y i ^ 2 := by
  simp only [sq]
  change (Fᵀ *ᵥ y) ⬝ᵥ (Fᵀ *ᵥ y) = y ⬝ᵥ y
  rw [mulVec_transpose F y, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hf, one_mulVec]

/-- The individual ratios in (31), restricted to nonzero vectors of range Fᵀ. -/
def frame_ratios (F : Matrix I K ℝ) : Set ℝ :=
  {r | ∃ z ∈ Set.range (fun y => Fᵀ *ᵥ y), z ≠ 0 ∧
    r = Real.sqrt (Fintype.card K) * Real.sqrt (∑ k, z k ^ 2) / ∑ k, |z k|}

theorem frame_abs_pos (z : K → ℝ) (hz : z ≠ 0) : 0 < ∑ k, |z k| := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨k, mem_univ _, abs_pos.mpr hk⟩

omit [DecidableEq I] in
theorem frame_ratios_bounded (F : Matrix I K ℝ) : BddAbove (frame_ratios F) := by
  refine ⟨Real.sqrt (Fintype.card K), ?_⟩
  rintro _ ⟨z, _, hz, rfl⟩
  have hp := frame_abs_pos z hz
  rw [div_le_iff₀ hp]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨hp.le, ?_⟩
  rw [sq (∑ k, |z k|), Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have h := Finset.single_le_sum (f := fun k => |z k|) (fun _ _ => abs_nonneg _) hk
  simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_left h (abs_nonneg (z k))

/-- Appendix B, (29) iff (31). The zero-dimensional range uses sSup ∅ = 0. -/
theorem frame_ratio_iff [Nonempty K] (F : Matrix I K ℝ) (hf : F * Fᵀ = 1)
    {l : ℝ} (hl : 0 ≤ l) :
    Kashin F (l / Real.sqrt (Fintype.card K)) ↔ sSup (frame_ratios F) ≤ l := by
  have hd : 0 < Real.sqrt (Fintype.card K) := by positivity
  rw [frame_duality F (div_nonneg hl hd.le)]
  constructor
  · intro h
    rcases (frame_ratios F).eq_empty_or_nonempty with he|he
    · rw [he, Real.sSup_empty]
      exact hl
    apply csSup_le he
    rintro _ ⟨_, ⟨y, rfl⟩, hz, rfl⟩
    rw [div_le_iff₀ (frame_abs_pos _ hz), frame_isometry F hf]
    have hy := h y
    rw [div_mul_eq_mul_div, le_div_iff₀ hd] at hy
    rwa [mul_comm] 
  · intro h y
    by_cases hz : Fᵀ *ᵥ y = 0
    · rw [← frame_isometry F hf, hz]
      simp
    have hr := le_csSup (frame_ratios_bounded F) (show
      Real.sqrt (Fintype.card K) * Real.sqrt (∑ k, (Fᵀ *ᵥ y) k ^ 2) /
        (∑ k, |(Fᵀ *ᵥ y) k|) ∈ frame_ratios F from ⟨_, ⟨y, rfl⟩, hz, rfl⟩)
    have hle := hr.trans h
    rw [div_le_iff₀ (frame_abs_pos _ hz), frame_isometry F hf] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
    exact hle

/-- Euclidean norm in coordinates. -/
def euclid (x : K → ℝ) := Real.sqrt (∑ k, x k ^ 2)

theorem euclid_sq (x : K → ℝ) : euclid x ^ 2 = ∑ k, x k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The parameter d denotes δ times the number of columns. -/
def WeakUncertainty (F : Matrix I K ℝ) (d η : ℝ) : Prop :=
  ∀ (s : Finset K) (w : K → ℝ), (s.card : ℝ) ≤ d → (∀ k, k ∉ s → w k = 0) →
    euclid (F *ᵥ w) ≤ η * euclid w

/-- Clip the analysis coefficients and bound the support of the discarded tail. -/
theorem frame_clip (z : K → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ (a : K → ℝ) (s : Finset K), (s.card : ℝ) ≤ d ∧
      (∀ k, |a k| ≤ euclid z / Real.sqrt d) ∧ (∀ k, k ∉ s → (z - a) k = 0) ∧
      euclid (z - a) ≤ euclid z := by
  let m := euclid z / Real.sqrt d
  let a := fun k => max (-m) (min m (z k))
  let s := univ.filter (fun k => m < |z k|)
  have hm : 0 ≤ m := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcard : (s.card : ℝ) ≤ d := by
    have hle : (s.card : ℝ) * m ^ 2 ≤ euclid z ^ 2 := by
      rw [euclid_sq, ← nsmul_eq_mul, ← Finset.sum_const]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => sq_nonneg _))
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← sq_abs (z k)]
      exact pow_le_pow_left₀ hm (mem_filter.mp hk).2.le _
    rcases hm.eq_or_lt with hz|hp
    · have hs : s = ∅ := by
        apply Finset.eq_empty_of_forall_not_mem
        intro k hk
        have hk' := (mem_filter.mp hk).2
        have hpk : 0 < z k ^ 2 := by rw [← sq_abs]; exact pow_pos (hm.trans_lt hk') _
        have he := Finset.sum_pos' (s := univ) (f := fun i => z i ^ 2)
          (fun _ _ => sq_nonneg _) ⟨k, mem_univ _, hpk⟩
        have hm' : 0 < m := div_pos (Real.sqrt_pos.mpr he) (Real.sqrt_pos.mpr hd)
        exact hm'.ne hz
      simpa [hs] using hd.le
    · apply le_of_mul_le_mul_right _ (pow_pos hp 2)
      apply hle.trans
      unfold m
      rw [div_pow, Real.sq_sqrt hd.le, mul_div_cancel₀ _ hd.ne']
  refine ⟨a, s, hcard, ?_, ?_, ?_⟩
  · intro k
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith : -m ≤ m) (min_le_left _ _)⟩
  · intro k hk
    have hle : |z k| ≤ m := le_of_not_gt fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨h1, h2⟩ := abs_le.mp hle
    simp [a, min_eq_right h2, max_eq_right h1]
  · apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [Pi.sub_apply, a]
    by_cases h1 : m ≤ z k
    · rw [min_eq_left h1, max_eq_right (by linarith : -m ≤ m)]
      nlinarith
    · rw [min_eq_right (le_of_not_ge h1)]
      rcases le_total (-m) (z k) with h2|h2
      · rw [max_eq_right h2, sub_self, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_left h2]
        nlinarith

theorem frame_contract (F : Matrix I K ℝ) (hf : F * Fᵀ = 1)
    {d η : ℝ} (hd : 0 < d) (he : 0 ≤ η) (h : WeakUncertainty F d η)
    (x : I → ℝ) : ∃ a : K → ℝ, (∀ k, |a k| ≤ euclid x / Real.sqrt d) ∧
      euclid (x - F *ᵥ a) ≤ η * euclid x := by
  obtain ⟨a, s, hs, ha, hz, hr⟩ := frame_clip (Fᵀ *ᵥ x) hd
  have hi : euclid (Fᵀ *ᵥ x) = euclid x := by unfold euclid; rw [frame_isometry F hf]
  rw [hi] at ha hr
  have hw := (h s _ hs hz).trans (mul_le_mul_of_nonneg_left hr he)
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hf, Matrix.one_mulVec] at hw
  exact ⟨a, ha, hw⟩

/-- After n truncation steps, the remaining error is at most ηⁿ times
the original norm. The coefficient bound is uniform in n. -/
theorem frame_iterate (F : Matrix I K ℝ) (hf : F * Fᵀ = 1)
    {d η : ℝ} (hd : 0 < d) (he : 0 ≤ η) (hlt : η < 1)
    (h : WeakUncertainty F d η) (n : ℕ) (x : I → ℝ) :
    ∃ a : K → ℝ, (∀ k, |a k| ≤ (euclid x / Real.sqrt d) / (1 - η)) ∧
      euclid (x - F *ᵥ a) ≤ η ^ n * euclid x := by
  have hp : 0 < 1 - η := sub_pos.mpr hlt
  induction n generalizing x with
  | zero =>
    refine ⟨0, fun k => ?_, by simp⟩
    have hx : 0 ≤ euclid x := Real.sqrt_nonneg _
    rw [Pi.zero_apply, abs_zero]
    positivity
  | succ n ih =>
    obtain ⟨a, ha, hr⟩ := frame_contract F hf hd he h x
    obtain ⟨b, hb, hb'⟩ := ih (x - F *ᵥ a)
    refine ⟨a + b, fun k => ?_, ?_⟩
    · apply (abs_add_le _ _).trans
      apply (add_le_add (ha k) (hb k)).trans
      have hl := div_le_div_of_nonneg_right hr (Real.sqrt_nonneg d)
      rw [mul_div_assoc] at hl
      rw [add_div' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]
      linarith
    · rw [Matrix.mulVec_add, ← sub_sub, pow_succ, mul_assoc]
      exact hb'.trans (mul_le_mul_of_nonneg_left hr (pow_nonneg he _))

/-- The weak uncertainty principle implies the Kashin level
1 / ((1-η)√δ) when d = δn. A dual argument sums the residual bound. -/
theorem weak_kashin (F : Matrix I K ℝ) (hf : F * Fᵀ = 1)
    {d η : ℝ} (hd : 0 < d) (he : 0 ≤ η) (hlt : η < 1)
    (h : WeakUncertainty F d η) :
    Kashin F ((1 / Real.sqrt d) / (1 - η)) := by
  have hp : 0 < 1 - η := sub_pos.mpr hlt
  rw [frame_duality F (by positivity)]
  intro x
  obtain ⟨a, ha, hr⟩ := frame_contract F hf hd he h x
  let r := euclid x
  let s := ∑ k, |(Fᵀ *ᵥ x) k|
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change r ≤ _ * s
  rcases hr0.eq_or_lt with hz|hrp
  · rw [← hz]
    positivity
  have h1 : x ⬝ᵥ (F *ᵥ a) ≤ (r / Real.sqrt d) * s := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    unfold s
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ha k) (abs_nonneg _)
  have h2 : x ⬝ᵥ (x - F *ᵥ a) ≤ r * (η * r) :=
    (Real.sum_mul_le_sqrt_mul_sqrt univ x (x - F *ᵥ a)).trans
      (mul_le_mul_of_nonneg_left hr hrp.le)
  have hxx : x ⬝ᵥ x = r ^ 2 := by rw [euclid_sq]; simp only [dotProduct, sq]
  rw [dotProduct_sub, hxx] at h2
  apply le_of_mul_le_mul_left _ hrp
  rw [← mul_assoc, ← mul_div_assoc, ← mul_div_assoc, mul_one, div_mul_eq_mul_div,
    le_div_iff₀ hp]
  linarith
end Frame

section SignScan

variable {P : Type*} [Fintype P] [DecidableEq K]

/-- A row of the cached search state consists of a signed partial sum
and a residual exponent, including the negative threshold. -/
def cached_score (z r : P → ℝ) : ℝ := ∑ p, expPair (z p) (r p)

/-- A fixed ordering makes the choice deterministic, ties favor +1.
The count uses one operation per real arithmetic primitive, comparison
or exponential. Per row there are three operations for the exponent
update, two for the candidate sums, seven for each pair of exponentials
(including its accumulation), and two for updating the signed partial
sum. One comparison is shared by the entire column. The finite tables
are evaluated once per step and array indexing is free in this model. -/
def sign_scan (A : P → K → ℝ) : List K → (P → ℝ) → (P → ℝ) → ((K → ℝ) × ℕ)
  | [], _, _ => (fun _ => 1, 0)
  | i :: l, z, r =>
    let r' := fun p => r p - A p i ^ 2 / 2
    let c : ℝ := if cached_score (fun p => z p + A p i) r' ≤
        cached_score (fun p => z p - A p i) r' then 1 else -1
    let tail := sign_scan A l (fun p => z p + A p i * c) r'
    (Function.update tail.1 i c, tail.2 + (3 + 2 + 7 + 7 + 2) * Fintype.card P + 1)

omit [Fintype K] in
theorem scan_cost (A : P → K → ℝ) (l : List K) (z r : P → ℝ) :
    (sign_scan A l z r).2 = l.length * (21 * Fintype.card P + 1) := by
  induction l generalizing z r with
  | nil => simp [sign_scan]
  | cons i l ih => simp only [sign_scan, ih, List.length_cons]; ring

omit [Fintype K] in
/-- Correctness of the cached update and sign choice in one invariant. -/
theorem scan_invariant (A : P → K → ℝ) (l : List K) (hl : l.Nodup) (z r : P → ℝ) (t : ℝ)
    (hr : ∀ p, r p = (∑ i ∈ l.toFinset, A p i ^ 2 / 2) - t) :
    let u := (sign_scan A l z r).1
    (∀ i, u i = 1 ∨ u i = -1) ∧
      (∑ p, expPair (z p + ∑ i ∈ l.toFinset, A p i * u i) (-t)) ≤
        potential A l.toFinset z t := by
  induction l generalizing z r with
  | nil => simp [sign_scan, potential]
  | cons i l ih =>
    obtain ⟨hni, hnd⟩ := List.nodup_cons.mp hl
    have hi : i ∉ l.toFinset := by simpa using hni
    let r' := fun p => r p - A p i ^ 2 / 2
    have hr' (p : P) : r' p = (∑ j ∈ l.toFinset, A p j ^ 2 / 2) - t := by
      unfold r'
      rw [hr, List.toFinset_cons, Finset.sum_insert hi]
      ring
    let zp := fun p => z p + A p i
    let zm := fun p => z p - A p i
    let c : ℝ := if cached_score zp r' ≤ cached_score zm r' then 1 else -1
    have hc : c = 1 ∨ c = -1 := by unfold c; split <;> simp
    have hcache (x : P → ℝ) : cached_score x r' = potential A l.toFinset x t := by
      simp only [cached_score, potential, hr']
    let z' := fun p => z p + A p i * c
    have hstep : potential A l.toFinset z' t ≤ potential A (insert i l.toFinset) z t := by
      have hs := potential_step A l.toFinset i hi z t
      change potential A l.toFinset zp t + potential A l.toFinset zm t ≤ _ at hs
      unfold z' c
      rw [hcache, hcache]
      split
      · simp only [mul_one]
        change potential A l.toFinset zp t ≤ _
        linarith
      · simp only [mul_neg_one, ← sub_eq_add_neg]
        change potential A l.toFinset zm t ≤ _
        linarith
    let u := (sign_scan A l z' r').1
    obtain ⟨hu, hv⟩ := ih hnd z' r' hr'
    rw [List.toFinset_cons]
    change (∀ j, Function.update u i c j = 1 ∨ Function.update u i c j = -1) ∧
      (∑ p, expPair (z p + ∑ j ∈ insert i l.toFinset, A p j * Function.update u i c j) (-t)) ≤ _
    refine ⟨fun j => ?_, le_trans ?_ (hv.trans hstep)⟩
    · by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hc
      · rw [Function.update_of_ne hj]
        exact hu j
    · apply le_of_eq
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_insert hi, Function.update_self, ← add_assoc]
      have he : (∑ j ∈ l.toFinset, A p j * Function.update u i c j) =
          ∑ j ∈ l.toFinset, A p j * u j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
      rw [he]

/-- Certify the deterministic output directly from the initial potential. -/
theorem scan_certified (A : P → K → ℝ) (t : ℝ)
    (h : potential A univ (fun _ => 0) t < 1) :
    let u := (sign_scan A (univ : Finset K).toList (fun _ => 0)
      (fun p => (∑ i, A p i ^ 2 / 2) - t)).1
    (∀ i, u i = 1 ∨ u i = -1) ∧ ∀ p, |∑ i, A p i * u i| < t := by
  have hp := scan_invariant A (univ : Finset K).toList (Finset.nodup_toList _)
    (fun _ => 0) (fun p => (∑ i, A p i ^ 2 / 2) - t) t (by simp)
  simp only [Finset.toList_toFinset, zero_add] at hp
  let u := (sign_scan A (univ : Finset K).toList (fun _ => 0)
      (fun p => (∑ i, A p i ^ 2 / 2) - t)).1
  refine ⟨hp.1, fun p => expPair_cert ?_⟩
  exact lt_of_le_of_lt (Finset.single_le_sum
    (f := fun q => expPair (∑ i, A q i * u i) (-t))
    (fun _ _ => expPair_nonneg _ _) (mem_univ p)) (hp.2.trans_lt h)

end SignScan

section Deterministic
variable [DecidableEq K] [Nonempty K] [Nonempty J]

/-- Scan the scaled instance. The setup budget covers eight operations
for τ, w and the threshold, two per entry of A, and three per entry plus
one per row to initialize the residual exponents. -/
def scaled_scan (H : Matrix K K ℝ) (x : J → K → ℝ) : (K → ℝ) × ℕ :=
  let d := Fintype.card K
  let n := Fintype.card J
  let τ := threshold n d
  let w : ℝ := d * τ
  let A : J × K → K → ℝ := fun p i => w * (H p.2 i * x p.1 i)
  let result := sign_scan A (univ : Finset K).toList (fun _ => 0)
    (fun p => (∑ i, A p i ^ 2 / 2) - w * τ)
  (result.1, result.2 + 8 + n * d * (5 * d + 1))

/-- Normalization uses d squares, d additions, one root and d divisions
per input, with an extra comparison for the zero case. -/
def deterministic_scan (H : Matrix K K ℝ) (x : J → K → ℝ) : (K → ℝ) × ℕ :=
  let y := fun j i => x j i / Real.sqrt (∑ k, x j k ^ 2)
  let result := scaled_scan H y
  (result.1, result.2 + Fintype.card J * (3 * Fintype.card K + 2))

/-- Explicit O(N d²) bound in the exact-real table model. -/
theorem deterministic_scan_cost (H : Matrix K K ℝ) (x : J → K → ℝ) :
    (deterministic_scan H x).2 ≤ 41 * Fintype.card J * (Fintype.card K) ^ 2 := by
  simp only [deterministic_scan, scaled_scan, scan_cost, Finset.length_toList, Finset.card_univ,
    Fintype.card_prod]
  let n := Fintype.card J
  let d := Fintype.card K
  have hn : 1 ≤ n := Fintype.card_pos
  have hd : 1 ≤ d := Fintype.card_pos
  have hnd : d ≤ n * d := by simpa using Nat.mul_le_mul_right d hn
  have hnd' : n ≤ n * d := by simpa using Nat.mul_le_mul_left n hd
  have hdd : n * d ≤ n * d ^ 2 := Nat.mul_le_mul_left n (by nlinarith)
  change d * (21 * (n * d) + 1) + 8 + n * d * (5 * d + 1) + n * (3 * d + 2) ≤ 41 * n * d ^ 2
  linarith

/-- The exact scan works with an upper bound on the scaled coefficients.
This includes non-Hadamard transforms. -/
theorem scaled_scan_correct (H : Matrix K K ℝ) (x : J → K → ℝ)
    (hx : ∀ j k, (∑ i, (H k i * x j i) ^ 2) ≤ 1 / (Fintype.card K : ℝ)) :
    let u := (scaled_scan H x).1
    (∀ i, u i = 1 ∨ u i = -1) ∧
      ∀ j k, |∑ i, H k i * x j i * u i| < threshold (Fintype.card J) (Fintype.card K) := by
  let d : ℝ := Fintype.card K
  let n : ℝ := Fintype.card J
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast Fintype.card_pos (α := K)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast Fintype.card_pos (α := J)
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by linarith
  have h4 : 1 < 4 * n * d := by nlinarith [mul_le_mul hn hd (by norm_num) hn0.le]
  let τ := threshold (Fintype.card J) (Fintype.card K)
  have hlog := Real.log_pos h4
  have hτ : 0 < τ := Real.sqrt_pos.2 (show 0 < 2 * Real.log (4 * n * d) / d by positivity)
  have hτ2 : τ ^ 2 = 2 * Real.log (4 * n * d) / d :=
    Real.sq_sqrt (show 0 ≤ 2 * Real.log (4 * n * d) / d by positivity)
  let w := d * τ
  have hw : 0 < w := mul_pos hd0 hτ
  let A : J × K → K → ℝ := fun p i => w * (H p.2 i * x p.1 i)
  have hA : ∀ p, (∑ i, A p i ^ 2) ≤ w ^ 2 / d := by
    intro p
    simp only [A, mul_pow w, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (hx p.1 p.2) (sq_nonneg w)).trans
    change w ^ 2 * (1 / d) ≤ w ^ 2 / d
    exact le_of_eq (by ring)
  have hexp : w ^ 2 / d / 2 - w * τ = -Real.log (4 * n * d) := by
    unfold w
    field_simp at hτ2 ⊢
    nlinarith
  have hpot : potential A univ (fun _ => 0) (w * τ) < 1 := by
    apply lt_of_le_of_lt (initial_estimate A _ _ hA)
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity), Fintype.card_prod, Nat.cast_mul]
    change n * d * (2 * (4 * n * d)⁻¹) < 1
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hn0 hd0]
  obtain ⟨hu, hu'⟩ := scan_certified A _ hpot
  refine ⟨hu, fun j k => ?_⟩
  have he := hu' (j,k)
  let u := (scaled_scan H x).1
  change |∑ i, A (j,k) i * u i| < w * τ at he
  change |∑ i, H k i * x j i * u i| < τ
  have hmul : (∑ i, A (j,k) i * u i) = w * ∑ i, H k i * x j i * u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [hmul, abs_mul, abs_of_pos hw] at he
  exact lt_of_mul_lt_mul_left he hw.le

/-- A flatness constant C for any transform with Hₖᵢ² ≤ C²/d.
Set C = 1 for Theorem 7.1 or √2 for the DCT-II. -/
theorem deterministic_scan_correct (H : Matrix K K ℝ) (x : J → K → ℝ)
    {C : ℝ} (hc : 0 < C) (hH : ∀ k i, H k i ^ 2 ≤ C ^ 2 / (Fintype.card K : ℝ)) :
    let u := (deterministic_scan (C⁻¹ • H) x).1
    (∀ i, u i = 1 ∨ u i = -1) ∧ ∀ j k,
      |∑ i, H k i * x j i * u i| ≤ Real.sqrt (∑ i, x j i ^ 2) *
        (C * threshold (Fintype.card J) (Fintype.card K)) := by
  let r : J → ℝ := fun j => Real.sqrt (∑ i, x j i ^ 2)
  let y : J → K → ℝ := fun j i => x j i / r j
  have hr : ∀ j, r j ^ 2 = ∑ i, x j i ^ 2 := fun j =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hy : ∀ j, (∑ i, y j i ^ 2) ≤ 1 := by
    intro j
    simp only [y, div_pow]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← hr j]
    by_cases hz : r j = 0
    · simp [hz]
    · rw [mul_inv_cancel₀ (pow_ne_zero _ hz)]
  have hx : ∀ j i, x j i = r j * y j i := by
    intro j i
    unfold y
    by_cases hz : r j = 0
    · rw [hz, zero_mul]
      have hle : x j i ^ 2 ≤ ∑ k, x j k ^ 2 :=
        Finset.single_le_sum (f := fun k => x j k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [← hr, hz] at hle
      nlinarith
    · field_simp
  let G := C⁻¹ • H
  have hg (k i : K) : G k i ^ 2 ≤ 1 / (Fintype.card K : ℝ) := by
    simp only [G, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow]
    apply (mul_le_mul_of_nonneg_left (hH k i) (by positivity : 0 ≤ (C ^ 2)⁻¹)).trans
    rw [← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne')]
  have hgy (j : J) (k : K) : (∑ i, (G k i * y j i)^2) ≤ 1 / (Fintype.card K : ℝ) := by
    simp only [mul_pow]
    apply le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hg k i) (sq_nonneg (y j i)))
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hy j) (by positivity)).trans (mul_one _).le
  obtain ⟨hu, h⟩ := scaled_scan_correct G y hgy
  let u := (scaled_scan G y).1
  refine ⟨hu, fun j k => ?_⟩
  have hpos : 0 ≤ r j := Real.sqrt_nonneg _
  have he : (∑ i, H k i * x j i * u i) = r j * (C * ∑ i, G k i * y j i * u i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx j i]
    simp only [G, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  change |∑ i, H k i * x j i * u i| ≤ r j * _
  rw [he, abs_mul, abs_of_nonneg hpos, abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j k).le hc.le) hpos

end Deterministic

section Concentration
variable [Nonempty I] [Nonempty K]

/-- Equation (25) on the already rotated rows. In Lean a zero row has
ratio 0, so it cannot change the maximum for a nonzero family. -/
def worst_ratio (X : Matrix I K ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => (Fintype.card K : ℝ) * peak (X i) / ∑ k, X i k ^ 2)

theorem worst_entry (X : Matrix I K ℝ) (i : I) :
    peak (X i) ≤ (worst_ratio X / Fintype.card K) * ∑ k, X i k ^ 2 := by
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  have h := Finset.le_sup' (s := univ)
    (fun i => (Fintype.card K : ℝ) * peak (X i) / ∑ k, X i k ^ 2) (mem_univ i)
  rcases (Finset.sum_nonneg (s := univ) (fun k _ => sq_nonneg (X i k))).eq_or_lt with he|he
  · rw [← he, mul_zero]
    apply Finset.sup'_le
    exact fun k hk => (Finset.single_le_sum (f := fun j => X i j ^ 2)
      (fun j _ => sq_nonneg _) hk).trans_eq he.symm
  · rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
    exact (div_le_iff₀ he).mp h

theorem worst_max (X : Matrix I K ℝ) (hn : ∃ i k, X i k ≠ 0) :
    IsGreatest {r | ∃ i, X i ≠ 0 ∧
      r = (Fintype.card K : ℝ) * peak (X i) / ∑ k, X i k ^ 2} (worst_ratio X) := by
  let f := fun i => (Fintype.card K : ℝ) * peak (X i) / ∑ k, X i k ^ 2
  have h (i : I) : f i ≤ worst_ratio X := Finset.le_sup' f (mem_univ i)
  obtain ⟨i, k, hx⟩ := hn
  have hpos : 0 < f i := by
    have he := Finset.sum_pos' (s := univ) (f := fun j => X i j ^ 2)
      (fun _ _ => sq_nonneg _) ⟨k, mem_univ _, sq_pos_of_ne_zero hx⟩
    have hp := (sq_pos_of_ne_zero hx).trans_le (entry_le_peak _ k)
    unfold f
    positivity
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
  refine ⟨⟨j, ?_, hj⟩, ?_⟩
  · intro hz
    have hh : 0 < f j := (hpos.trans_le (h i)).trans_eq hj
    simp [f, hz] at hh
  · rintro _ ⟨j, _, rfl⟩
    exact h j

theorem worst_aggregate (X : Matrix I K ℝ) :
    ranges X ≤ (worst_ratio X / Fintype.card K) * energy X :=
  aggregate_flat _ _ (worst_entry X)

end Concentration

theorem factor_tendsto [DecidableEq K] [DecidableEq D] [DecidableEq J]
    {A : Matrix I K ℝ} {B : Matrix K J ℝ} (sv : ThinSVD (A * B) D)
    (hn : (∑ d, sv.σ d) ≠ 0) {T S : ℝ → Matrix K K ℝ} (h : Regularized A B T S) :
    Tendsto (fun t => energy (A * T t) * energy (S t * B) / (∑ d, sv.σ d) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have ht := (regularized_tendsto sv h).div_const ((∑ d, sv.σ d) ^ 2)
  rw [div_self (pow_ne_zero 2 hn)] at ht
  exact ht

/-- Dimension-independent eventual boundedness in (27), over an arbitrary
index filter. Apply with the exact identity two_loss and g → 1. -/
theorem ratio_bounded_iff {α : Type*} {l : Filter α} (g u : α → ℝ)
    (h : Tendsto g l (𝓝 1)) (hu : ∀ i, 0 ≤ u i) :
    (∃ C : ℝ, ∀ᶠ i in l, g i * u i ≤ C) ↔ (∃ C : ℝ, ∀ᶠ i in l, u i ≤ C) := by
  constructor
  · rintro ⟨C, hc⟩
    refine ⟨2 * C, ?_⟩
    filter_upwards [hc, h.eventually (lt_mem_nhds (a := 1 / 2) (by norm_num))] with i hi hg
    linarith [mul_le_mul_of_nonneg_right hg.le (hu i)]
  · rintro ⟨C, hc⟩
    refine ⟨2 * C, ?_⟩
    filter_upwards [hc, h.eventually (gt_mem_nhds (b := 2) (by norm_num))] with i hi hg
    linarith [mul_le_mul_of_nonneg_right hg.le (hu i)]

section AllDimensions
variable [DecidableEq K] [Nonempty K] [Nonempty (I ⊕ J)]

/-- Joint deterministic rotation for entries bounded by √(2/K). -/
theorem dct_rotation (X : Matrix I K ℝ) (Y : Matrix K J ℝ)
    (H : Matrix K K ℝ) (hh : H * Hᵀ = 1)
    (hm : ∀ i j, H i j ^ 2 ≤ 2 / (Fintype.card K : ℝ)) :
    let τ := Real.sqrt 2 * threshold (Fintype.card (I ⊕ J)) (Fintype.card K)
    ∃ W : Matrix K K ℝ, W * Wᵀ = 1 ∧
      (∀ i, peak ((X * W) i) ≤ τ ^ 2 * ∑ k, X i k ^ 2) ∧
      (∀ j, peak ((Wᵀ * Y)ᵀ j) ≤ τ ^ 2 * ∑ k, Yᵀ j k ^ 2) := by
  let τ := Real.sqrt 2 * threshold (Fintype.card (I ⊕ J)) (Fintype.card K)
  let z := Sum.elim (fun i => X i) (fun j => Yᵀ j)
  have hh' : ∀ i j, H i j ^ 2 ≤ Real.sqrt 2 ^ 2 / (Fintype.card K : ℝ) := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact hm
  let u := (deterministic_scan ((Real.sqrt 2)⁻¹ • H) z).1
  obtain ⟨hu, hf⟩ := deterministic_scan_correct H z (by positivity : 0 < Real.sqrt 2) hh'
  change ∀ i, u i = 1 ∨ u i = -1 at hu
  let W := diagonal u * Hᵀ
  have hw : W * Wᵀ = 1 := by
    unfold W
    rw [transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (diagonal u), Matrix.mul_eq_one_comm.mp hh, Matrix.mul_one,
      diagonal_mul_diagonal]
    have hs : (fun i => u i * u i) = (fun _ => (1 : ℝ)) :=
      funext fun i => by rcases hu i with h|h <;> simp [h]
    rw [hs, diagonal_one]
  have h (p : I ⊕ J) (j : K) :
      (∑ i, z p i * W i j) ^ 2 ≤ τ ^ 2 * ∑ i, z p i ^ 2 := by
    have he : (∑ i, z p i * W i j) = ∑ i, H j i * z p i * u i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [W, diagonal_mul, transpose_apply]
      ring
    rw [he, ← sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (hf p j) 2)
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_comm]
  refine ⟨W, hw, fun i => Finset.sup'_le _ _ (fun j _ => ?_), fun j => ?_⟩
  · exact h (Sum.inl i) j
  · rw [transpose_mul, transpose_transpose]
    apply Finset.sup'_le
    exact fun k _ => h (Sum.inr j) k

/-- Logarithmic inner-gauge upper bound in every dimension. The DCT-II
with selected signs costs at most twice the Hadamard threshold squared. -/
theorem inner_dct_upper [DecidableEq J] [DecidableEq D] (A : Matrix I K ℝ)
    (B : Matrix K J ℝ) (sv : ThinSVD (A * B) D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {v : ℝ}
    (hv : ∀ T S : Matrix K K ℝ, T * S = 1 → v ≤ leading (A * T) (S * B) a b) :
    v ≤ (Real.sqrt 2 * threshold (Fintype.card (I ⊕ J)) (Fintype.card K)) ^ 2 *
      (a + b) * (∑ d, sv.σ d) ^ 2 := by
  let e := Fintype.equivFin K
  let H := (dct (Fintype.card K)).submatrix e e
  have hh : H * Hᵀ = 1 := by
    unfold H
    rw [transpose_submatrix, submatrix_mul_equiv, dct_orth, submatrix_one_equiv]
  have hm : ∀ i j, H i j ^ 2 ≤ 2 / (Fintype.card K : ℝ) := fun i j => dct_peak _ (e i) (e j)
  obtain ⟨T, S, hreg⟩ := regularized_exists A B
  have hc : ∀ t, ∃ W : Matrix K K ℝ, W * Wᵀ = 1 ∧
      (∀ i, peak ((A * T t * W) i) ≤
        (Real.sqrt 2 * threshold (Fintype.card (I ⊕ J)) (Fintype.card K)) ^ 2 * ∑ k, (A * T t) i k ^ 2) ∧
      (∀ j, peak ((Wᵀ * (S t * B))ᵀ j) ≤
        (Real.sqrt 2 * threshold (Fintype.card (I ⊕ J)) (Fintype.card K)) ^ 2 * ∑ k, (S t * B)ᵀ j k ^ 2) :=
    fun t => dct_rotation _ _ H hh hm
  choose W hw hx hy using hc
  obtain ⟨r, hr, hbnd⟩ := inner_asymptotic sv hreg W (fun t _ => hw t) ha hb
    (fun t _ => hx t) (fun t _ => hy t)
  let z := (Real.sqrt 2 * threshold (Fintype.card (I ⊕ J)) (Fintype.card K)) ^ 2 * (a + b) * (∑ d, sv.σ d) ^ 2
  have hl : Tendsto (fun t => z + r t) (𝓝[>] 0) (𝓝 z) := by simpa using hr.const_add z
  apply ge_of_tendsto hl
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  apply le_trans _ (hbnd t ht)
  rw [Matrix.mul_assoc A, ← Matrix.mul_assoc (W t)ᵀ]
  apply hv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W t), hw, Matrix.one_mul, (hreg t ht).1]

end AllDimensions

end Atlas.Nuclear
