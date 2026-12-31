import Atlas.WalkSampler

/-!
# Signed Gram–Schmidt walk and Corollary A.1

The result `signed_walk` discharges the external `SignedWalk` hypothesis of
`WalkNet`. A single sampler, independent of the test direction and the
confidence level, suffices. Work counts charge exact real arithmetic, tests
and comparisons. They exclude integer indexing and storage.
-/
noncomputable section
namespace Atlas.Discrepancy.Walk
open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {K I : Type*} [Fintype K] [Fintype I]

def embed (u : I → ℝ) : EuclideanSpace ℝ I := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm u

theorem embed_norm (u : I → ℝ) : ‖embed u‖^2 = energy u := by
  rw [← tuple_energy,embed,LinearEquiv.apply_symm_apply]

theorem embed_dot (v u : I → ℝ) : ⟪embed u, embed v⟫ = dot v u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rfl

theorem embed_image (W : K → I → ℝ) (y : K → ℝ) :
    foldRows (fun k => embed (W k)) y = embed (imageVec W y) := by
  let e := WithLp.linearEquiv 2 ℝ (I → ℝ)
  apply e.injective
  unfold foldRows
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,imageVec,embed,e,
    LinearEquiv.apply_symm_apply]

theorem project_score (W : K → I → ℝ) (u : I → ℝ) (a : ℝ) (x : K → ℝ) :
    score (fun k => embed (W k)) (a • embed u) x = a * dot (imageVec W (signed x)) u := by
  rw [score,real_inner_smul_left,embed_image,embed_dot]

def unsigned (t : K → ℝ) := fun k => (t k + 1)/2

omit [Fintype K] in
theorem unsigned_mem (t : K → ℝ) (ht : ∀ k, -1 ≤ t k ∧ t k ≤ 1) : Box (unsigned t) := by
  intro i
  unfold unsigned
  constructor <;> linarith [(ht i).1,(ht i).2]

omit [Fintype K] in
theorem signed_unsigned (t : K → ℝ) : signed (unsigned t) = t := by
  funext k
  unfold signed unsigned
  ring

section Ordered
variable [LinearOrder K]

def walkSigns (W : K → I → ℝ) (t : K → ℝ) (ω : ℝ) : K → ℝ :=
  signed (sample (fun k => embed (W k)) (Fintype.card K) (unsigned t) ω).1

theorem walk_signs_mem (W : K → I → ℝ) (t : K → ℝ) (ht : ∀ k, -1 ≤ t k ∧ t k ≤ 1)
    (ω : ℝ) (i : K) : walkSigns W t ω i = -1 ∨ walkSigns W t ω i = 1 := by
  rcases sample_binary (fun k => embed (W k)) _ _ (unsigned_mem _ ht) (card_le_univ _) ω i
    with h|h <;> norm_num [walkSigns,signed,h]

theorem walk_signs_mean (W : K → I → ℝ) (t : K → ℝ) (ht : ∀ k, -1 ≤ t k ∧ t k ≤ 1)
    (i : K) : (∫ ω, walkSigns W t ω i ∂uniformSeed) = t i := by
  rw [uniformSeed, ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact (sample_barycenter _ _ _ _ (unsigned_mem _ ht)).trans (congrFun (signed_unsigned t) i)

/-- Every unit-vector test of the centered signed sum is 40-sub-Gaussian. -/
theorem walk_signs_mgf (W : K → I → ℝ) (t : K → ℝ) (hW : ∀ k, energy (W k) ≤ 1)
    (ht : ∀ k, -1 ≤ t k ∧ t k ≤ 1) (u : I → ℝ) (hu : energy u = 1) :
    HasSubgaussianMGF (fun ω => dot (imageVec W (fun k => walkSigns W t ω k - t k)) u)
      40 uniformSeed := by
  let V := fun k => embed (W k)
  have hv (k : K) : ‖V k‖^2 ≤ 1 := (embed_norm _).le.trans (hW k)
  let X := fun ω => dot (imageVec W (fun k => walkSigns W t ω k - t k)) u
  have both (a : ℝ) : Integrable (fun ω => exp (a * X ω)) uniformSeed ∧
      (∫ ω, exp (a * X ω) ∂uniformSeed) ≤ exp (40 * a^2 / 2) := by
    have h := sample_centered V hv (a • embed u) _ (unsigned_mem _ ht)
    have e (ω : ℝ) : a * X ω =
        score V (a • embed u) (sample V (Fintype.card K) (unsigned t) ω).1 -
        score V (a • embed u) (unsigned t) := by
      unfold V
      rw [project_score,project_score,signed_unsigned]
      simp only [X,walkSigns,dot,imageVec,sub_mul,sum_sub_distrib]
      ring
    simp_rw [e]
    rw [show 40 * a^2 / 2 = 20 * ‖a • embed u‖^2 by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,embed_norm,hu]
      ring]
    exact h
  exact ⟨fun a => (both a).1,fun a => by simpa [mgf,X] using (both a).2⟩

/-- Work of the signed sampler. Include the two affine coordinate changes. -/
theorem walk_signs_work (W : K → I → ℝ) (t : K → ℝ) (ω : ℝ) :
    let n := Fintype.card K
    let m := Fintype.card I
    (sample (fun k => embed (W k)) n (unsigned t) ω).2 + 4*n ≤
      n * (n * (n * (6*m+2*n+2)) + 40*n + 12) + 4*n := by
  simpa [passCharge,sweepCharge] using Nat.add_le_add_right
    (sample_work (fun k => embed (W k)) (Fintype.card K) (unsigned t) ω) (4 * Fintype.card K)

end Ordered

/-- No order needs to be supplied. Any fixed enumeration suffices. -/
theorem signed_walk (K I : Type*) [Fintype K] [Fintype I] : SignedWalk uniformSeed K I := by
  letI := LinearOrder.lift' (Fintype.equivFin K) (Fintype.equivFin K).injective
  intro W t hW ht
  exact ⟨walkSigns W t,walk_signs_mem W t ht,walk_signs_mgf W t hW ht⟩

end Atlas.Discrepancy.Walk
