import Atlas.WalkProof

/-!
# Corollary A.1 for one specified draw, in the original dimension

The row-span isometry only occurs in the analysis. The routine does not
compute the rank, basis, covering net or any directional exponential.
-/
noncomputable section
namespace Atlas.Discrepancy.Walk
open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {K I : Type*} [Fintype K] [Fintype I]

/-- Transfer unit tests in rank-many coordinates back to the input coordinates.
All errors, including those from a fixed draw, keep their squared norm. -/
theorem rank_tests (V : Matrix K I ℝ) :
    ∃ (r : ℕ) (W : K → Fin r → ℝ), r = V.rank ∧
      (∀ z, energy (imageVec W z) = energy (imageVec V z)) ∧
      ∀ u, energy u = 1 → ∃ v, energy v = 1 ∧
        ∀ z, dot (imageVec W z) u = dot (imageVec V z) v := by
  let e : EuclideanSpace ℝ I ≃ₗ[ℝ] (I → ℝ) := WithLp.linearEquiv 2 ℝ _
  let S := Submodule.span ℝ (Set.range V.row)
  let L := Submodule.map e.symm.toLinearMap S
  let x : K → L := fun k => ⟨e.symm (V k),⟨V k,Submodule.subset_span ⟨k,rfl⟩,rfl⟩⟩
  let r := Module.finrank ℝ L
  let B := (stdOrthonormalBasis ℝ L).repr
  let F : EuclideanSpace ℝ (Fin r) ≃ₗ[ℝ] (Fin r → ℝ) := WithLp.linearEquiv 2 ℝ _
  let W := fun k => F (B (x k))
  let y := fun z : K → ℝ => ∑ k, z k • x k
  have hleft (z : K → ℝ) : embed (imageVec W z) = B (y z) := by
    rw [← embed_image]
    unfold y foldRows
    rw [map_sum]
    simp only [map_smul,W,F,embed,LinearEquiv.symm_apply_apply]
  have hright (z : K → ℝ) : embed (imageVec V z) = (y z).val := by
    rw [← embed_image]
    unfold y foldRows
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
    rfl
  refine ⟨r,W,?_,?_,?_⟩
  · rw [Matrix.rank_eq_finrank_span_row]
    exact e.symm.finrank_map_eq S
  · intro z
    rw [← embed_norm,← embed_norm,hleft,hright,B.norm_map,Submodule.norm_coe]
  · intro u hu
    let t := B.symm (embed u)
    refine ⟨e t.val,?_,?_⟩
    · rw [← embed_norm,embed,show (WithLp.linearEquiv 2 ℝ (I → ℝ)) = e from rfl,
        LinearEquiv.symm_apply_apply,Submodule.norm_coe]
      unfold t
      rw [B.symm.norm_map,embed_norm,hu]
    · intro z
      rw [← embed_dot,← embed_dot,hleft,hright]
      have he : embed (e t.val) = t.val := e.symm_apply_apply _
      rw [he,← Submodule.coe_inner,← B.inner_map_map t (y z)]
      simp only [t,LinearIsometryEquiv.apply_symm_apply]

/-- For centered coordinates, including an arbitrary fixed term adds its
squared norm exactly. -/
theorem affine_identity (Z : ℝ → I → ℝ)
    (hZ : ∀ i, MemLp (fun ω => Z ω i) 2 uniformSeed)
    (hm : ∀ i, (∫ ω, Z ω i ∂uniformSeed) = 0) (g : I → ℝ) :
    (∫ ω, energy (fun i => Z ω i + g i) ∂uniformSeed) =
      energy g + ∫ ω, energy (Z ω) ∂uniformSeed := by
  letI := seed_law
  have hi (i : I) : Integrable (fun ω => (Z ω i + g i)^2) uniformSeed :=
    ((hZ i).add (memLp_const (g i))).integrable_sq
  unfold energy
  rw [integral_finset_sum _ (fun i _ => hi i),integral_finset_sum _ (fun i _ =>
    (hZ i).integrable_sq),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have ha : (fun ω => (Z ω i + g i)^2) =
      (fun ω => Z ω i ^ 2 + (2*g i)*Z ω i + g i ^ 2) := by funext ω; ring
  have ht := ((hZ i).integrable (by norm_num)).const_mul (2*g i)
  have hu : Integrable (fun ω => Z ω i ^ 2 + (2*g i)*Z ω i) uniformSeed :=
    (hZ i).integrable_sq.add ht
  rw [ha,integral_add hu (integrable_const _), integral_add (hZ i).integrable_sq ht,
    integral_const_mul, hm, integral_const,measureReal_univ_eq_one,one_smul]
  ring

variable [LinearOrder K]

/-- Divide by the supplied radius only when it is nonzero. The same random
draw applies at zero radius and retains the prescribed marginal means. -/
def scaledRows (V : Matrix K I ℝ) (R : ℝ) : K → I → ℝ :=
  if R = 0 then fun _ _ => 0 else fun k i => V k i / R

def draw (V : Matrix K I ℝ) (θ : K → ℝ) (R ω : ℝ) : (K → ℝ) × ℕ :=
  let W := fun k => embed (scaledRows V R k)
  let n := Fintype.card K
  let z := sample W n θ ω
  (z.1,z.2 + n * Fintype.card I + 1)

theorem draw_work (V : Matrix K I ℝ) (θ : K → ℝ) (R ω : ℝ) :
    let n := Fintype.card K
    let m := Fintype.card I
    (draw V θ R ω).2 ≤ n * (n * (n * (6*m+2*n+2)) + 40*n + 12) + n*m + 1 := by
  simpa [draw,passCharge,sweepCharge] using Nat.add_le_add_right (Nat.add_le_add_right
    (sample_work (fun k => embed (scaledRows V R k)) (Fintype.card K) θ ω)
    (Fintype.card K * Fintype.card I)) 1

theorem draw_binary (V : Matrix K I ℝ) (θ : K → ℝ) (hθ : Box θ) (R ω : ℝ) :
    Binary (draw V θ R ω).1 :=
  sample_binary _ _ _ hθ (card_le_univ _) _

theorem draw_mean (V : Matrix K I ℝ) (θ : K → ℝ) (hθ : Box θ) (R : ℝ) (i : K) :
    (∫ ω, (draw V θ R ω).1 i ∂uniformSeed) = θ i := by
  letI := seed_law
  let W := fun k => embed (scaledRows V R k)
  have hi : Integrable (fun ω => (draw V θ R ω).1 i) uniformSeed :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (sample_integrable W (fun z => z i) _ _ hθ)
  have he : (∫ ω, 2*(draw V θ R ω).1 i - 1 ∂uniformSeed) = 2*θ i - 1 := by
    rw [uniformSeed,← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    exact sample_barycenter W i _ _ hθ
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at he
  linarith

theorem draw_mgf (V : Matrix K I ℝ) (θ : K → ℝ) (hθ : Box θ) (R : ℝ) (hR : 0 < R)
    (hV : ∀ k, energy (V k) ≤ R^2) (u : I → ℝ) (hu : energy u = 1) :
    HasSubgaussianMGF (fun ω =>
      2 * dot (imageVec V (fun k => (draw V θ R ω).1 k - θ k)) u / R) 40 uniformSeed := by
  let W := scaledRows V R
  have hW (k : K) : energy (W k) ≤ 1 := by
    simp only [energy,W,scaledRows,if_neg hR.ne',div_pow,← Finset.sum_div]
    exact (div_le_one (pow_pos hR 2)).mpr (hV k)
  have ht : unsigned (signed θ) = θ := by
    funext k
    unfold unsigned signed
    ring
  let b := walkSigns W (signed θ)
  have hb (ω : ℝ) (k : K) : (draw V θ R ω).1 k = (b ω k + 1)/2 := by
    unfold b walkSigns
    rw [ht]
    unfold draw signed W
    dsimp only
    ring
  have h := walk_signs_mgf W (signed θ) hW (signed_mem hθ) u hu
  simp_rw [hb,signed_to_binary]
  have hw : W = (fun k i => V k i / R) := if_neg hR.ne'
  rw [← hw]
  exact h

/-- Corollary A.1, equations (20) and (21), and the affine variant. All
three conclusions use the same ambient walk, without a basis computation or
a choice of witness depending on the test, the shift or δ. The per-draw
work bound and unbiasedness are `draw_work` and `draw_mean`. -/
theorem draw_bounds (V : Matrix K I ℝ) (θ : K → ℝ) (hθ : Box θ) (R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hu : δ < 1) (hV : ∀ k, energy (V k) ≤ R^2) :
    let Z := fun ω => imageVec V (fun k => (draw V θ R ω).1 k - θ k)
    (∀ ω, Binary (draw V θ R ω).1) ∧
    (1 - δ ≤ uniformSeed.real {ω | Real.sqrt (energy (Z ω)) ≤
      2 * Real.sqrt 20 * R * Real.sqrt ((V.rank : ℝ)*Real.log 5 + Real.log (2/δ))}) ∧
    (∫ ω, energy (Z ω) ∂uniformSeed) ≤ 10*R^2*(V.rank : ℝ) ∧
    ∀ g : I → ℝ, (∫ ω, energy (fun i => Z ω i + g i) ∂uniformSeed) ≤
      energy g + 10*R^2*(V.rank : ℝ) := by
  letI := seed_law
  intro Z
  refine ⟨draw_binary V θ hθ R,?_⟩
  rcases hR.eq_or_lt with hr|hr
  · subst R
    have hz (k : K) (i : I) : V k i = 0 := by
      have hh : V k i ^ 2 ≤ energy (V k) :=
        single_le_sum (fun j _ => sq_nonneg (V k j)) (mem_univ i)
      nlinarith [hV k]
    simp [Z,energy,imageVec,hz,measureReal_univ_eq_one]
    exact hδ.le
  · obtain ⟨r,W,he,henergy,hlift⟩ := rank_tests V
    let Y := fun ω => imageVec W (fun k => (draw V θ R ω).1 k - θ k)
    have hm (u : Fin r → ℝ) (he : energy u = 1) :
        HasSubgaussianMGF (fun ω => 2 * dot (Y ω) u / R) 40 uniformSeed := by
      obtain ⟨v,hv,ht⟩ := hlift u he
      simp only [Y,ht]
      exact draw_mgf V θ hθ R hr hV v hv
    obtain ⟨ht,hs,_⟩ := walk_distribution_bounds uniformSeed Y R δ hr hδ hu hm
    simp only [Y,henergy,Fintype.card_fin,he] at ht hs
    refine ⟨ht,hs,?_⟩
    intro g
    have hi := walk_coordinate_moments uniformSeed Z R hr (draw_mgf V θ hθ R hr hV)
    rw [affine_identity Z (fun i => (hi i).1) (fun i => (hi i).2.1)]
    exact add_le_add_left hs _

end Atlas.Discrepancy.Walk
