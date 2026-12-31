import Atlas.RoundingExtensions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Appendix B.1. A volumetric half-net and sub-Gaussian moment transfer -/

open MeasureTheory ProbabilityTheory
open Finset
noncomputable section
namespace Atlas.Discrepancy
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

theorem exp_pair_lower (x : ℝ) : 2 + x^2 ≤ Real.exp x + Real.exp (-x) := by
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum (range 2) (fun i _ => by
    rw [pow_mul]
    positivity)
  rw [← Real.cosh_eq_tsum, Real.cosh_eq] at h
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith

/-- The MGF upper bound forces zero mean and controls the second moment.
The paired exponential estimate avoids differentiating twice under the integral. -/
theorem walk_mgf_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (h : HasSubgaussianMGF X 40 μ) :
    MemLp X 2 μ ∧ (∫ ω, X ω ∂μ) = 0 ∧ (∫ ω, X ω ^ 2 ∂μ) ≤ 40 := by
  have hi : (0:ℝ) ∈ interior (integrableExpSet X μ) := by
    have he : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall h.integrable_exp_mul
    rw [he,interior_univ]
    exact Set.mem_univ _
  have h2 : MemLp X 2 μ := by simpa using memLp_of_mem_interior_integrableExpSet hi 2
  have hb (t : ℝ) : mgf X μ t ≤ Real.exp (40*t^2/2) := by simpa using h.mgf_le t
  refine ⟨h2,?_,?_⟩
  · have hm : IsLocalMin (fun t => Real.exp (40*t^2/2) - mgf X μ t) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      simpa [mgf] using sub_nonneg.mpr (hb t)
    have hd : HasDerivAt (fun t : ℝ => Real.exp (40*t^2/2)) 0 0 := by
      convert ((((hasDerivAt_id' (0:ℝ)).pow 2).const_mul 40).div_const 2).exp using 1
      norm_num
    simpa using hm.hasDerivAt_eq_zero (hd.sub (hasDerivAt_mgf hi))
  · let S := ∫ ω, X ω ^ 2 ∂μ
    have hpair (t : ℝ) : 2 + t^2*S ≤ 2*Real.exp (40*t^2/2) := by
      have hm : (∫ ω, 2+t^2*X ω^2 ∂μ) ≤
          ∫ ω, Real.exp (t*X ω) + Real.exp (-t*X ω) ∂μ := by
        apply integral_mono ((integrable_const _).add (h2.integrable_sq.const_mul _))
          ((h.integrable_exp_mul t).add (h.integrable_exp_mul (-t)))
        intro ω
        simpa [mul_pow,neg_mul] using exp_pair_lower (t*X ω)
      rw [integral_add (integrable_const _) (h2.integrable_sq.const_mul _),
        integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,
        integral_add (h.integrable_exp_mul t) (h.integrable_exp_mul (-t))] at hm
      have hneg := hb (-t)
      rw [neg_sq] at hneg
      rw [two_mul]
      exact hm.trans (add_le_add (hb t) hneg)
    by_contra! he
    change 40 < S at he
    have hs : 0 < S := by linarith
    let t := Real.sqrt ((S-40)/(40*S))
    have hp : 0 < (S-40)/(40*S) := div_pos (by linarith) (by positivity)
    have ht : t^2 = (S-40)/(40*S) := Real.sq_sqrt hp.le
    have ha : 40*S*t^2 = S-40 := by rw [ht]; field_simp
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(40*t^2/2)))
      (show 0 ≤ 2+t^2*S by positivity)
    have hn := mul_le_mul_of_nonneg_right (hpair t) (Real.exp_pos (-(40*t^2/2))).le
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hn
    have hk := congrArg (fun z : ℝ => z*t^2) ha
    have hpos := mul_pos (sub_pos.mpr he) (show 0 < t^2 by rw [ht]; exact hp)
    dsimp only at hk
    nlinarith only [hk,hm.trans hn,hpos]

open Metric

/-- Pairwise separation is strict, so the closed quarter-balls are disjoint. -/
def PackedSphere (s : Finset (EuclideanSpace ℝ I)) : Prop :=
  (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/2 < dist x y

/-- Compare the disjoint quarter-balls with one ball of radius 5/4. -/
theorem sphere_packing_card (s : Finset (EuclideanSpace ℝ I)) (hs : PackedSphere s) :
    s.card ≤ 5 ^ Fintype.card I := by
  let μ : Measure (EuclideanSpace ℝ I) := volume
  let b := fun x : EuclideanSpace ℝ I => closedBall x (1/4)
  have hd : (s : Set (EuclideanSpace ℝ I)).PairwiseDisjoint b := by
    intro x hx y hy hn
    apply closedBall_disjoint_closedBall
    linarith [hs.2 x hx y hy hn]
  have hsub : (⋃ x ∈ s, b x) ⊆ closedBall 0 (5/4) := by
    intro y hy
    obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.mp hy
    have he : dist x 0 = 1 := (dist_zero_right x).trans (hs.1 x hx)
    have hh : dist y x ≤ 1/4 := mem_closedBall.mp hyx
    exact mem_closedBall.mpr (by linarith [dist_triangle y x 0])
  have hvol := measureReal_mono (μ := μ) hsub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne),
    μ.addHaar_real_closedBall _ (by norm_num : (0:ℝ) ≤ 5/4)] at hvol
  have hsml (x) : μ.real (b x) = (1/4 : ℝ)^Fintype.card I * μ.real (ball 0 1) := by
    rw [show b x = closedBall x (1/4) from rfl,μ.addHaar_real_closedBall _ (by norm_num),
      finrank_euclideanSpace]
  simp only [hsml, sum_const,nsmul_eq_mul,finrank_euclideanSpace] at hvol
  have hp : 0 < μ.real (ball 0 1) := ENNReal.toReal_pos
    (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hv : (5/4 : ℝ)^Fintype.card I = (5:ℝ)^Fintype.card I * (1/4 : ℝ)^Fintype.card I := by
    rw [← mul_pow]
    norm_num
  rw [hv,mul_assoc] at hvol
  have hc := le_of_mul_le_mul_right hvol (by positivity)
  exact_mod_cast hc

/-- If no finite packing covers the sphere, one can add a new point to
every packing and eventually violate the volume bound. -/
theorem maximal_packing (I : Type*) [Fintype I] :
    ∃ s : Finset (EuclideanSpace ℝ I), PackedSphere s ∧
      ∀ x : EuclideanSpace ℝ I, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/2 := by
  classical
  by_contra! hn
  have hg (n : ℕ) : ∃ s : Finset (EuclideanSpace ℝ I), PackedSphere s ∧ s.card = n := by
    induction n with
    | zero => exact ⟨∅,by simp [PackedSphere]⟩
    | succ n ih =>
      obtain ⟨s,hs,hc⟩ := ih
      obtain ⟨x,hx,hfar⟩ := hn s hs
      have hx' : x ∉ s := fun h => by have hh := hfar x h; norm_num at hh
      refine ⟨insert x s,⟨?_,?_⟩,by rw [card_insert_of_not_mem hx',hc]⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl|h
        · exact hx
        · exact hs.1 _ h
      · intro y hy z hz hne
        rcases mem_insert.mp hy with rfl|h
        · rcases mem_insert.mp hz with rfl|k
          · exact False.elim (hne rfl)
          · exact hfar _ k
        · rcases mem_insert.mp hz with rfl|k
          · rw [dist_comm]; exact hfar _ h
          · exact hs.2 _ h _ k hne
  obtain ⟨s,hs,hc⟩ := hg (5 ^ Fintype.card I + 1)
  have hle := sphere_packing_card s hs
  omega

/-- A net in the same coordinate representation as the walk estimate. -/
theorem half_net_exists (I : Type*) [Fintype I] :
    ∃ s : Finset (EuclideanSpace ℝ I),
      s.card ≤ 5 ^ Fintype.card I ∧
      (∀ j : s, energy (fun i => j.val i) = 1) ∧
      HalfNet (fun (j : s) i => j.val i) := by
  obtain ⟨s,hs,hcover⟩ := maximal_packing I
  refine ⟨s,sphere_packing_card s hs,?_,?_⟩
  · intro j
    have h := hs.1 j.val j.property
    rw [EuclideanSpace.norm_eq] at h
    simp only [Real.norm_eq_abs,sq_abs] at h
    change Real.sqrt (energy (fun i => j.val i)) = 1 at h
    rw [← Real.sq_sqrt (energy_nonneg _),h,one_pow]
  · intro x hx
    let z : EuclideanSpace ℝ I := (WithLp.equiv 2 _).symm x
    have hz : ‖z‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs,sq_abs]
      change Real.sqrt (energy x) = 1
      rw [hx,Real.sqrt_one]
    obtain ⟨y,hy,hd⟩ := hcover z hz
    refine ⟨⟨y,hy⟩,?_⟩
    rw [EuclideanSpace.dist_eq,Real.sqrt_le_iff] at hd
    simp only [Real.dist_eq,sq_abs] at hd
    change energy (fun i => x i - y i) ≤ 1/4
    exact hd.2.trans (by norm_num)

section Transfer
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Transfer the normalized MGF inequality in every direction to the exact
coordinate moment bounds. The normalization includes the signed-bit factor 2. -/
theorem walk_coordinate_moments (Z : Ω → I → ℝ) (R : ℝ) (hR : 0 < R)
    (hwalk : ∀ u : I → ℝ, energy u = 1 →
      HasSubgaussianMGF (fun ω => 2 * dot (Z ω) u / R) 40 μ) (i : I) :
    MemLp (fun ω => Z ω i) 2 μ ∧ (∫ ω, Z ω i ∂μ) = 0 ∧
      (∫ ω, Z ω i^2 ∂μ) ≤ 10 * R^2 := by
  classical
  let u := fun k => if k = i then (1:ℝ) else 0
  have hE : energy u = 1 := by simp [energy,u,ite_pow]
  let X := fun ω => 2 * dot (Z ω) u / R
  obtain ⟨hX,hm,hs⟩ := walk_mgf_moments μ X (hwalk u hE)
  have he : (fun ω => Z ω i) = fun ω => (R/2)*X ω := by
    funext ω
    simp [X,dot,u]
    field_simp
    ring
  have he2 : (fun ω => Z ω i ^ 2) = fun ω => (R/2)^2 * X ω ^ 2 := by
    funext ω
    rw [← mul_pow]
    exact congrArg (fun x : ℝ => x^2) (congrFun he ω)
  rw [he,he2,integral_const_mul,integral_const_mul,hm,mul_zero]
  refine ⟨hX.const_mul _,rfl,?_⟩
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by ring)

/-- Equations (20) and (21), plus affine loss, derived from directional MGFs.
The net, its size and all coordinate moments are established above. -/
theorem walk_distribution_bounds (Z : Ω → I → ℝ) (R δ : ℝ)
    (hR : 0 < R) (hδ : 0 < δ) (hu : δ < 1)
    (hwalk : ∀ u : I → ℝ, energy u = 1 →
      HasSubgaussianMGF (fun ω => 2 * dot (Z ω) u / R) 40 μ) :
    (1 - δ ≤ μ.real {ω | Real.sqrt (energy (Z ω)) ≤
      2 * Real.sqrt 20 * R * Real.sqrt ((Fintype.card I : ℝ)*Real.log 5 + Real.log (2/δ))}) ∧
    (∫ ω, energy (Z ω) ∂μ) ≤ 10*R^2*(Fintype.card I : ℝ) ∧
    ∀ g : I → ℝ, (∫ ω, energy (fun i => Z ω i + g i) ∂μ) ≤
      energy g + 10*R^2*(Fintype.card I : ℝ) := by
  obtain ⟨s,hc,hunit,hnet⟩ := half_net_exists I
  have hm := walk_coordinate_moments μ Z R hR hwalk
  have ha (g : I → ℝ) := walk_affine_bound μ Z g R (fun i => (hm i).1)
    (fun i => (hm i).2.1) (fun i => (hm i).2.2)
  refine ⟨walk_net_tail μ Z _ hnet (by simpa using hc) R δ hR hδ hu
    (fun j => hwalk _ (hunit j)), ?_, ha⟩
  simpa [energy] using ha 0

variable {K : Type*} [Fintype K]

/-- The exact imported mathematical hypothesis of Appendix B.1, in orthonormal
row-span coordinates. This is a proposition parameterized by the probability
space and the two finite dimensions. -/
def SignedWalk (K I : Type*) [Fintype K] [Fintype I] : Prop :=
  ∀ (W : K → I → ℝ) (t : K → ℝ), (∀ k, energy (W k) ≤ 1) →
    (∀ k, -1 ≤ t k ∧ t k ≤ 1) →
    ∃ b : Ω → K → ℝ, (∀ ω k, b ω k = -1 ∨ b ω k = 1) ∧
      ∀ u, energy u = 1 →
        HasSubgaussianMGF (fun ω => dot (imageVec W (fun k => b ω k - t k)) u) 40 μ

theorem signed_to_binary (V : K → I → ℝ) (θ b : K → ℝ) (R : ℝ) (u : I → ℝ) :
    2 * dot (imageVec V (fun k => (b k + 1)/2 - θ k)) u / R =
      dot (imageVec (fun k i => V k i / R) (fun k => b k - (2*θ k - 1))) u := by
  unfold dot imageVec
  simp only [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- Corollary A.1 from the signed-walk theorem cited by the paper, including
the zero-radius case. The output coordinates are an orthonormal basis of the
row span, so their count is the dimension used in both estimates. -/
theorem fractional_walk (hw : SignedWalk μ K I) (V : K → I → ℝ)
    (θ : K → ℝ) (hθ : Box θ) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hu : δ < 1)
    (hV : ∀ k, energy (V k) ≤ R^2) :
    ∃ χ : Ω → K → ℝ, (∀ ω, Binary (χ ω)) ∧
      let Z := fun ω => imageVec V (fun k => χ ω k - θ k)
      (1 - δ ≤ μ.real {ω | Real.sqrt (energy (Z ω)) ≤
        2 * Real.sqrt 20 * R * Real.sqrt ((Fintype.card I : ℝ)*Real.log 5 + Real.log (2/δ))}) ∧
      (∫ ω, energy (Z ω) ∂μ) ≤ 10*R^2*(Fintype.card I : ℝ) ∧
      ∀ g : I → ℝ, (∫ ω, energy (fun i => Z ω i + g i) ∂μ) ≤
        energy g + 10*R^2*(Fintype.card I : ℝ) := by
  rcases hR.eq_or_lt with hzero | hR
  · subst R
    have hz (k : K) (i : I) : V k i = 0 := by
      have hh : V k i ^ 2 ≤ energy (V k) :=
        single_le_sum (fun j _ => sq_nonneg (V k j)) (mem_univ i)
      nlinarith [hV k]
    refine ⟨fun _ _ => 0,fun _ _ => Or.inl rfl,?_⟩
    simp [energy,imageVec,hz,measureReal_univ_eq_one]
    exact hδ.le
  · let W := fun k i => V k i / R
    let t := fun k => 2*θ k-1
    have hW (k : K) : energy (W k) ≤ 1 := by
      unfold energy W
      simp only [div_pow, ← Finset.sum_div]
      exact (div_le_one (pow_pos hR 2)).mpr (hV k)
    have ht (k : K) : -1 ≤ t k ∧ t k ≤ 1 := by
      unfold t
      constructor <;> linarith [(hθ k).1,(hθ k).2]
    obtain ⟨b,hb,hm⟩ := hw W t hW ht
    refine ⟨fun ω k => (b ω k + 1)/2,?_,?_⟩
    · intro ω k
      rcases hb ω k with h|h <;> norm_num [h]
    · apply walk_distribution_bounds μ _ R δ hR hδ hu
      intro u hu
      simp_rw [signed_to_binary]
      exact hm u hu

end Transfer

variable {K : Type*} [Fintype K]

theorem tuple_energy (x : EuclideanSpace ℝ I) :
    energy ((WithLp.linearEquiv 2 ℝ (I → ℝ)) x) = ‖x‖^2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg (x i)))]
  rfl

/-- Replace the ambient output by orthonormal coordinates on the row span,
preserving every real linear combination and every row norm. -/
theorem walk_rank_coordinates (V : Matrix K I ℝ) :
    ∃ (r : ℕ) (W : K → Fin r → ℝ), r = V.rank ∧
    (∀ k, energy (W k) = energy (V k)) ∧
    ∀ z, energy (imageVec W z) = energy (imageVec V z) := by
  let e : EuclideanSpace ℝ I ≃ₗ[ℝ] (I → ℝ) := WithLp.linearEquiv 2 ℝ _
  let S := Submodule.span ℝ (Set.range V.row)
  let L := Submodule.map e.symm.toLinearMap S
  let x : K → L := fun k => ⟨e.symm (V k),⟨V k,Submodule.subset_span ⟨k,rfl⟩,rfl⟩⟩
  let r := Module.finrank ℝ L
  let B := (stdOrthonormalBasis ℝ L).repr
  let F : EuclideanSpace ℝ (Fin r) ≃ₗ[ℝ] (Fin r → ℝ) := WithLp.linearEquiv 2 ℝ _
  let W := fun k => F (B (x k))
  have hid (y : L) : energy (F (B y)) = energy (e y.val) := by
    unfold F e
    rw [tuple_energy, tuple_energy, B.norm_map, Submodule.norm_coe]
  have hx (k : K) : e (x k).val = V k := e.apply_symm_apply _
  refine ⟨r,W,?_,?_,?_⟩
  · rw [Matrix.rank_eq_finrank_span_row]
    exact e.symm.finrank_map_eq S
  · intro k
    simpa only [hx] using hid (x k)
  · intro z
    have hleft : F (B (∑ k, z k • x k)) = imageVec W z := by
      rw [map_sum,map_sum]
      funext j
      simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,imageVec,W]
    have hright : e ((∑ k, z k • x k : L).val) = imageVec V z := by
      rw [Submodule.coe_sum,map_sum]
      funext j
      simp only [Finset.sum_apply,Submodule.coe_smul_of_tower,map_smul,hx,
        Pi.smul_apply,smul_eq_mul,imageVec]
    rw [← hleft,← hright,hid]

/-- The probability and moment estimates in the ambient output, with the
ordinary matrix rank in both constants. -/
theorem matrix_walk_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hw : ∀ r : ℕ, SignedWalk μ K (Fin r)) (V : Matrix K I ℝ)
    (θ : K → ℝ) (hθ : Box θ) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hu : δ < 1)
    (hV : ∀ k, energy (V k) ≤ R^2) :
    ∃ χ : Ω → K → ℝ, (∀ ω, Binary (χ ω)) ∧
      let Z := fun ω => imageVec V (fun k => χ ω k - θ k)
      (1 - δ ≤ μ.real {ω | Real.sqrt (energy (Z ω)) ≤
        2 * Real.sqrt 20 * R * Real.sqrt ((V.rank : ℝ)*Real.log 5 + Real.log (2/δ))}) ∧
      (∫ ω, energy (Z ω) ∂μ) ≤ 10*R^2*(V.rank : ℝ) := by
  obtain ⟨r,W,hr,hrow,he⟩ := walk_rank_coordinates V
  obtain ⟨χ,hχ,ht,hm,_⟩ := fractional_walk μ (hw r) W θ hθ R δ hR hδ hu
    (fun k => (hrow k).le.trans (hV k))
  simp only [he, Fintype.card_fin,hr] at ht hm
  exact ⟨χ,hχ,ht,hm⟩

end Atlas.Discrepancy
