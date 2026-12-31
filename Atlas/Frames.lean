import Atlas.Preconditioning
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Frame alignment and the weighted Gram budget of Section 7. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset Submodule
open scoped RealInnerProductSpace
variable {K I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply the tail first. A zero normal represents the identity. -/
def reflections : List E → E ≃ₗᵢ[ℝ] E
  | [] => LinearIsometryEquiv.refl ℝ E
  | u :: us => (reflections us).trans ((span ℝ {u})ᗮ.reflection)

/-- One reflection per frame element suffices. The previous targets are fixed
because they are orthogonal to the next difference vector. -/
theorem align_frame (w q : K → E) (s : Finset K) (hw : Orthonormal ℝ w)
    (hq : ∀ i ∈ s, ‖q i‖ = 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪q i,q j⟫ = 0) :
    ∃ us : List E, us.length = s.card ∧ ∀ i ∈ s, reflections us (w i) = q i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i s hi ih =>
    have sub := subset_insert i s
    have mem := mem_insert_self i s
    obtain ⟨us,hl,hfix⟩ := ih (fun j hj => hq j (sub hj))
      (fun j hj k hk => hp j (sub hj) k (sub hk))
    let U := reflections us
    refine ⟨(U (w i) - q i)::us, by simp [hl,hi], ?_⟩
    intro j hj
    change (span ℝ {U (w i)-q i})ᗮ.reflection (U (w j)) = q j
    rcases mem_insert.mp hj with rfl|hj
    · exact reflection_sub (by rw [U.norm_map,hw.norm_eq_one,hq _ mem])
    have e : U (w j) = q j := hfix _ hj
    rw [← e]
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_left, U.inner_map_map]
    have hn : i ≠ j := by rintro rfl; contradiction
    rw [hw.inner_eq_zero hn,e,hp _ mem _ (sub hj) hn,sub_self]

variable [Fintype K] [Fintype I]
def projected (w : OrthonormalBasis K ℝ E) (s : Finset K) (z : E) :=
  ∑ k ∈ s, ⟪w k,z⟫ • w k

theorem projected_energy (w : OrthonormalBasis K ℝ E) (s : Finset K) (z : E) :
    ‖projected w s z‖^2 = ∑ k ∈ s, ⟪w k,z⟫^2 := by
  unfold projected
  rw [← real_inner_self_eq_norm_sq,w.orthonormal.inner_sum]
  simp [sq]

theorem head_complement [DecidableEq K] (w : OrthonormalBasis K ℝ E) (s : Finset K) (z : E) :
    projected w s z + projected w sᶜ z = z := by
  unfold projected
  rw [sum_add_sum_compl]
  simpa only [OrthonormalBasis.repr_apply_apply] using w.sum_repr z

/-- z enumerates the rows and the square-root-weighted transposed columns.
The eigen-equation is for the sum of their rank-one Gram operators. -/
theorem spectral_sum (w : OrthonormalBasis K ℝ E) (z : I → E) (ev : K → ℝ)
    (eig : ∀ k, (∑ i, ⟪w k,z i⟫ • z i) = ev k • w k) (s : Finset K) :
    ∑ i, ‖projected w s (z i)‖^2 = ∑ k ∈ s, ev k := by
  simp_rw [projected_energy]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have e := congrArg (fun v => ⟪w k,v⟫) (eig k)
  simpa only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq,
    w.orthonormal.norm_eq_one, one_pow, mul_one,sq] using e

theorem transported_head (w : OrthonormalBasis K ℝ E) (q : K → E)
    (s : Finset K) (z e : E) (U : E ≃ₗᵢ[ℝ] E)
    (map : ∀ k ∈ s, U (w k) = q k)
    (flat : ∀ k ∈ s, ⟪q k,e⟫^2 = 1/(Fintype.card K : ℝ)) :
    ⟪U (projected w s z),e⟫^2 ≤ (s.card:ℝ)/Fintype.card K * ‖projected w s z‖^2 := by
  rw [projected_energy,projected,map_sum,sum_inner]
  have r : ∑ k ∈ s, ⟪U (⟪w k,z⟫ • w k),e⟫ = ∑ k ∈ s, ⟪w k,z⟫ * ⟪q k,e⟫ := by
    exact sum_congr rfl fun k hk => by rw [map_smul, real_inner_smul_left,map k hk]
  have f : (∑ k ∈ s, ⟪q k,e⟫^2) = (s.card:ℝ)/Fintype.card K := by
    rw [sum_congr rfl flat,sum_const,nsmul_eq_mul]
    ring
  rw [r,mul_comm,← f]
  exact sum_mul_sq_le_sq_mul_sq s _ _

theorem transported_objective [DecidableEq K] (w : OrthonormalBasis K ℝ E)
    (s : Finset K) (z : I → E) (ev : K → ℝ)
    (eig : ∀ k, (∑ i, ⟪w k,z i⟫ • z i) = ev k • w k)
    (U : E ≃ₗᵢ[ℝ] E) (e : I → E) (he : ∀ i, ‖e i‖ = 1) (c : ℝ)
    (head : ∀ i, ⟪U (projected w s (z i)),e i⟫^2 ≤ c * ‖projected w s (z i)‖^2) :
    ∑ i, ⟪U (z i),e i⟫^2 ≤ 2*c*(∑ k ∈ s, ev k) + 2*(∑ k ∈ sᶜ, ev k) := by
  rw [← spectral_sum w z ev eig,← spectral_sum w z ev eig, mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht : ⟪U (projected w sᶜ (z i)), e i⟫^2 ≤ ‖projected w sᶜ (z i)‖^2 := by
    apply sq_le_sq.mpr
    simpa [he] using abs_real_inner_le_norm (U (projected w sᶜ (z i))) (e i)
  have e' : ⟪U (z i), e i⟫ = ⟪U (projected w s (z i)), e i⟫ + ⟪U (projected w sᶜ (z i)), e i⟫ := by
    rw [← inner_add_left, ← map_add, head_complement]
  rw [e']
  nlinarith only [ht,head i,sq_nonneg (⟪U (projected w s (z i)),e i⟫ - ⟪U (projected w sᶜ (z i)),e i⟫)]

/-- Corollary 7.2. Choose for each i its maximizing output coordinate.
The same list of normals works for every such choice. -/
theorem hadamard_transport [DecidableEq K] (w : OrthonormalBasis K ℝ E)
    (s : Finset K) (z : I → E) (ev : K → ℝ)
    (eig : ∀ k, (∑ i, ⟪w k,z i⟫ • z i) = ev k • w k)
    (q : K → E) (hq : ∀ i ∈ s, ‖q i‖ = 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪q i,q j⟫ = 0)
    (b : OrthonormalBasis K ℝ E) (flat : ∀ k ∈ s, ∀ j, ⟪q k,b j⟫^2 = 1/(Fintype.card K : ℝ)) :
    ∃ us : List E, us.length ≤ 2 * s.card ∧ (∀ k ∈ s, reflections us (w k) = q k) ∧
      ∀ j : I → K, ∑ i, ⟪reflections us (z i), b (j i)⟫^2 ≤
        2*((s.card:ℝ)/Fintype.card K)*(∑ k ∈ s, ev k) + 2*(∑ k ∈ sᶜ, ev k) := by
  obtain ⟨us,hl,f⟩ := align_frame w q s w.orthonormal hq hp
  exact ⟨us,by omega,f,fun j => transported_objective w s z ev eig _ (fun i => b (j i))
    (fun i => b.orthonormal.norm_eq_one _) _ (fun i => transported_head w q s _ _ _ f
      (fun k hk => flat k hk (j i)))⟩

end Atlas.Preconditioning
