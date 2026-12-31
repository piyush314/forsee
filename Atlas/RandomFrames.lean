import Atlas.Frames
import Atlas.NuclearProbability

/-! Haar–Stiefel targets obtained by selecting columns of a Haar matrix. -/
noncomputable section
namespace Atlas.Preconditioning
open Finset Matrix MeasureTheory Atlas.Nuclear
open scoped RealInnerProductSpace Matrix
variable {K I E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype K] [DecidableEq K]

def targetColumn (b : OrthonormalBasis K ℝ E) (W : Matrix K K ℝ) (i : K) :=
  ∑ j, W j i • b j

theorem target_frame (b : OrthonormalBasis K ℝ E) (W : Matrix K K ℝ) (h : W * Wᵀ = 1) :
    Orthonormal ℝ (targetColumn b W) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  unfold targetColumn
  rw [b.orthonormal.inner_sum]
  simpa only [Matrix.mul_apply,transpose_apply,one_apply,starRingEnd_apply,star_trivial] using
    congrArg (fun M : Matrix K K ℝ => M i j) (Matrix.mul_eq_one_comm.mp h)

theorem target_coordinate (b : OrthonormalBasis K ℝ E) (W : Matrix K K ℝ) (i j : K) :
    ⟪targetColumn b W i,b j⟫ = W j i := by
  simp [targetColumn,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp b.orthonormal]

def headVector (w : OrthonormalBasis K ℝ E) (s : Finset K) (z : E) (k : K) :=
  if k ∈ s then ⟪w k,z⟫ else 0

theorem head_vector_energy (w : OrthonormalBasis K ℝ E) (s : Finset K) (z : E) :
    (∑ k, headVector w s z k ^ 2) = ‖projected w s z‖^2 := by
  simp [headVector,projected_energy,ite_pow,← Finset.sum_filter]

theorem head_vector_map (w b : OrthonormalBasis K ℝ E) (s : Finset K) (z : E)
    (W : Matrix K K ℝ) (U : E ≃ₗᵢ[ℝ] E) (h : ∀ k ∈ s, U (w k) = targetColumn b W k)
    (j : K) : ⟪U (projected w s z),b j⟫ = (W *ᵥ headVector w s z) j := by
  simp only [projected,map_sum,sum_inner,map_smul,real_inner_smul_left,Matrix.mulVec,
    dotProduct,headVector,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun k hk => by rw [h k hk,target_coordinate,mul_comm]

variable [Nonempty K] [Fintype I] [Nonempty I] [MeasurableSpace Ω]

/-- Equation (26), in failure-event form. A single list of reflectors
simultaneously certifies all output coordinates. The Gram input is fixed. -/
theorem haar_transport (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Matrix K K ℝ) (hm : ∀ i j, Measurable (fun o => W o i j))
    (ho : ∀ o, W o * (W o)ᵀ = 1) (hl : LeftSymmetric μ W)
    (w b : OrthonormalBasis K ℝ E) (s : Finset K) (z : I → E) (ev : K → ℝ)
    (eig : ∀ k, (∑ i, ⟪w k,z i⟫ • z i) = ev k • w k)
    (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    let c := 2 * Real.log (2 * Fintype.card (I × K) / δ) / Fintype.card K
    μ.real {o | ¬ ∃ us : List E, us.length ≤ s.card ∧
      (∀ k ∈ s, reflections us (w k) = targetColumn b (W o) k) ∧
      (∀ i j, ⟪reflections us (projected w s (z i)), b j⟫^2 ≤ c*‖projected w s (z i)‖^2) ∧
      ∀ j : I → K, ∑ i, ⟪reflections us (z i), b (j i)⟫^2 ≤
        2*c*(∑ k ∈ s, ev k) + 2*(∑ k ∈ sᶜ, ev k)} ≤ δ := by
  intro c
  have tail := haar_family μ W hm ho hl (fun i => headVector w s (z i)) δ hδ h1
  apply le_trans _ tail
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro o h
  by_contra fail
  have orth := target_frame b (W o) (ho o)
  obtain ⟨us,hsize,f⟩ := align_frame w (targetColumn b (W o)) s w.orthonormal
    (fun i _ => orth.norm_eq_one i) (fun _ _ _ _ hne => orth.inner_eq_zero hne)
  have hhead (i : I) (j : K) :
      ⟪reflections us (projected w s (z i)), b j⟫^2 ≤ c*‖projected w s (z i)‖^2 := by
    rw [head_vector_map w b s _ _ _ f, ← head_vector_energy]
    exact le_of_not_gt fun bad => fail (Set.mem_iUnion.mpr ⟨(i,j),bad⟩)
  exact h ⟨us,hsize.le,f,hhead,fun j => transported_objective w s z ev eig _
    (fun i => b (j i)) (fun i => b.orthonormal.norm_eq_one _) c (fun i => hhead i (j i))⟩

end Atlas.Preconditioning
