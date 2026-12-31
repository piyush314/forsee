import Atlas.HWMatrix

/-! Independent integration of the pivot and induction over the remaining rows. -/
noncomputable section
namespace Atlas.Preconditioning.HW
open Finset Real MeasureTheory ProbabilityTheory
variable {Ω Z K : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Pointwise integration of the second variable under independence.
The upper bound also supplies the missing integrability of the joint function. -/
theorem integrate_independent (X : Ω → ℝ) (Y : Ω → Z)
    (mx : Measurable X) (my : Measurable Y) (ind : IndepFun Y X μ)
    (f : Z × ℝ → ℝ) (g : Z → ℝ) (mf : Measurable f) (mg : Measurable g)
    (nn : ∀ z, 0 ≤ f z)
    (bound : ∀ z, Integrable (fun w => f (z,X w)) μ ∧ (∫ w, f (z,X w) ∂μ) ≤ g z)
    (ig : Integrable (fun w => g (Y w)) μ) :
    Integrable (fun w => f (Y w,X w)) μ ∧
    (∫ w, f (Y w,X w) ∂μ) ≤ ∫ w, g (Y w) ∂μ := by
  have eq := (indepFun_iff_map_prod_eq_prod_map_map my.aemeasurable mx.aemeasurable).mp ind
  have iy : Integrable g (μ.map Y) := (integrable_map_measure
    mg.aestronglyMeasurable my.aemeasurable).mpr ig
  have sec (z : Z) : Measurable (fun x => f (z,x)) := mf.comp measurable_prodMk_left
  have it (z : Z) : Integrable (fun x => f (z,x)) (μ.map X) :=
    (integrable_map_measure (sec z).aestronglyMeasurable mx.aemeasurable).mpr (bound z).1
  have le (z : Z) : (∫ x, f (z,x) ∂μ.map X) ≤ g z := by
    rw [integral_map mx.aemeasurable (sec z).aestronglyMeasurable]
    exact (bound z).2
  have ii : Integrable (fun z => ∫ x, f (z,x) ∂μ.map X) (μ.map Y) := by
    apply iy.mono' mf.aestronglyMeasurable.integral_prod_right'
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x => nn (z,x)))]
      exact le z
  have joint : Integrable f ((μ.map Y).prod (μ.map X)) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall it,?_⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg (nn _)] using ii
  have mxy : Measurable (fun w => (Y w,X w)) := my.prodMk mx
  constructor
  · apply (integrable_map_measure mf.aestronglyMeasurable mxy.aemeasurable).mp
    rw [eq]
    exact joint
  · rw [← integral_map mxy.aemeasurable mf.aestronglyMeasurable,eq,integral_prod f joint,
      ← integral_map my.aemeasurable mg.aestronglyMeasurable]
    exact integral_mono ii iy le

variable [DecidableEq K]

/-- Embed the remaining coordinates into a common ambient space by zero extension. -/
def embed (s : Finset K) (x : s → ℝ) (i : K) := if hi : i ∈ s then x ⟨i,hi⟩ else 0

theorem embed_meas (s : Finset K) (i : K) : Measurable (fun z => embed s z i) := by
  by_cases h : i ∈ s
  · simp only [embed,dif_pos h]; exact measurable_pi_apply _
  · simp only [embed,dif_neg h];exact measurable_const

theorem embed_quad (s : Finset K) (A : K → K → ℝ) (x : K → ℝ) :
    quad s A (embed s (fun j => x j)) = quad s A x :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp [embed,hi,hj]

theorem embed_pair (s : Finset K) (v x : K → ℝ) :
    pair s v (embed s (fun j => x j)) = pair s v x :=
  sum_congr rfl fun i hi => by simp [embed,hi]

theorem raised_step {b : ℝ} (hb : 1 ≤ b) (X : K → Ω → ℝ)
    (inps : ∀ k, Input μ (X k) b) (ind : iIndepFun X μ)
    {s : Finset K} {k : K} (hk : k ∉ s) {A : K → K → ℝ} (hs : ∀ i j, A i j = A j i)
    (hn : 0 ≤ A k k) (hu : 4*b*A k k ≤ 1)
    (ii : Integrable (fun w => exp (quad s (raiseKernel A (A k) (charge b))
      (fun i => X i w))) μ) :
    Integrable (fun w => exp (quad (insert k s) A (fun i => X i w))) μ ∧
    (∫ w, exp (quad (insert k s) A (fun i => X i w)) ∂μ) ≤
      exp (A k k + charge b * A k k ^ 2) *
        ∫ w, exp (quad s (raiseKernel A (A k) (charge b)) (fun i => X i w)) ∂μ := by
  let Y := fun (w : Ω) (j : s) => X j w
  have mx (i : K) : Measurable (X i) := (inps i).meas
  have my : Measurable Y := measurable_pi_lambda _ fun i => mx _
  have hi : IndepFun Y (X k) μ :=
    (ind.indepFun_finset s {k} (disjoint_singleton_right.mpr hk) mx).comp
      measurable_id (measurable_pi_apply (⟨k,mem_singleton_self k⟩ : ↥({k} : Finset K)))
  let q := fun y => quad s A (embed s y)
  let v := fun y => pair s (A k) (embed s y)
  let u := A k k
  let C := charge b
  let D := exp (u + C * u ^ 2)
  let f : (s → ℝ) × ℝ → ℝ := fun p => exp (q p.1 + (u*p.2^2 + 2*v p.1*p.2))
  let g := fun y => D * exp (q y + C * v y ^ 2)
  have mq : Measurable q := Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (embed_meas s i)).mul (embed_meas s j)
  have mv : Measurable v := Finset.measurable_sum _ fun i _ => measurable_const.mul (embed_meas s i)
  have mf : Measurable f := by unfold f;fun_prop
  have mg : Measurable g := by unfold g;fun_prop
  have le (y : s → ℝ) : Integrable (fun w => f (y,X k w)) μ ∧
      (∫ w, f (y,X k w) ∂μ) ≤ g y := by
    have h := scalar_mgf μ (inps k) hb u (v y) hn hu
    simp only [f, exp_add (q y)]
    refine ⟨h.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le).trans_eq ?_
    unfold g D C
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have eg (w : Ω) : g (Y w) = D * exp (quad s (raiseKernel A (A k) (charge b)) (fun i => X i w)) := by
    unfold g q v C Y
    rw [quad_raise,embed_quad s A (fun i => X i w),embed_pair s (A k) (fun i => X i w)]
  have ef (w : Ω) : f (Y w, X k w) = exp (quad (insert k s) A (fun i => X i w)) := by
    simp only [f,q,v,Y,u,split_quad hk hs,embed_quad s A (fun i => X i w),embed_pair s (A k) (fun i => X i w)]
  have ig : Integrable (fun w => g (Y w)) μ := by simp_rw [eg]; exact ii.const_mul _
  have h := integrate_independent μ (X k) Y (mx k) my hi f g mf mg (fun z => (exp_pos _).le) le ig
  simp_rw [ef,eg,integral_const_mul] at h
  exact h

theorem quadratic_mgf {b r : ℝ} (hb : 1 ≤ b) (hr : 0 < r) (small : 4 * charge b * r = 1)
    (X : K → Ω → ℝ) (inps : ∀ k, Input μ (X k) b) (ind : iIndepFun X μ)
    (s : Finset K) (A : K → K → ℝ) (ha : Bounded s A r) :
    Integrable (fun w => exp (quad s A (fun i => X i w))) μ ∧
      (∫ w, exp (quad s A (fun i => X i w)) ∂μ) ≤ exp (diagSum s A + charge b*sqSum s A) := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [quad,diagSum,sqSum]
  | @insert k s hk ih =>
    have hp := pivot_diagonal hk ha
    have hc : 0 ≤ charge b := by unfold charge; positivity
    have hu : 4*b*A k k ≤ 1 := by
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (charge_ge b hb) (by norm_num : (0:ℝ) ≤ 4))
        hp.2 hp.1 (by positivity)).trans_eq small
    obtain ⟨ii,le⟩ := ih _ (pivot_update hk ha hc small)
    obtain ⟨ii',le'⟩ := raised_step μ hb X inps ind hk ha.symm hp.1 hu ii
    refine ⟨ii',le'.trans ((mul_le_mul_of_nonneg_left le (exp_pos _).le).trans ?_)⟩
    rw [← exp_add]
    exact exp_le_exp.mpr (pivot_budget hk ha hc hr small)
end Atlas.Preconditioning.HW
