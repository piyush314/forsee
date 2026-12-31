import Atlas.Ranges
import Atlas.Moments
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Basic

/-! # Appendix C. Output-axis scaling and independent Pareto ranges. -/

noncomputable section
namespace Atlas.Preconditioning
open Finset Filter MeasureTheory ProbabilityTheory

section Output
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- B is stored with output index first. Inputs r and s are squared ranges. -/
def scaleLeading (A : I → K → ℝ) (B : J → K → ℝ) (c : ℝ) (r : I → ℝ) (s : J → ℝ) :=
  ∑ i, ∑ j, ∑ k, (c * r i * B j k ^ 2 + c * s j * A i k ^ 2)

def totalEnergy (A : I → K → ℝ) := ∑ i, ∑ k, A i k ^ 2

theorem vector_formula (A : I → K → ℝ) (B : J → K → ℝ) (c : ℝ) (r : I → ℝ) (s : J → ℝ) :
    scaleLeading A B c r s =
      c * (totalEnergy B * (∑ i, r i) + totalEnergy A * (∑ j, s j)) := by
  unfold scaleLeading totalEnergy
  simp only [sum_add_distrib]
  rw [mul_add]
  congr 1
  · simp_rw [← mul_sum]
    rw [← sum_mul, ← mul_sum]
    ring
  · rw [sum_comm]
    simp_rw [← mul_sum]
    rw [← sum_mul, ← mul_sum]
    ring

variable [Nonempty I] [Nonempty J] [Nonempty K]

def peakRange (r : I → ℝ) : ℝ := univ.sup' univ_nonempty r

theorem global_formula (A : I → K → ℝ) (B : J → K → ℝ) (c : ℝ) :
    scaleLeading A B c (fun _ => peakRange (tightRange A)) (fun _ => peakRange (tightRange B)) =
      c * (Fintype.card I * peakRange (tightRange A) * totalEnergy B +
           Fintype.card J * peakRange (tightRange B) * totalEnergy A) := by
  rw [vector_formula,sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem scaling_order (A : I → K → ℝ) (B : J → K → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    scaleLeading A B c (tightRange A) (tightRange B) ≤
      scaleLeading A B c (fun _ => peakRange (tightRange A)) (fun _ => peakRange (tightRange B)) := by
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro k _
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_sup' (tightRange A) hi) hc)
      (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_sup' (tightRange B) hj) hc)
      (sq_nonneg _))

theorem improvement_bound (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : 0 < ∑ i, r i) :
    1 ≤ Fintype.card I * peakRange r / (∑ i, r i) ∧
    Fintype.card I * peakRange r / (∑ i, r i) ≤ (Fintype.card I : ℝ) := by
  constructor
  · rw [le_div_iff₀ hs,one_mul]
    have h : ∑ i, r i ≤ ∑ _ : I, peakRange r :=
      sum_le_sum fun i hi => le_sup' r hi
    simpa using h
  · rw [div_le_iff₀ hs]
    exact mul_le_mul_of_nonneg_left (sup'_le _ _ (fun i hi =>
      single_le_sum (f := r) (fun j _ => hr j) hi)) (by positivity)

variable [Fintype L] [DecidableEq L]

/-- A block assignment represented by its row-to-block function. -/
theorem block_formula (r : I → ℝ) (b : I → L)
    (h : ∀ l, (univ.filter (fun i => b i = l)).Nonempty) (P : ℝ) (hp : 0 ≤ P) :
    let S := fun l => univ.filter (fun i => b i = l)
    let R := fun l => (S l).sup' (h l) r
    P * (∑ i, R (b i)) = P * (∑ l, (S l).card * R l) ∧
    P * (∑ i, r i) ≤ P * (∑ i, R (b i)) ∧
    P * (∑ i, R (b i)) ≤ P * (Fintype.card I * peakRange r) := by
  intro S R
  refine ⟨?_,mul_le_mul_of_nonneg_left ?_ hp,mul_le_mul_of_nonneg_left ?_ hp⟩
  · rw [← sum_fiberwise univ b (fun i => R (b i))]
    congr 1
    apply sum_congr rfl
    intro l _
    change ∑ i ∈ S l, R (b i) = _
    rw [sum_congr rfl (g := fun _ => R l) (fun i hi => congrArg R (mem_filter.mp hi).2),
      sum_const,nsmul_eq_mul]
  · exact sum_le_sum fun i _ => le_sup' r (show i ∈ S (b i) by simp [S])
  · have a : (∑ i, R (b i)) ≤ ∑ _ : I, peakRange r :=
      sum_le_sum fun i _ => sup'_le _ _ (fun j _ => le_sup' r (mem_univ j))
    simpa using a

end Output

/-- The Gaussian expression in Appendix C is an extreme-value proxy. -/
theorem gaussian_proxy (σ m K : ℝ) (hs : σ ≠ 0) :
    2 * σ^2 * Real.log (2*m*K) / (2 * σ^2 * Real.log (2*K)) =
      Real.log (2*m*K) / Real.log (2*K) :=
  mul_div_mul_left _ _ (by positivity)

section Pareto

def risingProduct (s : ℝ) (m : ℕ) := ∏ j ∈ range m, (s + j)

theorem rising_pos {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 < risingProduct s m :=
  prod_pos (fun _ _ => by positivity)

theorem rising_step (s : ℝ) (m : ℕ) :
    risingProduct s (m+1) = risingProduct s m * (s + m) ∧
    risingProduct s (m+1) = risingProduct (s+1) m * s := by
  unfold risingProduct
  refine ⟨prod_range_succ _ m,?_⟩
  rw [prod_range_succ',Nat.cast_zero,add_zero]
  simp only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℝ)]

/-- An auxiliary tail integral, evaluated recursively by multiplying
the integrand by one further CDF factor. -/
def tailKernel (q s : ℝ) (m : ℕ) (x : ℝ) := x ^ (-1 - q*s) * (1 - x ^ (-q))^m

theorem tail_kernel_integral {q : ℝ} (hq : 0 < q) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (tailKernel q s m) (Set.Ioi 1) ∧
    (∫ x in Set.Ioi (1:ℝ), tailKernel q s m x) =
      (m.factorial:ℝ) / (q * risingProduct s (m+1)) := by
  induction m generalizing s with
  | zero =>
    have h : -1 - q*s < -1 := by linarith [mul_pos hq hs]
    unfold tailKernel
    simp only [pow_zero,mul_one]
    refine ⟨integrableOn_Ioi_rpow_of_lt h zero_lt_one,?_⟩
    rw [integral_Ioi_rpow_of_lt h zero_lt_one,Real.one_rpow]
    simp only [risingProduct,prod_range_one,Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one]
    ring_nf
    simp
  | succ m ih =>
    obtain ⟨i,e⟩ := ih hs
    obtain ⟨j,f⟩ := ih (show 0 < s+1 by linarith)
    have h : Set.EqOn (fun x => tailKernel q s m x - tailKernel q (s+1) m x)
        (tailKernel q s (m+1)) (Set.Ioi 1) := by
      intro x hx
      have xp : 0 < x := lt_trans zero_lt_one hx
      dsimp only [tailKernel]
      rw [show -1 - q*(s+1) = (-1 - q*s) + (-q) by ring,Real.rpow_add xp,pow_succ]
      ring
    have it : IntegrableOn (fun x => tailKernel q s m x - tailKernel q (s+1) m x)
        (Set.Ioi 1) := Integrable.sub i j
    refine ⟨it.congr_fun h measurableSet_Ioi,?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi h, integral_sub i j, e, f,
      Nat.factorial_succ,Nat.cast_mul]
    have p := rising_pos hs (m+1+1)
    have a := (rising_step s (m+1)).1
    have b := (rising_step s (m+1)).2
    have u := rising_pos hs (m+1)
    have v := rising_pos (show 0 < s+1 by linarith) (m+1)
    rw [show risingProduct s (m+1) = risingProduct s (m+1+1) / (s + ((m+1:ℕ):ℝ)) from
        by rw [a, mul_div_cancel_right₀ _ (by positivity)],
      show risingProduct (s+1) (m+1) = risingProduct s (m+1+1) / s from
        by rw [b, mul_div_cancel_right₀ _ hs.ne']]
    field_simp
    ring

/-- q = ξ/2 is the tail index of the squared ranges. -/
def maxTail (q : ℝ) (m : ℕ) (x : ℝ) : ℝ := 1 - (1 - x ^ (-q))^m

def maxMoment (q : ℝ) (m : ℕ) : ℝ := (m.factorial:ℝ) / risingProduct (1 - 1/q) m

theorem max_tail_integral {q : ℝ} (hq : 1 < q) (m : ℕ) :
    IntegrableOn (maxTail q m) (Set.Ioi 1) ∧
    1 + (∫ x in Set.Ioi (1:ℝ), maxTail q m x) = maxMoment q m := by
  have qp : 0 < q := by linarith
  let s := 1 - 1 / q
  have sp : 0 < s := sub_pos.mpr ((div_lt_iff₀ qp).mpr (by linarith))
  induction m with
  | zero =>
    have ez : maxTail q 0 = fun _ => 0 := by ext x; simp [maxTail]
    simp [ez,maxMoment,risingProduct]
  | succ m ih =>
    obtain ⟨ki,ke⟩ := tail_kernel_integral qp m sp
    have e : maxTail q (m+1) = fun x => maxTail q m x + tailKernel q s m x := by
      ext x
      simp only [maxTail,tailKernel]
      have a : -1-q*s = -q := by unfold s; field_simp; ring
      rw [a,pow_succ]
      ring
    rw [e]
    refine ⟨Integrable.add ih.1 ki,?_⟩
    rw [integral_add ih.1 ki, ← add_assoc, ih.2, ke]
    unfold maxMoment
    change (m.factorial:ℝ) / risingProduct s m +
      (m.factorial:ℝ) / (q * risingProduct s (m+1)) =
      ((m+1).factorial:ℝ) / risingProduct s (m+1)
    rw [(rising_step s m).1,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have p := rising_pos sp m
    have a : q*s = q-1 := by unfold s; field_simp
    have h : (m.factorial:ℝ) / risingProduct s m =
        (m.factorial:ℝ) * (q * (s + m)) / (q * (risingProduct s m * (s + m))) := by
      rw [show q * (risingProduct s m * (s + m)) = risingProduct s m * (q * (s + m)) by ring]
      exact (mul_div_mul_right _ _ (by positivity : q * (s + m) ≠ 0)).symm
    rw [h, ← add_div, mul_add q s, a, ← mul_div_mul_left (((m:ℝ)+1)*m.factorial)
      (risingProduct s m * (s + m)) qp.ne']
    congr 1
    ring

theorem pareto_second {ξ : ℝ} (hξ : 2 < ξ) : maxMoment (ξ/2) 1 = ξ/(ξ-2) := by
  unfold maxMoment risingProduct
  rw [prod_range_one,Nat.cast_zero,add_zero,Nat.factorial_one,Nat.cast_one]
  have h : 0 < ξ := by linarith
  field_simp

theorem pareto_max_limit {ξ : ℝ} (hξ : 2 < ξ) :
    Tendsto (fun m => maxMoment (ξ/2) m / (m:ℝ)^(2/ξ))
      atTop (nhds (Real.Gamma (1 - 2/ξ))) := by
  have h : 0 < ξ := by linarith
  have a : -(2 / ξ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [show 1 - 2 / ξ = -(2 / ξ) + 1 by ring,Real.Gamma_add_one a]
  apply ((Real.GammaSeq_tendsto_Gamma (-(2 / ξ))).const_mul _).congr'
  apply Eventually.of_forall
  intro m
  unfold Real.GammaSeq maxMoment
  change -(2 / ξ) * ((m:ℝ) ^ (-(2 / ξ)) * m.factorial / risingProduct (-(2 / ξ)) (m+1)) = _
  rw [(rising_step _ m).2,Real.rpow_neg (Nat.cast_nonneg m),
    show -(2 / ξ) + 1 = 1 - 1 / (ξ/2) by field_simp; ring]
  rw [← mul_div_assoc, mul_comm (-(2 / ξ)), mul_div_mul_right _ _ a]
  ring

/-- The Pareto expression in Appendix C, normalized by m^(2/ξ). -/
theorem pareto_ratio_limit {ξ : ℝ} (hξ : 2 < ξ) :
    Tendsto (fun m => (maxMoment (ξ/2) m / maxMoment (ξ/2) 1) / (m:ℝ)^(2/ξ))
      atTop (nhds (Real.Gamma (1 - 2/ξ) / (ξ/(ξ-2)))) := by
  apply ((pareto_max_limit hξ).div_const (ξ/(ξ-2))).congr'
  apply Eventually.of_forall
  intro m
  dsimp only
  rw [pareto_second hξ, div_right_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Recover both integrability and the expectation from the maximum's
tail law. This uses the tail integral over (0,1] as well as (1,∞). -/
theorem pareto_layer {q : ℝ} (hq : 1 < q) (m : ℕ) (Y : Ω → ℝ)
    (hy : Measurable Y) (hn : ∀ w, 0 ≤ Y w)
    (hlo : ∀ t : ℝ, 0 < t → t ≤ 1 → μ.real {w | t < Y w} = 1)
    (hhi : ∀ t : ℝ, 1 < t → μ.real {w | t < Y w} = maxTail q m t) :
    Integrable Y μ ∧ (∫ w, Y w ∂μ) = maxMoment q m := by
  let f := fun t : ℝ => μ.real {w | t < Y w}
  have he : Set.EqOn f (fun _ => 1) (Set.Ioc 0 1) := fun t h => hlo t h.1 h.2
  have hl : Set.EqOn f (maxTail q m) (Set.Ioi 1) := fun t h => hhi t h
  obtain ⟨it,et⟩ := max_tail_integral hq m
  have a : IntegrableOn f (Set.Ioc 0 1) :=
    (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)).congr_fun he.symm measurableSet_Ioc
  have b := it.congr_fun hl.symm measurableSet_Ioi
  have u : Set.Ioc (0:ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    rw [Set.Ioc_union_Ioi (le_max_right _ _),min_eq_left zero_le_one]
  have p : IntegrableOn f (Set.Ioi 0) := by
    rw [← u,integrableOn_union]
    exact ⟨a,b⟩
  have n : 0 ≤ᵐ[μ] Y := Eventually.of_forall hn
  have iy : Integrable Y μ := by
    refine ⟨hy.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal n,lintegral_eq_lintegral_meas_lt μ n hy.aemeasurable]
    have l : (fun t => μ {w | t < Y w}) = fun t => ENNReal.ofReal (f t) := by
      ext t
      exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    rw [l]
    exact Integrable.lintegral_lt_top p
  refine ⟨iy,?_⟩
  rw [iy.integral_eq_integral_meas_lt n,← u,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi a b,
    setIntegral_congr_fun measurableSet_Ioc he,setIntegral_congr_fun measurableSet_Ioi hl,
    setIntegral_const, measureReal_def,Real.volume_Ioc]
  simpa using et

/-- The variables x are squared row ranges, with tail index q = ξ/2. -/
def sampleMax {I : Type*} [Fintype I] [Nonempty I] (x : I → Ω → ℝ) (w : Ω) :=
  univ.sup' univ_nonempty (fun i => x i w)

theorem independent_pareto_max {q : ℝ} (hq : 1 < q)
    {I : Type*} [Fintype I] [Nonempty I] (x : I → Ω → ℝ)
    (hm : ∀ i, Measurable (x i)) (hn : ∀ i w, 1 ≤ x i w)
    (hi : iIndepFun x μ)
    (hx : ∀ i t, 1 ≤ t → μ.real {w | t < x i w} = t^(-q)) :
    Integrable (sampleMax x) μ ∧
    (∫ w, sampleMax x w ∂μ) = maxMoment q (Fintype.card I) := by
  have ev (t : ℝ) : sampleMax x ⁻¹' Set.Iic t =
      ⋂ i ∈ (univ : Finset I), x i ⁻¹' Set.Iic t := by
    ext w
    simp [sampleMax,sup'_le_iff]
  have sm : Measurable (sampleMax x) := by
    refine measurable_of_Iic fun t => ?_
    rw [ev]
    simp only [mem_univ,Set.iInter_true]
    exact MeasurableSet.iInter (fun i => hm i measurableSet_Iic)
  have lo (w) : 1 ≤ sampleMax x w := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (hn i w).trans (le_sup' (fun j => x j w) (mem_univ i))
  have tail (t : ℝ) (ht : 1 ≤ t) : μ.real {w | t < sampleMax x w} =
      maxTail q (Fintype.card I) t := by
    have e (i) : μ.real (x i ⁻¹' Set.Iic t) = 1 - t ^ (-q) := by
      have c : (x i ⁻¹' Set.Iic t) = {w | t < x i w}ᶜ := by ext w; simp
      rw [c,measureReal_compl (measurableSet_lt measurable_const (hm i)),hx i t ht]
      simp
    have prob := hi.measure_inter_preimage_eq_mul univ
      (sets := fun _ => Set.Iic t) (fun _ _ => measurableSet_Iic)
    have c : {w | t < sampleMax x w} = (sampleMax x ⁻¹' Set.Iic t)ᶜ := by ext w; simp
    rw [c,measureReal_compl (sm measurableSet_Iic),ev]
    have b : μ.real (⋂ i ∈ (univ : Finset I), x i ⁻¹' Set.Iic t) =
        ∏ i, μ.real (x i ⁻¹' Set.Iic t) := by
      simp only [measureReal_def,prob,ENNReal.toReal_prod]
    rw [b]
    simp [e,maxTail]
  apply pareto_layer hq _ _ sm (fun w => zero_le_one.trans (lo w)) _ (fun t ht => tail t ht.le)
  intro t _ ht
  rcases ht.eq_or_lt with rfl | ht
  · simpa [maxTail,Fintype.card_ne_zero] using tail 1 le_rfl
  · have e : {w | t < sampleMax x w} = Set.univ :=
      Set.eq_univ_of_forall (fun w => ht.trans_le (lo w))
    simp [e]


omit [IsProbabilityMeasure μ] in
theorem pareto_square_tail {ξ : ℝ} {s : Ω → ℝ} (hs : ∀ w, 1 ≤ s w)
    (ht : ∀ t : ℝ, 1 ≤ t → μ.real {w | t < s w} = t^(-ξ)) (t : ℝ) (h : 1 ≤ t) :
    μ.real {w | t < s w ^ 2} = t^(-(ξ/2)) := by
  have n : 0 ≤ t := by linarith
  have h1 : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt h
  have e : {w | t < s w ^ 2} = {w | Real.sqrt t < s w} := by
    ext w
    exact (Real.sqrt_lt n (zero_le_one.trans (hs w))).symm
  rw [e,ht _ h1,Real.sqrt_eq_rpow,← Real.rpow_mul n]
  congr 1
  ring

theorem pareto_single {ξ : ℝ} (hξ : 2 < ξ) {s : Ω → ℝ} (hm : Measurable s)
    (hs : ∀ w, 1 ≤ s w) (ht : ∀ t : ℝ, 1 ≤ t → μ.real {w | t < s w} = t^(-ξ)) :
    (∫ w, s w ^ 2 ∂μ) = maxMoment (ξ/2) 1 := by
  have hh := pareto_square_tail hs ht
  apply (pareto_layer (show 1 < ξ/2 by linarith) 1 _ (hm.pow_const 2) (fun w => sq_nonneg _) ?_ ?_).2
  · intro t _ h
    rcases h.eq_or_lt with rfl | h
    · simpa using hh 1 le_rfl
    · have e : {w | t < s w ^ 2} = Set.univ :=
        Set.eq_univ_of_forall (fun w => h.trans_le (one_le_pow₀ (hs w)))
      simp [e]
  · intro t h
    simpa [maxTail] using hh t h.le

/-- From the original Pareto survival function and independence, obtain
the asymptotic comparison of the two expectations. The array of ranges
at sample size m+1 may have arbitrary dependence across sample sizes. -/
theorem pareto_scaling {ξ : ℝ} (hξ : 2 < ξ)
    (s : (m : ℕ) → Fin (m+1) → Ω → ℝ)
    (hm : ∀ m i, Measurable (s m i)) (hs : ∀ m i w, 1 ≤ s m i w)
    (hi : ∀ m, iIndepFun (s m) μ)
    (ht : ∀ m i t, 1 ≤ t → μ.real {w | t < s m i w} = t^(-ξ)) :
    Tendsto (fun m =>
      ((∫ w, sampleMax (fun i w => s m i w ^ 2) w ∂μ) / (∫ w, s m 0 w ^ 2 ∂μ)) /
        ((m+1:ℕ):ℝ) ^ (2/ξ))
      atTop (nhds (Real.Gamma (1 - 2/ξ) / (ξ/(ξ-2)))) := by
  apply ((pareto_ratio_limit hξ).comp (tendsto_add_atTop_nat 1)).congr'
  apply Eventually.of_forall
  intro m
  have indep : iIndepFun (fun i w => s m i w ^ 2) μ :=
    (hi m).comp (fun _ (r : ℝ) => r^2) (fun _ => measurable_id'.pow_const _)
  have e := (independent_pareto_max (show 1 < ξ/2 by linarith)
    (fun i w => s m i w ^ 2) (fun i => (hm m i).pow_const _)
    (fun i w => one_le_pow₀ (hs m i w)) indep
    (fun i => pareto_square_tail (hs m i) (ht m i))).2
  rw [Fintype.card_fin] at e
  dsimp only [Function.comp_apply]
  rw [e,pareto_single hξ (hm m 0) (hs m 0) (ht m 0)]

end Pareto

/-- Connect the leading terms in (49) and (50) to the exact product
identity, retaining the separate interaction of the two variance fields. -/
theorem scaling_unclipped {Ω Ψ I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (P : Atlas.Moments.Mean Ω) (Q : Atlas.Moments.Mean Ψ)
    (A : I → K → ℝ) (B : J → K → ℝ) (c : ℝ) (r : I → ℝ) (s : J → ℝ)
    (X : I → K → Ω → ℝ) (Y : K → J → Ψ → ℝ)
    (h : ∀ i, P.Diagonal (X i) (fun _ => c * r i))
    (g : ∀ j, Q.Diagonal (fun k => Y k j) (fun _ => c * s j)) :
    P.E (fun w => Q.E (fun t => ∑ i, ∑ j,
      ((∑ k, (A i k + X i k w) * (B j k + Y k j t)) - ∑ k, A i k * B j k)^2)) =
      scaleLeading A B c r s +
      Fintype.card K * c^2 * ((∑ i, r i) * ∑ j, s j) := by
  rw [Atlas.Moments.Mean.unclipped A (fun k j => B j k) X Y
    (fun i _ => c*r i) (fun _ j => c*s j) h g]
  simp only [scaleLeading,sum_add_distrib]
  congr 1
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [sum_mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end Atlas.Preconditioning
