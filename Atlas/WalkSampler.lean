import Atlas.WalkProcess

/-!
# A bounded-depth sampler on a fixed probability space

A single uniform real u on (0,1] supplies all choices. Split the interval
at p and rescale its chosen part onto (0,1]. The integral identity below
justifies the adaptive use of this operation at every step.
-/
noncomputable section
namespace Atlas.Discrepancy.Walk
open Finset Real MeasureTheory

def uniformSeed : Measure ℝ := volume.restrict (Set.Ioc 0 1)

theorem seed_law : IsProbabilityMeasure uniformSeed := by
  constructor
  simp [uniformSeed, Measure.restrict_apply_univ,Real.volume_Ioc]

def mix (p : ℝ) (f g : ℝ → ℝ) (u : ℝ) :=
  if u ≤ p then f (u/p) else g ((u-p)/(1-p))

theorem interval_rescale (f : ℝ → ℝ) (h : IntervalIntegrable f volume 0 1) (p : ℝ) :
    IntervalIntegrable (fun u => f (u/p)) volume 0 p := by
  simpa [div_eq_mul_inv] using h.comp_mul_right p⁻¹

theorem mix_rule (p : ℝ) (hp : 0 < p) (hq : p < 1) (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (mix p f g) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, mix p f g u) =
      p * (∫ u in (0:ℝ)..1, f u) + (1-p) * (∫ u in (0:ℝ)..1, g u) := by
  let a := fun u : ℝ => f (u/p)
  let b := fun u : ℝ => g ((u-p)/(1-p))
  have ea : Set.EqOn a (mix p f g) (Set.Ioc 0 p) := fun u hu => (if_pos hu.2).symm
  have eb : Set.EqOn b (mix p f g) (Set.Ioc p 1) := fun u hu => (if_neg (not_le.mpr hu.1)).symm
  have ia : IntervalIntegrable a volume 0 p := interval_rescale _ hf _
  have ib : IntervalIntegrable b volume p 1 := by
    simpa [b] using (interval_rescale _ hg (1-p)).comp_sub_right p
  have ma : IntervalIntegrable (mix p f g) volume 0 p := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le] at ia ⊢
    exact ia.congr_fun ea measurableSet_Ioc
  have mb : IntervalIntegrable (mix p f g) volume p 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le] at ib ⊢
    exact ib.congr_fun eb measurableSet_Ioc
  have ha : (∫ u in (0:ℝ)..p, mix p f g u) = ∫ u in (0:ℝ)..p, a u := by
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu =>
      (ea (by rwa [Set.uIoc_of_le hp.le] at hu)).symm)
  have hb : (∫ u in p..(1:ℝ), mix p f g u) = ∫ u in p..(1:ℝ), b u := by
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu =>
      (eb (by rwa [Set.uIoc_of_le hq.le] at hu)).symm)
  refine ⟨ma.trans mb,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals ma mb, ha, hb]
  unfold a b
  have hn := (sub_pos.mpr hq).ne'
  rw [intervalIntegral.integral_comp_div f hp.ne', intervalIntegral.integral_comp_sub_right
    (fun u => g (u/(1-p))) p, intervalIntegral.integral_comp_div g hn,
    zero_div,div_self hp.ne',sub_self,zero_div,div_self hn,smul_eq_mul,smul_eq_mul]

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype K] [LinearOrder K]

/-- One evaluation follows a single path. At an empty active set it returns
immediately. Integer counters are annotations for exact scalar work. -/
def sample (W : K → E) : ℕ → (K → ℝ) → ℝ → (K → ℝ) × ℕ
  | 0, x, _ => (x,0)
  | n+1,x,u =>
    if ha : (fractional x).Nonempty then
      let c := choices W x ha
      let z := if u ≤ c.weight then sample W n c.plus (u/c.weight)
        else sample W n c.minus ((u-c.weight)/(1-c.weight))
      (z.1,c.work+z.2)
    else (x,2*Fintype.card K)

def passCharge (n m : ℕ) := n * sweepCharge n m + 40*n + 12

omit [FiniteDimensional ℝ E] in
theorem choices_work (W : K → E) (x : K → ℝ) (ha : (fractional x).Nonempty) :
    (choices W x ha).work ≤ passCharge (Fintype.card K) (Module.finrank ℝ E) := by
  unfold choices
  dsimp only
  rw [sweep_work,length_sort]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (card_le_univ _)) _) _

omit [FiniteDimensional ℝ E] in
theorem sample_work (W : K → E) (n : ℕ) (x : K → ℝ) (u : ℝ) :
    (sample W n x u).2 ≤ n * passCharge (Fintype.card K) (Module.finrank ℝ E) := by
  induction n generalizing x u with
  | zero => simp [sample]
  | succ n ih =>
    rw [sample, Nat.succ_mul n, Nat.add_comm (n*_)]
    split_ifs with ha
    · dsimp only
      apply Nat.add_le_add (choices_work _ _ _)
      split_ifs <;> apply ih
    · dsimp only
      unfold passCharge
      omega

omit [FiniteDimensional ℝ E] in
theorem sample_split (W : K → E) (n : ℕ) (x : K → ℝ) (ha : (fractional x).Nonempty)
    (f : (K → ℝ) → ℝ) :
    let c := choices W x ha
    (fun u => f (sample W (n+1) x u).1) = mix c.weight
      (fun u => f (sample W n c.plus u).1) (fun u => f (sample W n c.minus u).1) := by
  intro c
  funext u
  rw [sample,dif_pos ha]
  dsimp only [mix,c]
  split <;> rfl

theorem sample_binary (W : K → E) (n : ℕ) (x : K → ℝ)
    (hx : Box x) (hsize : (fractional x).card ≤ n) (u : ℝ) :
    Binary (sample W n x u).1 := by
  induction n generalizing x u with
  | zero =>
    have he : fractional x = ∅ := card_eq_zero.mp (by omega)
    exact fun i => outside_binary hx (by simp [he])
  | succ n ih =>
    rw [sample]
    split_ifs with ha
    · obtain ⟨_,_,hy,hz,_⟩ := choice_properties W x hx ha
      dsimp only
      split
      · exact ih _ hy.1 (Nat.le_of_lt_succ (hy.2.1.trans_le hsize)) _
      · exact ih _ hz.1 (Nat.le_of_lt_succ (hz.2.1.trans_le hsize)) _
    · exact fun i => outside_binary hx (fun h => ha ⟨i,h⟩)

/-- Every scalar test on the finite output range is integrable. -/
theorem sample_integrable (W : K → E) (f : (K → ℝ) → ℝ)
    (n : ℕ) (x : K → ℝ) (hx : Box x) :
    IntervalIntegrable (fun u => f (sample W n x u).1) volume 0 1 := by
  induction n generalizing x with
  | zero => simp only [sample]; exact intervalIntegrable_const
  | succ n ih =>
    by_cases ha : (fractional x).Nonempty
    · obtain ⟨hp,hp',hy,hz,_⟩ := choice_properties W x hx ha
      rw [sample_split W n x ha f]
      exact (mix_rule _ hp hp' _ _ (ih _ hy.1) (ih _ hz.1)).1
    · simp only [sample,dif_neg ha]
      exact intervalIntegrable_const

theorem sample_barycenter (W : K → E) (i : K) (n : ℕ) (x : K → ℝ) (hx : Box x) :
    (∫ u in (0:ℝ)..1, signed (sample W n x u).1 i) = signed x i := by
  induction n generalizing x with
  | zero => simp [sample]
  | succ n ih =>
    by_cases ha : (fractional x).Nonempty
    · let f := fun z : K → ℝ => signed z i
      obtain ⟨hp,hp',hy,hz,he⟩ := choice_properties W x hx ha
      change (∫ u in (0:ℝ)..1, f (sample W (n+1) x u).1) = signed x i
      rw [sample_split W n x ha f, (mix_rule _ hp hp' _ _ (sample_integrable W f n _ hy.1)
        (sample_integrable W f n _ hz.1)).2]
      simp only [f,ih _ hy.1,ih _ hz.1]
      exact he i
    · simp [sample,ha]

theorem sample_exp (W : K → E) (hw : ∀ k, ‖W k‖^2 ≤ 1)
    (d : E) (n : ℕ) (x : K → ℝ) (hx : Box x) (hsize : (fractional x).card ≤ n) :
    (∫ u in (0:ℝ)..1, exp (score W d (sample W n x u).1)) ≤ potentialValue W d x := by
  induction n generalizing x with
  | zero =>
    have he : ¬(fractional x).Nonempty := not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp (by omega))
    simp [sample,potentialValue,allowance,he]
  | succ n ih =>
    by_cases ha : (fractional x).Nonempty
    · let f := fun z : K → ℝ => exp (score W d z)
      obtain ⟨hp,hp',hy,hz,_⟩ := choice_properties W x hx ha
      change (∫ u in (0:ℝ)..1, f (sample W (n+1) x u).1) ≤ potentialValue W d x
      rw [sample_split W n x ha f, (mix_rule _ hp hp' _ _ (sample_integrable W f n _ hy.1)
        (sample_integrable W f n _ hz.1)).2]
      exact (add_le_add (mul_le_mul_of_nonneg_left
        (ih _ hy.1 (Nat.le_of_lt_succ (hy.2.1.trans_le hsize))) hp.le)
        (mul_le_mul_of_nonneg_left (ih _ hz.1 (Nat.le_of_lt_succ (hz.2.1.trans_le hsize)))
          (sub_nonneg.mpr hp'.le))).trans (branch_potential W hw d x hx ha)
    · simp [sample,ha,potentialValue,allowance]

/-- Directional exponential estimate for the actual sampler, including arbitrary
starting points and the zero-dimensional output space. -/
theorem sample_centered (W : K → E) (hw : ∀ k, ‖W k‖^2 ≤ 1)
    (d : E) (x : K → ℝ) (hx : Box x) :
    let Y := fun u => score W d (sample W (Fintype.card K) x u).1 - score W d x
    Integrable (fun u => exp (Y u)) uniformSeed ∧
      (∫ u, exp (Y u) ∂uniformSeed) ≤ exp (20 * ‖d‖^2) := by
  intro Y
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (sample_integrable W (fun z => exp (score W d z - score W d x)) _ x hx)
  · unfold uniformSeed Y
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    simp_rw [exp_sub]
    rw [show (fun u => exp (score W d (sample W (Fintype.card K) x u).1) / exp (score W d x)) =
      (fun u => exp (score W d (sample W (Fintype.card K) x u).1) * (exp (score W d x))⁻¹)
      by funext;rw [div_eq_mul_inv],intervalIntegral.integral_mul_const, ← div_eq_mul_inv]
    have h := sample_exp W hw d _ x hx (card_le_univ _)
    refine (div_le_div_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [potentialValue,← exp_sub, add_sub_cancel_left]
    exact exp_le_exp.mpr (allowance_initial W hw _ _ hx)

end Atlas.Discrepancy.Walk
