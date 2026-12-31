import Atlas.WalkSteps

/-! # Gram–Schmidt walk, one-step exponential bound

Use the maximal positive and negative wall lengths. The two probabilities
put the current point at the barycenter of the next positions. The largest
active index remains the pivot until it becomes a sign. -/
noncomputable section
namespace Atlas.Discrepancy.Walk
open Finset Real
open scoped RealInnerProductSpace
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype K] [LinearOrder K]

def signed (x : K → ℝ) (i : K) : ℝ := 2*x i - 1

omit [Fintype K] [LinearOrder K] in
theorem signed_mem {x : K → ℝ} (hx : Box x) (i : K) :
    signed x i ∈ Set.Icc (-1:ℝ) 1 := by
  unfold signed
  constructor <;> linarith [(hx i).1,(hx i).2]

omit [LinearOrder K] in
theorem signed_end {x : K → ℝ} (hx : Box x) (i : K) (h : i ∉ fractional x) :
    signed x i = -1 ∨ signed x i = 1 := by
  rcases outside_binary hx h with e|e <;> norm_num [signed,e]

def others (W : K → E) (x : K → ℝ) (p : K) := rowSpan W ((fractional x).erase p)

def score (W : K → E) (d : E) (x : K → ℝ) := ⟪d,foldRows W (signed x)⟫

def allowance (W : K → E) (d : E) (x : K → ℝ) :=
  if h : (fractional x).Nonempty then
    let p := (fractional x).max' h
    budget (others W x p) (W p) d (signed x p)
  else 0

/-- A move deletes some active indices and its net displacement is a
multiple of the pivot residual. -/
def Advance (W : K → E) (x : K → ℝ) (p : K) (y : K → ℝ) : Prop :=
  Box y ∧ (fractional y).card < (fractional x).card ∧ fractional y ⊆ fractional x ∧
  ∀ d, score W d y = score W d x + (signed y p - signed x p) * ⟪d,res (others W x p) (W p)⟫

omit [FiniteDimensional ℝ E] [LinearOrder K] in
theorem score_shift (W : K → E) (x h : K → ℝ) (u : ℝ) (d : E) :
    score W d (fun i => x i + u*h i) = score W d x + (2*u) * ⟪d,foldRows W h⟫ := by
  have e : signed (fun i => x i + u*h i) = fun i => signed x i - (-(2*u))*h i := by
    funext i
    unfold signed
    ring
  rw [score,e,combine_rows,inner_sub_right,real_inner_smul_right,score]
  ring

structure Branch (K : Type*) where
  weight : ℝ
  plus : K → ℝ
  minus : K → ℝ
  work : ℕ

/-- The single sweep computes the coefficients once. The remaining charge
allows 40 operations per coordinate for the active tests, both wall lengths,
all candidate comparisons and vector updates. The last 12 cover the split
probability, its comparison and rescaling a uniform real. -/
def choices (W : K → E) (x : K → ℝ) (ha : (fractional x).Nonempty) : Branch K :=
  let p := (fractional x).max' ha
  let T := sweep W (((fractional x).erase p).sort (· ≤ ·))
  let h := (T.1 p).coeff
  let a := stepLength x h
  let b := stepLength x (-h)
  ⟨b / (a+b), fun i => x i + a*h i, fun i => x i + b*(-h i),
    T.2 + 40*Fintype.card K + 12⟩

theorem choice_properties (W : K → E) (x : K → ℝ) (hx : Box x) (ha : (fractional x).Nonempty) :
    let c := choices W x ha
    let p := (fractional x).max' ha
    0 < c.weight ∧ c.weight < 1 ∧
    Advance W x p c.plus ∧ Advance W x p c.minus ∧
    ∀ i, c.weight * signed c.plus i + (1-c.weight) * signed c.minus i = signed x i := by
  let p := (fractional x).max' ha
  let h := pivotDirection W (fractional x) p
  let a := stepLength x h
  let b := stepLength x (-h)
  let y := fun i => x i + a*h i
  let z := fun i => x i + b*(-h i)
  have spec : h p = 1 ∧ (∀ k, k ∉ fractional x → h k = 0) ∧
      foldRows W h = res (others W x p) (W p) :=
    pivot_direction W _ _ (max'_mem _ ha)
  obtain ⟨hp,hs,he⟩ := spec
  obtain ⟨ha',_,hy,hcy,hsy⟩ := step_nonzero x h hx hs ⟨p,by rw [hp];norm_num⟩
  obtain ⟨hb',_,hz,hcz,hsz⟩ := step_nonzero x (-h) hx
    (fun i hi => by simp [hs _ hi]) ⟨p,by simp [hp]⟩
  change 0 < a at ha'
  change 0 < b at hb'
  have hsum : 0 < a+b := by positivity
  have eneg : foldRows W (-h) = -res (others W x p) (W p) := by
    rw [← he]
    simp [foldRows,sum_neg_distrib]
  change 0 < b/(a+b) ∧ b/(a+b) < 1 ∧ Advance W x p y ∧ Advance W x p z ∧
    ∀ i, (b/(a+b)) * signed y i + (1-b/(a+b)) * signed z i = signed x i
  refine ⟨div_pos hb' hsum,(div_lt_one hsum).mpr (by linarith),
    ⟨hy,hcy,hsy,?_⟩,⟨hz,hcz,hsz,?_⟩,?_⟩
  · intro d
    have e : signed y p - signed x p = 2*a := by unfold signed y; rw [hp];ring
    rw [e,← he]
    exact score_shift W x h a d
  · intro d
    have e : signed z p - signed x p = -(2*b) := by unfold signed z; rw [hp];ring
    rw [e]
    change score W d (fun i => x i + b*((-h) i)) = _
    rw [score_shift,eneg,inner_neg_right]
    ring
  · intro i
    unfold signed y z
    field_simp
    ring

theorem allowance_bound (W : K → E) (hw : ∀ k, ‖W k‖^2 ≤ 1) (d : E)
    (x : K → ℝ) (hx : Box x) (S : Submodule ℝ E) (hs : rowSpan W (fractional x) ≤ S) :
    allowance W d x ≤ 20*‖proj S d‖^2 := by
  unfold allowance
  split_ifs with ha
  · exact pivot_bound ((span_inclusion W (erase_subset _ _)).trans hs) _ _ (hw _)
      (hs (row_in W (max'_mem _ ha))) _ (signed_mem hx _)
  · positivity

theorem allowance_initial (W : K → E) (hw : ∀ k, ‖W k‖^2 ≤ 1) (d : E)
    (x : K → ℝ) (hx : Box x) : allowance W d x ≤ 20*‖d‖^2 := by
  have b := allowance_bound W hw d x hx ⊤ le_top
  have he : proj ⊤ d = d := Submodule.orthogonalProjection_eq_self_iff.mpr Submodule.mem_top
  rwa [he] at b

/-- If the pivot survives, the shrink estimate absorbs the newly available
residual component. Otherwise the completed pivot releases its entire
reserve for the next phase. -/
theorem allowance_after (W : K → E) (hw : ∀ k, ‖W k‖^2 ≤ 1) (d : E)
    (x y : K → ℝ) (ha : (fractional x).Nonempty) (hy : Box y)
    (hsub : fractional y ⊆ fractional x) :
    let p := (fractional x).max' ha
    allowance W d y ≤ budget (others W x p) (W p) d (signed y p) := by
  intro p
  by_cases hp : p ∈ fractional y
  · have he : (fractional y).Nonempty := ⟨p,hp⟩
    have eq : (fractional y).max' he = p :=
      le_antisymm (max'_subset he hsub) (le_max' _ _ hp)
    rw [allowance,dif_pos he]
    simp only [eq]
    exact pivot_shrink (span_inclusion W (erase_subset_erase p hsub)) _ _
      (hw p) _ (signed_mem hy p)
  · have hs : fractional y ⊆ (fractional x).erase p := by
      intro i hi
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hsub hi⟩
    exact (allowance_bound W hw d y hy _ (span_inclusion W hs)).trans
      (pivot_release _ _ _ (hw p) _ (signed_end hy p hp))

def potentialValue (W : K → E) (d : E) (x : K → ℝ) :=
  exp (score W d x + allowance W d x)

theorem branch_potential (W : K → E) (hw : ∀ k, ‖W k‖^2 ≤ 1) (d : E)
    (x : K → ℝ) (hx : Box x) (ha : (fractional x).Nonempty) :
    let c := choices W x ha
    c.weight * potentialValue W d c.plus + (1-c.weight)*potentialValue W d c.minus ≤
      potentialValue W d x := by
  let p := (fractional x).max' ha
  let a := ⟪d,res (others W x p) (W p)⟫
  let t := score W d x + reserve (others W x p) (W p) d
  have bound (y : K → ℝ) (hy : Advance W x p y) :
      potentialValue W d y ≤ exp ((signed y p - signed x p)*a + (cumulant (signed y p) a + t)) := by
    apply exp_le_exp.mpr
    have h := allowance_after W hw d x y ha hy.1 hy.2.2.1
    change allowance W d y ≤ cumulant (signed y p) a + reserve (others W x p) (W p) d at h
    rw [hy.2.2.2 d]
    unfold t a
    unfold a at h
    linarith only [h]
  obtain ⟨hp,hp',hy,hz,he⟩ := choice_properties W x hx ha
  intro c
  refine (add_le_add (mul_le_mul_of_nonneg_left (bound c.plus hy) hp.le)
    (mul_le_mul_of_nonneg_left (bound c.minus hz) (sub_nonneg.mpr hp'.le))).trans ?_
  rw [cumulant_split _ _ _ _ _ _ (signed_mem hx p) (signed_mem hy.1 p) (signed_mem hz.1 p) (he p)]
  apply le_of_eq
  rw [potentialValue,allowance,dif_pos ha]
  congr 1
  unfold budget t a p
  ring

end Atlas.Discrepancy.Walk
