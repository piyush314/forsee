import Atlas.WalkPotential

/-!
# Pivot directions, wall lengths, and progress

The walk stores the box coordinate x in [0,1] and represents its signed value
by 2x−1. Every step uses the largest fractional index as pivot. A triangular
sweep over the remaining fractional rows maintains residuals and the same
elimination coefficients on the identity table. Degenerate pivots are skipped.
-/
noncomputable section
namespace Atlas.Discrepancy.Walk

open Finset
open scoped RealInnerProductSpace
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def rowSpan (W : K → E) (s : Finset K) : Submodule ℝ E :=
  Submodule.span ℝ (W '' (s : Set K))

omit [FiniteDimensional ℝ E] in
theorem row_in (W : K → E) {s : Finset K} {p : K} (hp : p ∈ s) : W p ∈ rowSpan W s :=
  Submodule.subset_span ⟨p,hp,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem span_inclusion (W : K → E) {s t : Finset K} (h : s ⊆ t) : rowSpan W s ≤ rowSpan W t :=
  Submodule.span_mono (Set.image_mono h)

/-- The coefficient of the component parallel to u. No division is performed
for a zero row. -/
def gsRatio (v u : E) : ℝ := if ⟪u,u⟫ = 0 then 0 else ⟪v,u⟫ / ⟪u,u⟫

omit [FiniteDimensional ℝ E] in
theorem gs_normal (v u : E) : ⟪v - gsRatio v u • u,u⟫ = 0 := by
  rw [inner_sub_left,real_inner_smul_left,gsRatio]
  split_ifs with h
  · have he : u = 0 := inner_self_eq_zero.mp h
    simp [he]
  · rw [div_mul_cancel₀ _ h,sub_self]

theorem residual_update (S : Submodule ℝ E) (w v : E) :
    res (Submodule.span ℝ {v} ⊔ S) w =
      res S w - gsRatio (res S w) (res S v) • res S v := by
  let c := gsRatio (res S w) (res S v)
  let T := Submodule.span ℝ {v} ⊔ S
  have hs : S ≤ T := le_sup_right
  have hv : v ∈ T := (show Submodule.span ℝ {v} ≤ T from le_sup_left)
    (Submodule.mem_span_singleton_self v)
  have hp : proj S w + c • res S v ∈ T :=
    T.add_mem (hs (proj_in S w)) (T.smul_mem c (T.sub_mem hv (hs (proj_in S v))))
  have eq : w - (proj S w + c • res S v) = res S w - c • res S v := by
    rw [sub_add_eq_sub_sub];rfl
  have he : proj T w = proj S w + c • res S v := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero hp
    intro y hy
    rw [eq]
    have ho (z : E) (hz : z ∈ S) : ⟪res S w - c • res S v,z⟫ = 0 := by
      rw [inner_sub_left,real_inner_smul_left,res_orth S _ _ hz,res_orth S _ _ hz,
        mul_zero,sub_zero]
    have hpar : ⟪res S w - c • res S v,v⟫ = 0 := by
      have hz := gs_normal (res S w) (res S v)
      change ⟪res S w - c • res S v,v - proj S v⟫ = 0 at hz
      rwa [inner_sub_right,ho _ (proj_in S v),sub_zero] at hz
    obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_add_right,real_inner_smul_right,hpar,ho _ ht,mul_zero,add_zero]
  change w - proj T w = _
  rw [he,eq]

variable [Fintype K] [LinearOrder K]

structure WorkRow (K E : Type*) where
  vec : E
  coeff : K → ℝ

def gsReduce (r t : WorkRow K E) : WorkRow K E :=
  let a := gsRatio r.vec t.vec
  ⟨r.vec - a • t.vec, fun j => r.coeff j - a * t.coeff j⟩

/-- Per sweep, each of n rows costs two m-dimensional dot products,
a zero test and a division, followed by two scaled subtractions.
Integer index operations and table access are excluded. -/
def sweepCharge (n m : ℕ) := n * (6*m+2*n+2)

def sweep (W : K → E) : List K → (K → WorkRow K E) × ℕ
  | [] => (fun j => ⟨W j, fun k => if k = j then 1 else 0⟩, 0)
  | i::l =>
    let t := sweep W l
    (fun j => gsReduce (t.1 j) (t.1 i),
      t.2 + sweepCharge (Fintype.card K) (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] in
theorem sweep_work (W : K → E) (l : List K) :
    (sweep W l).2 = l.length * sweepCharge (Fintype.card K) (Module.finrank ℝ E) := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih => simp [sweep,ih,Nat.succ_mul]

def foldRows (W : K → E) (x : K → ℝ) : E := ∑ i, x i • W i

omit [FiniteDimensional ℝ E] [LinearOrder K] in
theorem combine_rows (W : K → E) (x y : K → ℝ) (a : ℝ) :
    foldRows W (fun i => x i - a*y i) = foldRows W x - a • foldRows W y := by
  simp only [foldRows, sub_smul, mul_smul, smul_sum, sum_sub_distrib]

/-- Every row is a residual with respect to the processed span and a
linear combination of the input rows with the coefficients in the table.
Unprocessed coefficient columns coincide with the identity. -/
theorem sweep_correct (W : K → E) (l : List K) (j : K) :
    let t := (sweep W l).1 j
    t.vec = res (rowSpan W l.toFinset) (W j) ∧ foldRows W t.coeff = t.vec ∧
      ∀ k, k ∉ l → t.coeff k = if k = j then 1 else 0 := by
  induction l generalizing j with
  | nil =>
    have he : proj (rowSpan W ∅) (W j) = 0 := by
      have hm := proj_in (rowSpan W ∅) (W j)
      rw [show rowSpan W ∅ = ⊥ by simp [rowSpan]] at hm ⊢
      simpa only [Submodule.mem_bot] using hm
    simp [sweep,foldRows,res,he,ite_smul]
  | cons i l ih =>
    obtain ⟨ej,hj,fj⟩ := ih j
    obtain ⟨ei,hi,fi⟩ := ih i
    dsimp only [sweep, gsReduce]
    refine ⟨?_,?_,?_⟩
    · have hs : rowSpan W (i::l).toFinset = Submodule.span ℝ {W i} ⊔ rowSpan W l.toFinset := by
        rw [List.toFinset_cons,rowSpan,coe_insert,Set.image_insert_eq,Submodule.span_insert];rfl
      rw [hs,residual_update,ej,ei]
    · rw [combine_rows,hj,hi]
    · intro k hk
      have hn : k ≠ i := fun e => hk (List.mem_cons.mpr (Or.inl e))
      have hl : k ∉ l := fun h => hk (List.mem_cons.mpr (Or.inr h))
      rw [fj k hl,fi k hl,if_neg hn,mul_zero,sub_zero]

def pivotDirection (W : K → E) (s : Finset K) (p : K) :=
  ((sweep W ((s.erase p).sort (· ≤ ·))).1 p).coeff

theorem pivot_direction (W : K → E) (s : Finset K) (p : K) (hp : p ∈ s) :
    let h := pivotDirection W s p
    h p = 1 ∧ (∀ k, k ∉ s → h k = 0) ∧
      foldRows W h = res (rowSpan W (s.erase p)) (W p) := by
  obtain ⟨he,hc,hi⟩ := sweep_correct W ((s.erase p).sort (· ≤ ·)) p
  rw [sort_toFinset] at he
  exact ⟨(hi p (by simp)).trans (if_pos rfl),
    fun k hk => (hi k (by simp [hk])).trans (if_neg (by rintro rfl; contradiction)),hc.trans he⟩

omit [LinearOrder K] in
/-- Both positive and negative directions must progress, even if all nonzero
entries of a direction have the same sign. -/
theorem step_nonzero (x h : K → ℝ) (hx : Box x)
    (hs : ∀ i, i ∉ fractional x → h i = 0) (hn : ∃ i, h i ≠ 0) :
    let t := stepLength x h
    let y := fun i => x i + t*h i
    0 < t ∧ (∀ u, Box (fun i => x i + u*h i) → u ≤ t) ∧
    Box y ∧ (fractional y).card < (fractional x).card ∧ fractional y ⊆ fractional x := by
  obtain ⟨j,hj⟩ := hn
  have hne : (live h).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨m,hm,he⟩ := exists_mem_eq_inf' hne (fun i => wall (x i) (h i))
  have hm' : h m ≠ 0 := (mem_filter.mp hm).2
  have hf : m ∈ fractional x := by by_contra h; exact hm' (hs m h)
  rw [stepLength,dif_pos hne,he]
  let t := wall (x m) (h m)
  let y := fun i => x i + t*h i
  have ht : 0 < t := wall_pos ((mem_fractional x m).mp hf) hm'
  have fixed (i : K) (hi : i ∉ fractional x) : y i = x i := by simp [y,hs i hi]
  have sub : fractional y ⊆ fractional x := by
    intro i hi
    by_contra hno
    have hz := (mem_fractional y i).mp hi
    rw [fixed i hno] at hz
    exact hno ((mem_fractional x i).mpr hz)
  refine ⟨ht,fun u hu => wall_largest hm' (hu m), ?_, ?_, sub⟩
  · intro i
    by_cases hi : h i = 0
    · simpa [hi] using hx i
    · apply wall_feasible (hx i) ht.le hi
      unfold t
      rw [← he]
      exact inf'_le (fun k => wall (x k) (h k)) (show i ∈ live h from mem_filter.mpr ⟨mem_univ i,hi⟩)
  · apply card_lt_card
    refine ⟨sub,?_⟩
    intro h
    have hz := (mem_fractional y m).mp (h hf)
    have hw : y m = 0 ∨ y m = 1 := wall_hit hm'
    rcases hw with he | he <;> linarith [hz.1,hz.2]

end Atlas.Discrepancy.Walk
