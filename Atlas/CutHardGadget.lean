import Atlas.SATBase
import Atlas.ComplexityGraph

/-! The 3-CNF to simple MAX-CUT map. Vertex 0 sets the false reference.
For each of the 3m literal slots allocate a pair of complementary variable
vertices. The rank of a variable among all occurrences indexes its pair.
Gaps between ranks merely leave spare pairs. Each clause owns five fresh
vertices, so even repetitions of a literal or a clause give no parallel edges.
The map uses comparisons on binary variable names and never allocates space
proportional to the largest such name. -/
namespace Atlas.Discrepancy.BitModel.Cut
variable {A B C : Type} [Wire A] [Wire B] [Wire C]

def names (c : Clause) := [c.1.1,c.2.1.1,c.2.2.1]

def occurrences (f : Formula) := f.flatMap names

def below (q x : ℕ) : ℕ := if decide (x+1 ≤ q) then 1 else 0

def slot (xs : List ℕ) (q : ℕ) := (xs.map (below q)).sum

theorem below_mono {p q : ℕ} (h : p ≤ q) (x : ℕ) : below p x ≤ below q x := by
  simp only [below,decide_eq_true_eq]
  split_ifs <;> omega

theorem slot_mono (xs : List ℕ) {p q : ℕ} (h : p ≤ q) :
    slot xs p ≤ slot xs q := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.add_le_add (below_mono h x) ih

theorem slot_strict {xs : List ℕ} {p q : ℕ} (hp : p ∈ xs) (h : p < q) :
    slot xs p < slot xs q := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with e|e
    · subst x
      exact Nat.add_lt_add_of_lt_of_le
        (by simp [below,show p+1 ≤ q from h] : below p p < below q p) (slot_mono xs h.le)
    exact Nat.add_lt_add_of_le_of_lt (below_mono h.le x) (ih e)

theorem slot_lt {xs : List ℕ} {p : ℕ} (hp : p ∈ xs) : slot xs p < xs.length := by
  apply lt_of_lt_of_le (slot_strict hp (Nat.lt_succ_self _))
  have h := List.sum_le_card_nsmul (xs.map (below (p+1))) 1 (by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    unfold below
    split <;> omega)
  simpa [slot] using h

theorem slot_inj {xs : List ℕ} {p q : ℕ} (hp : p ∈ xs) (hq : q ∈ xs)
    (he : slot xs p = slot xs q) : p = q := by
  rcases lt_trichotomy p q with h|h|h
  · exact (ne_of_lt (slot_strict hp h) he).elim
  · exact h
  exact (ne_of_lt (slot_strict hq h) he.symm).elim

theorem occurs {f : Formula} {c : Clause} (hc : c ∈ f) :
    c.1.1 ∈ occurrences f ∧ c.2.1.1 ∈ occurrences f ∧ c.2.2.1 ∈ occurrences f := by
  have h : ∀ x ∈ names c, x ∈ occurrences f :=
    fun x hx => List.mem_flatMap.mpr ⟨c,hc,hx⟩
  exact ⟨h _ (by simp [names]),h _ (by simp [names]),h _ (by simp [names])⟩

/-- Positive and negative variable vertices. -/
def posV (i : ℕ) := 2*i+1
def negV (i : ℕ) := 2*i+2
def mates (i : ℕ) : EdgeCode := (posV i,negV i)

/-- An occurrence must be separated from the complement of its literal. -/
def opposite (xs : List ℕ) (l : Literal) :=
  if l.2 then negV (slot xs l.1) else posV (slot xs l.1)

def origin (xs : List ℕ) (i : ℕ) := 2*xs.length+1+5*i

/-- Occurrence links, one auxiliary link and two triangles.
Every edge is listed with its smaller endpoint first. -/
def triangles (u v w r : ℕ) : List EdgeCode :=
  [(u,r),(v,r+1),(w,r+2),(r+3,r+4),
   (r,r+1),(r,r+3),(r+1,r+3),(0,r+2),(0,r+4),(r+2,r+4)]

def block (xs : List ℕ) (z : Clause × ℕ) :=
  triangles (opposite xs z.1.1) (opposite xs z.1.2.1)
    (opposite xs z.1.2.2) (origin xs z.2)

def indexed (f : Formula) := f.zip (List.range f.length)

def links (xs : List ℕ) := (List.range xs.length).map mates

def cutEdges (f : Formula) :=
  links (occurrences f) ++ (indexed f).flatMap (block (occurrences f))

def cutVertices (f : Formula) :=
  [false] ++ (occurrences f).flatMap (fun _ => [false,false]) ++
    f.flatMap (fun _ => [false,false,false,false,false])

def target (f : Formula) := (occurrences f).length + 8*f.length

def build (f : Formula) : GraphData := (cutVertices f,cutEdges f,target f,0)

theorem occurrences_length (f : Formula) : (occurrences f).length = 3*f.length := by
  rw [occurrences,List.length_flatMap,List.sum_eq_card_nsmul _ 3 (by
    intro n h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl)]
  simp [Nat.mul_comm]

theorem indexed_length (f : Formula) : (indexed f).length = f.length := by simp [indexed]

theorem indexed_spec (f : Formula) (c : Clause) (i : ℕ) :
    (c,i) ∈ indexed f ↔ ∃ h : i < f.length, f[i] = c := by
  constructor
  · intro hz
    obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hz
    have hj' : j < f.length := by simpa [indexed_length] using hj
    simp [indexed] at h
    exact h.2 ▸ ⟨hj',h.1⟩
  · rintro ⟨hi,rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i,by simpa [indexed_length] using hi,by simp [indexed]⟩

theorem indexed_mem {f : Formula} {z : Clause × ℕ} (hz : z ∈ indexed f) :
    z.1 ∈ f ∧ z.2 < f.length := by
  obtain ⟨hi,he⟩ := (indexed_spec _ _ _).mp hz
  exact ⟨he ▸ List.getElem_mem hi,hi⟩

theorem dim_build (f : Formula) : graphDim (build f) = 1+2*(occurrences f).length+5*f.length := by
  change (cutVertices f).length = _
  have h {X Y : Type} (xs : List X) (ys : List Y) :
      (xs.flatMap fun _ => ys).length = ys.length*xs.length := by
    induction xs with
    | nil => simp
    | cons x l ih => simp [ih,Nat.mul_succ,Nat.add_comm]
  simp only [cutVertices,List.length_append,h,List.length_cons,List.length_nil]

theorem edges_build (f : Formula) :
    (edgesOf (build f)).length = (occurrences f).length + 10*f.length := by
  change (cutEdges f).length = _
  rw [cutEdges,List.length_append,links,List.length_map,List.length_range,
    List.length_flatMap,List.sum_eq_card_nsmul _ 10 (by
      intro n h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl),List.length_map,indexed_length]
  simp [Nat.mul_comm]

theorem printed_sizes (f : Formula) :
    graphDim (build f) = 1+11*f.length ∧ (edgesOf (build f)).length = 13*f.length ∧
    signedCut (build f) = (11*f.length,0) := by
  rw [dim_build,edges_build,occurrences_length]
  change _ ∧ _ ∧ (target f,0) = _
  rw [target,occurrences_length]
  exact ⟨by omega,by omega,by congr 1;omega⟩

end Atlas.Discrepancy.BitModel.Cut
