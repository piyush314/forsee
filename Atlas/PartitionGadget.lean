import Atlas.PartitionRadix
import Atlas.CookGates

/-! SAT to positive binary PARTITION. A row denotes one item. A column
is the multiset of items contributing to one hexadecimal digit. Repeating
a variable column is harmless. Repeated literals contribute repeatedly.
A spare complementary pair makes the empty formula a valid yes instance. -/
namespace Atlas.Discrepancy.BitModel.Pack
open Cook

abbrev Item := ℕ × Literal × Clause
abbrev Column := List Item

def dummy : Clause := ((0,false),(0,false),(0,false))
def anchor : Item := (0,(0,false),dummy)
def varItem (l : Literal) : Item := (1,l,dummy)
def slack (c : Clause) (b : Bool) : Item := (2,(0,b),c)
def opposite (i : ℕ) : Column := [varItem (i,false),varItem (i,true)]
def rowCheck (c : Clause) : Column :=
  [varItem c.1,varItem c.2.1,varItem c.2.2,slack c false,slack c true,slack c true,anchor,anchor]

def columns (f : Formula) : List Column :=
  opposite 0 :: f.flatMap (fun c =>
    [opposite c.1.1,opposite c.2.1.1,opposite c.2.2.1,rowCheck c])

def items (f : Formula) := (columns f).flatten.dedup

def hit (a b : Item) : ℕ := if a=b then 1 else 0
def multiplicity (a : Item) (c : Column) := (c.map (hit a)).sum
def toWeights (f : Formula) := (items f).map fun r => digits ((columns f).map (multiplicity r))
def countTrue (p : Item → Bool) (c : Column) := (c.map fun r => if p r then 1 else 0).sum
def balanced (p : Item → Bool) (c : Column) := 2*countTrue p c = c.length

theorem small_columns (f : Formula) (c : Column) (hc : c ∈ columns f) : c.length ≤ 8 := by
  rcases List.mem_cons.mp hc with rfl|h
  · decide
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [opposite,rowCheck]

theorem occurs (r : Item) (c : Column) : multiplicity r c = c.count r := by
  induction c with
  | nil => simp [multiplicity]
  | cons a c ih =>
    simp only [multiplicity,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq] at *
    rw [ih,add_comm]
    simp [hit,eq_comm]

theorem positive_items (f : Formula) : validItems (toWeights f) = true := by
  rw [validItems_iff]
  have mem : varItem (0,false) ∈ items f :=
    List.mem_dedup.mpr (List.mem_flatten.mpr ⟨opposite 0,List.mem_cons_self,List.mem_cons_self⟩)
  constructor
  · exact List.ne_nil_of_mem (List.mem_map_of_mem (f := fun r => digits
      ((columns f).map (multiplicity r))) mem)
  intro x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  obtain ⟨c,hc,ha⟩ := List.mem_flatten.mp (List.mem_dedup.mp hr)
  exact digits_pos ⟨_,List.mem_map_of_mem hc,by rw [occurs];exact List.count_pos_iff.mpr ha⟩

theorem sum_hits (r : Item) (l : List Item) :
    (l.map fun a => hit a r).sum = l.count r := by
  rw [← occurs]
  simp [multiplicity,hit,eq_comm]
  rfl

theorem count_unique (a : Item) (l : List Item) (hl : l.Nodup) (h : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => contradiction
  | cons r l ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hl
    simp only [List.count_cons,beq_iff_eq]
    by_cases e : r = a
    · subst r;rw [if_pos rfl,List.count_eq_zero_of_not_mem hn]
    rw [if_neg e,ih hnd ((List.mem_cons.mp h).resolve_left (Ne.symm e)),add_zero]

theorem totals (l : List Item) (c : Column) (hl : l.Nodup) :
    (l.map fun r => multiplicity r c).sum = countTrue (fun r => l.contains r) c := by
  induction c with
  | nil => simp [multiplicity,countTrue]
  | cons a c ih =>
    change (l.map (fun r => hit r a + multiplicity r c)).sum = _
    rw [List.sum_map_add,sum_hits,ih]
    simp only [countTrue,List.map_cons,List.sum_cons,List.contains_iff_mem]
    by_cases h : a ∈ l
    · rw [if_pos h];congr 1;exact count_unique _ _ hl h
    rw [if_neg h,List.count_eq_zero_of_not_mem h]

theorem complete_column (f : Formula) (c : Column) (hc : c ∈ columns f) :
    ((items f).map fun r => multiplicity r c).sum = c.length := by
  rw [totals (items f) c (List.nodup_dedup _)]
  have h (r : Item) (hr : r ∈ c) : (items f).contains r = true :=
    List.contains_iff_mem.mpr (List.mem_dedup.mpr (List.mem_flatten.mpr ⟨c,hc,hr⟩))
  have aux (l : Column) (hl : ∀ r ∈ l, (items f).contains r = true) :
      countTrue (fun r => (items f).contains r) l = l.length := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      obtain ⟨e,k⟩ := List.forall_mem_cons.mp hl
      simp only [countTrue,List.map_cons,List.sum_cons,e,if_true,List.length_cons] at *
      rw [ih k,add_comm]
  exact aux c h

theorem packed_balance (f : Formula) (ys : List Item) (hy : ys.Sublist (items f)) :
    2*(ys.map fun r => digits ((columns f).map (multiplicity r))).sum = (toWeights f).sum ↔
    ∀ c ∈ columns f, balanced (fun r => ys.contains r) c := by
  rw [toWeights,digits_balance _ _ _ _ hy
    (fun c hc => (complete_column f c hc).le.trans (small_columns f c hc))]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  rw [complete_column f c hc,totals _ _ ((List.nodup_dedup _).sublist hy)]
  rfl

theorem packed_iff (f : Formula) :
    partitionLang (toWeights f) ↔ ∃ p, ∀ c ∈ columns f, balanced p c := by
  constructor
  · rintro ⟨_,s,hs,he⟩
    obtain ⟨ys,hy,rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨_,(packed_balance f ys hy).mp (by simpa [acceptPair] using he)⟩
  · rintro ⟨p,hp⟩
    let ys := (items f).filter p
    have hy : ys.Sublist (items f) := List.filter_sublist
    refine ⟨positive_items f,_,hy.map (fun r => digits ((columns f).map (multiplicity r))),?_⟩
    simp only [acceptPair,Bool.false_eq_true,if_false,Bool.true_and,decide_eq_true_eq]
    rw [packed_balance f ys hy]
    intro c hc
    have he : countTrue (fun r => ys.contains r) c = countTrue p c := by
      unfold countTrue
      congr 1
      refine List.map_congr_left fun r hr => ?_
      have hr' : r ∈ items f := List.mem_dedup.mpr (List.mem_flatten.mpr ⟨c,hc,hr⟩)
      simp [ys,hr']
    unfold balanced
    rw [he]
    exact hp c hc

end Atlas.Discrepancy.BitModel.Pack
