import Atlas.CutHardCost
import Atlas.CutHardScore

/-! Witness equivalence for the reduction from 3-SAT to unweighted
MAX-CUT. All maps are executable. A satisfying assignment colors the
auxiliary pair by the disjunction of the first two literals and its negation.
Conversely an arbitrary winning cut is first oriented at the false vertex. -/
namespace Atlas.Discrepancy.BitModel
namespace Cut

def valueOf (σ : ℕ → Bool) (l : Literal) := σ l.1 == l.2

theorem clause_bits (σ : ℕ → Bool) (c : Clause) :
    clauseSat σ c ↔ valueOf σ c.1 = true ∨ valueOf σ c.2.1 = true ∨
      valueOf σ c.2.2 = true := by
  simp [clauseSat,literal,valueOf]

def recover (f : Formula) (β : Coloring) : ℕ → Bool :=
  fun k => β (posV (slot (occurrences f) k))

theorem opposite_color {f : Formula} {β : Coloring}
    (hm : ∀ i < (occurrences f).length, edgeValue β (mates i) = 1)
    (l : Literal) (hl : l.1 ∈ occurrences f) :
    β (opposite (occurrences f) l) = !(valueOf (recover f β) l) := by
  let j := slot (occurrences f) l.1
  have h := hm j (slot_lt hl)
  change diffBit (β (posV j)) (β (negV j)) = 1 at h
  change β (if l.2 then negV j else posV j) = !(β (posV j) == l.2)
  cases l.2 <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    cases a : β (posV j) <;> cases b : β (negV j) <;> simp [a,b,diffBit] at *

theorem recovered_clause {f : Formula} {β : Coloring} (hz : β 0 = false)
    (h : target f ≤ score β (cutEdges f)) {c : Clause} (hc : c ∈ f) :
    clauseSat (recover f β) c := by
  obtain ⟨hm,hb⟩ := (score_test hz f).mp h
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hc
  have e := hb (c,i) ((indexed_spec _ _ _).mpr ⟨hi,ei⟩)
  obtain ⟨a,b,w⟩ := occurs hc
  rw [block_score hz,opposite_color hm c.1 a,opposite_color hm c.2.1 b,
    opposite_color hm c.2.2 w] at e
  exact (clause_bits _ _).mpr (pay_only_if _ _ _ _ _ _ _ _ e)

def lookupSlot (xs : List ℕ) (σ : ℕ → Bool) (i : ℕ) :=
  xs.any (fun x => decide (slot xs x = i) && σ x)

theorem lookup_slot {xs : List ℕ} (σ : ℕ → Bool) {q : ℕ} (hq : q ∈ xs) :
    lookupSlot xs σ (slot xs q) = σ q := by
  apply Bool.eq_iff_iff.mpr
  simp only [lookupSlot,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,e,t⟩
    exact slot_inj hx hq e ▸ t
  exact fun h => ⟨q,hq,rfl,h⟩

def localPaint (σ : ℕ → Bool) (c : Clause) : ℕ → Bool
  | 0 => valueOf σ c.1
  | 1 => valueOf σ c.2.1
  | 2 => valueOf σ c.2.2
  | 3 => !(valueOf σ c.1 || valueOf σ c.2.1)
  | _ => valueOf σ c.1 || valueOf σ c.2.1

def paint (σ : ℕ → Bool) (f : Formula) (v : ℕ) : Bool :=
  let xs := occurrences f
  let start := 2*xs.length+1
  if v = 0 then false
  else if v < start then
    let b := lookupSlot xs σ ((v-1)/2)
    if (v-1)%2 = 0 then b else !b
  else localPaint σ (f[(v-start)/5]?.getD default) ((v-start)%5)

theorem paint_zero (σ : ℕ → Bool) (f : Formula) : paint σ f 0 = false := by simp [paint]

theorem paint_pair (σ : ℕ → Bool) (f : Formula) (i : ℕ) (hi : i < (occurrences f).length) :
    paint σ f (posV i) = lookupSlot (occurrences f) σ i ∧
    paint σ f (negV i) = !(lookupSlot (occurrences f) σ i) := by
  unfold posV negV paint
  dsimp only
  rw [if_neg (by omega : 2*i+1 ≠ 0),if_neg (by omega : 2*i+2 ≠ 0),
    if_pos (by omega : 2*i+1 < 2*(occurrences f).length+1),
    if_pos (by omega : 2*i+2 < 2*(occurrences f).length+1),
    if_pos (by omega : (2*i+1-1)%2 = 0),if_neg (by omega : (2*i+2-1)%2 ≠ 0),
    show (2*i+1-1)/2 = i by omega,show (2*i+2-1)/2 = i by omega]
  trivial

theorem paint_mates (σ : ℕ → Bool) (f : Formula) (i : ℕ) (hi : i < (occurrences f).length) :
    edgeValue (paint σ f) (mates i) = 1 := by
  obtain ⟨a,b⟩ := paint_pair σ f i hi
  change diffBit (paint σ f (posV i)) (paint σ f (negV i)) = 1
  rw [a,b]
  cases lookupSlot (occurrences f) σ i <;> rfl

theorem paint_opposite (σ : ℕ → Bool) (f : Formula) (l : Literal) (hl : l.1 ∈ occurrences f) :
    paint σ f (opposite (occurrences f) l) = !(valueOf σ l) := by
  rw [opposite_color (paint_mates σ f) l hl]
  have h : recover f (paint σ f) l.1 = σ l.1 := by
    exact (paint_pair _ _ _ (slot_lt hl)).1.trans (lookup_slot _ hl)
  simp [valueOf,h]

theorem paint_clause (σ : ℕ → Bool) (f : Formula) (z : Clause × ℕ)
    (hz : z ∈ indexed f) (k : ℕ) (hk : k < 5) :
    paint σ f (origin (occurrences f) z.2 + k) = localPaint σ z.1 k := by
  obtain ⟨hi,hc⟩ := (indexed_spec _ _ _).mp hz
  unfold paint origin
  dsimp only
  let start := 2*(occurrences f).length+1
  rw [if_neg (by omega : start+5*z.2+k ≠ 0),if_neg (by omega : ¬start+5*z.2+k < start),
    show (start+5*z.2+k-start)/5 = z.2 by omega,
    show (start+5*z.2+k-start)%5 = k by omega,
    List.getElem?_eq_getElem hi,hc]
  rfl

theorem paint_score (σ : ℕ → Bool) (f : Formula) (hs : ∀ c ∈ f, clauseSat σ c) :
    target f ≤ score (paint σ f) (cutEdges f) := by
  refine (score_test (paint_zero σ f) f).mpr ⟨paint_mates _ _,?_⟩
  intro z hz
  have hc := (indexed_mem hz).1
  obtain ⟨a,b,w⟩ := occurs hc
  have P := paint_clause σ f z hz
  have P0 := P 0 (by decide)
  rw [Nat.add_zero] at P0
  rw [block_score (paint_zero _ _),paint_opposite σ f _ a,
    paint_opposite σ f _ b,paint_opposite σ f _ w,
    P0,P 1 (by decide),P 2 (by decide),P 3 (by decide),P 4 (by decide)]
  exact pay_yes _ _ _ ((clause_bits _ _).mp (hs _ hc))

theorem build_equiv (f : Formula) : threeSAT f ↔ cutLang (build f) := by
  rw [cut_iff]
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨paint σ f,paint_zero σ f,paint_score σ f h⟩
  rintro ⟨β,hz,h⟩
  exact ⟨recover f β,fun _ hc => recovered_clause hz h hc⟩

end Cut

theorem sat_reduces_cut : Reduces threeSAT cutLang :=
  ⟨Cut.build,Cut.build_cost,Cut.build_equiv⟩

end Atlas.Discrepancy.BitModel
