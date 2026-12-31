import Atlas.BitCostProfile

/-! Instrumented rank elimination. Each comparison and matrix update emits
its own scalar operands. The rank counter is an arithmetic register. Table
indexing, ordering indices, and traversal of an index list are structural. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost Finset
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

namespace Post
variable {w m : ℕ} {xs ys : List Op} {α : Type*}

def Within (w : ℕ) (xs : List Op) := ∀ o ∈ xs, legal (w+1) o

theorem within_cons {o : Op} : Within w (o::xs) ↔ legal (w+1) o ∧ Within w xs :=
  List.forall_mem_cons

theorem within_nil : Within w [] := by simp [Within]

theorem Within.append (hx : Within w xs) (hy : Within w ys) :
    Within w (xs ++ ys) := List.forall_mem_append.mpr ⟨hx,hy⟩

theorem Within.mono (hx : Within m xs) (hw : m ≤ w) :
    Within w xs := fun o ho => legal_mono (Nat.succ_le_succ hw) o (hx o ho)

theorem within_expand {l : List α} {f : α → List Op} (h : ∀ i, Within w (f i)) :
    Within w (l.flatMap f) := by
  intro o ho
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ho
  exact h i o hi

theorem expansion_bound {l : List α} {f : α → List Op} {c : ℕ}
    (h : ∀ i, (f i).length ≤ c) : (l.flatMap f).length ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h i)

def enumeration (I : Type*) [Fintype I] [LinearOrder I] := (univ : Finset I).sort (· ≤ ·)

theorem enum_length : (enumeration I).length = Fintype.card I := by
  rw [enumeration,length_sort,card_univ]

theorem fits_of {x : ℚ} (hx : sized m x) (hm : m ≤ w) : fits (w+1) x :=
  guard_bit (sized_mono hm hx)

theorem fits_zero (w : ℕ) : fits (w+1) 0 := guard_bit (zero_size _)

theorem fits_one (w : ℕ) : fits (w+1) 1 := fits_of size_one (Nat.zero_le _)

def pivotTests (D : Data I P) (i : I) := (enumeration P).map fun j => Op.same (D.rows i j) 0

def elimOps (D : Data I P) (i : I) (j : P) : List Op :=
  (enumeration I).flatMap fun k => (enumeration P).flatMap fun l =>
    let q := D.rows k j / D.rows i j
    let y := q * D.rows i l
    [.quot (D.rows k j) (D.rows i j), .times q (D.rows i l), .minus (D.rows k l) y]

omit [Fintype I] [LinearOrder I] in
theorem pivotTests_length (D : Data I P) (i : I) :
    (pivotTests D i).length = Fintype.card P := by rw [pivotTests,List.length_map,enum_length]

theorem elim_length (D : Data I P) (i : I) (j : P) :
    (elimOps D i j).length ≤ 3*Fintype.card I*Fintype.card P := by
  rw [show 3*Fintype.card I*Fintype.card P = Fintype.card I*(Fintype.card P*3) by ring]
  unfold elimOps
  rw [← enum_length (I:=I),← enum_length (I:=P)]
  exact expansion_bound fun _ => expansion_bound fun _ => le_rfl

omit [Fintype I] [LinearOrder I] in
theorem pivotTests_legal {D : Data I P} (i : I) (h : encoded m D) (hw : m ≤ w) :
    Within w (pivotTests D i) := by
  intro o ho
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ho
  exact ⟨fits_of (h.1 i j) hw,fits_zero _⟩

theorem elim_legal {D : Data I P} (i : I) (j : P) (h : encoded m D)
    (hw : m+m+m ≤ w) : Within w (elimOps D i j) := by
  refine within_expand fun k => within_expand fun l => ?_
  have hf (r : I) (s : P) := fits_of (h.1 r s) (show m ≤ w by omega)
  have hq := size_div (h.1 k j) (h.1 i j)
  simp only [within_cons,
    and_true,legal,within_nil]
  exact ⟨⟨hf _ _,hf _ _⟩,⟨fits_of hq (by omega),hf _ _⟩,hf _ _,fits_of (size_mul hq (h.1 i l)) hw⟩

def rankRows : List I → Data I P → ℕ × List Op
  | [],_ => (0,[])
  | i::s,D =>
    let test := pivotTests D i
    if h : (pivotsQ D i).Nonempty then
      let j := (pivotsQ D i).min' h
      let z := rankRows s (eliminateQ D i j)
      (z.1+1,test ++ elimOps D i j ++ z.2 ++ [.natAdd z.1 1])
    else
      let z := rankRows s D
      (z.1,test ++ z.2)

theorem rankRows_spec (s : List I) (D : Data I P) :
    (rankRows s D).1 = rankLoop s D ∧ (rankRows s D).1 ≤ s.length ∧
    (rankRows s D).2.length ≤ s.length * rankCharge (Fintype.card I) (Fintype.card P) := by
  induction s generalizing D with
  | nil => simp [rankRows,rankLoop]
  | cons i s ih =>
    rw [rankRows,rankLoop,List.length_cons,Nat.succ_mul]
    dsimp only
    split
    · next h =>
      let j := (pivotsQ D i).min' h
      obtain ⟨a,b,c⟩ := ih (eliminateQ D i j)
      have d := elim_length D i j
      simp only [List.length_append,List.length_cons,List.length_nil,pivotTests_length]
      refine ⟨congrArg Nat.succ a,Nat.succ_le_succ b,?_⟩
      change Fintype.card P + (elimOps D i j).length + (rankRows s (eliminateQ D i j)).2.length + 1 ≤ _
      unfold rankCharge at *
      omega
    · obtain ⟨a,b,c⟩ := ih D
      simp only [List.length_append,pivotTests_length]
      refine ⟨a,by omega,?_⟩
      unfold rankCharge at *
      omega

theorem rankRows_legal {D F : Data I P} {B : ℕ} (hd : encoded B D) (hr : PivotReach D F)
    (s : List I) (hs : s.length ≤ Fintype.card I) (hn : Fintype.card I ≤ w)
    (hw : let M := pivotBits (Fintype.card I) (Fintype.card P) B; M+M+M ≤ w) :
    Within w (rankRows s F).2 := by
  induction s generalizing F with
  | nil => simp [rankRows,Within]
  | cons i s ih =>
    rw [List.length_cons] at hs
    have h := pivot_size hd hr
    have ht := pivotTests_legal i h (show pivotBits (Fintype.card I) (Fintype.card P) B ≤ w by
      dsimp only at hw;omega)
    rw [rankRows]
    dsimp only
    split
    · next hp =>
      let j := (pivotsQ F i).min' hp
      have e := hr.step i j (mem_filter.mp (min'_mem _ hp)).2
      have hz := ih e (by omega)
      refine ((ht.append (elim_legal i j h hw)).append hz).append ?_
      have a := (rankRows_spec s (eliminateQ F i j)).2.1
      have b := Nat.lt_two_pow_self (n:=w+1)
      simp only [within_cons,and_true,legal,within_nil]
      change (rankRows s (eliminateQ F i j)).1 < 2^(w+1) ∧ 1 < 2^(w+1)
      omega
    · exact ht.append (ih hr (by omega))

end Post
open Post

def rankLimit (n p : ℕ) := n * rankCharge n p

def rankWidth (n p B : ℕ) := n + 3*pivotBits n p B + 1

def rankRun (D : Data I P) := rankRows (enumeration I) D

theorem rank_run_spec (D : Data I P) :
    (rankRun D).1 = rankQ D ∧ (rankRun D).2.length ≤ rankLimit (Fintype.card I) (Fintype.card P) := by
  obtain ⟨a,_,b⟩ := rankRows_spec (enumeration I) D
  rw [enum_length] at b
  exact ⟨a,b⟩

theorem rank_run_legal {B : ℕ} {D : Data I P} (hD : encoded B D) :
    ∀ o ∈ (rankRun D).2, legal (rankWidth (Fintype.card I) (Fintype.card P) B) o :=
  rankRows_legal hD .start _ (le_of_eq enum_length) (Nat.le_add_right _ _) (by dsimp only;omega)

end Atlas.Discrepancy.Execution
