import Atlas.Complexity
import Atlas.Search
import Atlas.RoundingExtensions

/-! Binary PARTITION verifiers and a common unary-input algorithm for
the balanced-slice and rank-one cases. -/
namespace Atlas.Discrepancy.BitModel
open Finset
variable {A B C : Type} [Wire A] [Wire B] [Wire C]

theorem Fast.out₁ {f : A → B × C} (h : Fast f) : Fast (fun a => (f a).1) :=
  h.thenDo (.prim .fst)
theorem Fast.out₂ {f : A → B × C} (h : Fast f) : Fast (fun a => (f a).2) :=
  h.thenDo (.prim .snd)
theorem Fast.length {f : A → List B} (h : Fast f) : Fast (fun a => (f a).length) :=
  h.thenDo (.prim .len)
theorem Fast.sumOf {f : A → List ℕ} (h : Fast f) : Fast (fun a => (f a).sum) :=
  h.thenDo (.prim .sum)
theorem Fast.listJoin {f g : A → List B} (h : Fast f) (k : Fast g) :
    Fast (fun a => f a ++ g a) :=
  (h.zipOut k).thenDo (.prim .join)
theorem Fast.listZip {f : A → List B} {g : A → List C} (h : Fast f) (k : Fast g) :
    Fast (fun a => (f a).zip (g a)) :=
  (h.zipOut k).thenDo (.prim .zip)
theorem Fast.scanAll {f : A → Bool} (hf : Fast f) :
    Fast (fun xs : List A => xs.all f) := by
  convert hf.mapList.thenDo (.prim .all) using 1
  funext xs
  simp
theorem Fast.scanAny {f : A → Bool} (hf : Fast f) :
    Fast (fun xs : List A => xs.any f) := by
  convert hf.negate.scanAll.negate using 1
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e,ih]
theorem Fast.fixed (b : B) : Fast (fun _ : A => b) := .prim (.const _)

def validItems (xs : List ℕ) := decide (1 ≤ xs.length) && xs.all (fun x => decide (1 ≤ x))

theorem validItems_fast : Fast validItems :=
  ((Fast.fixed 1).compare (.prim .len)).both (((Fast.fixed 1).compare (.prim .copy)).scanAll)

theorem validItems_iff (xs : List ℕ) :
    validItems xs = true ↔ xs ≠ [] ∧ ∀ x ∈ xs, 0 < x := by
  simp [validItems,List.all_eq_true,Nat.succ_le_iff,List.length_pos_iff]

def subseq (xs : List ℕ) (b : List Bool) :=
  ((xs.zip b).filter Prod.snd).map Prod.fst

theorem subseq_fast : Fast (fun p : List ℕ × List Bool => subseq p.1 p.2) :=
  ((Fast.prim .zip).thenDo (Fast.prim .snd).filterList).thenDo (Fast.prim .fst).mapList

theorem subseq_cons (x : ℕ) (xs : List ℕ) (b : Bool) (bs : List Bool) :
    subseq (x::xs) (b::bs) = if b then x :: subseq xs bs else subseq xs bs := by
  cases b <;> simp [subseq]

theorem subseq_append (xs ys : List ℕ) (a b : List Bool) (h : xs.length = a.length) :
    subseq (xs++ys) (a++b) = subseq xs a ++ subseq ys b := by
  simp [subseq,List.zip_append h]

theorem subseq_sublist (xs : List ℕ) (b : List Bool) : (subseq xs b).Sublist xs := by
  induction xs generalizing b with
  | nil => simp [subseq]
  | cons x xs ih =>
    cases b with
    | nil => simp [subseq]
    | cons a b =>
      rw [subseq_cons]
      cases a
      · exact (ih b).cons _
      · exact (ih b).cons₂ _

theorem sublist_mask {xs ys : List ℕ} (h : ys.Sublist xs) :
    ∃ b : List Bool, b.length = xs.length ∧ subseq xs b = ys := by
  induction h with
  | slnil => exact ⟨[],rfl,rfl⟩
  | cons x h ih =>
    obtain ⟨b,hb,hc⟩ := ih
    exact ⟨false::b,by simp [hb],by simp [subseq_cons,hc]⟩
  | cons₂ x h ih =>
    obtain ⟨b,hb,hc⟩ := ih
    exact ⟨true::b,by simp [hb],by simp [subseq_cons,hc]⟩

/-- With flag false use only the weight equation. With flag true also
require equal cardinalities. -/
def acceptPair (flag : Bool) (xs : List ℕ) (p : ℕ × ℕ) :=
  (if flag then decide (2*p.1 = xs.length) else true) &&
    decide (2*p.2 = xs.sum)

def splitYes (flag : Bool) (xs : List ℕ) :=
  validItems xs = true ∧ ∃ ys : List ℕ, ys.Sublist xs ∧ acceptPair flag xs (ys.length,ys.sum) = true

def partitionLang := splitYes false

theorem acceptPair_fast (flag : Bool) :
    Fast (fun a : List ℕ × (ℕ × ℕ) => acceptPair flag a.1 a.2) := by
  have a : Fast (fun a : List ℕ × (ℕ × ℕ) => a.1) := .prim .fst
  have b : Fast (fun a : List ℕ × (ℕ × ℕ) => a.2) := .prim .snd
  exact ((Fast.fixed flag).branchOn (((Fast.fixed 2).mul b.out₁).same a.length) (.fixed true)).both
    (((Fast.fixed 2).mul b.out₂).same a.sumOf)

def verifySplit (flag : Bool) (u : List ℕ × List Bool) : Bool :=
  let ys := subseq u.1 u.2
  validItems u.1 && acceptPair flag u.1 (ys.length, ys.sum)

theorem verifySplit_fast (flag : Bool) : Fast (verifySplit flag) :=
  ((Fast.prim .fst).thenDo validItems_fast).both
    (((Fast.prim .fst).zipOut (subseq_fast.length.zipOut subseq_fast.sumOf)).thenDo
      (acceptPair_fast flag))

theorem split_membership (flag : Bool) : InNP (splitYes flag) := by
  refine ⟨_,_,.var,verifySplit_fast flag,fun xs => ?_⟩
  constructor
  · rintro ⟨hv,ys,hy,he⟩
    obtain ⟨b,hb,e⟩ := sublist_mask hy
    exact ⟨b,hb.le.trans (width_len xs),by simpa only [verifySplit,hv,e,Bool.true_and] using he⟩
  · rintro ⟨b,_,h⟩
    obtain ⟨hv,he⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨hv,_,subseq_sublist xs b,he⟩

def tableStep (u : List (ℕ × ℕ) × List Bool) : List (ℕ × ℕ) :=
  (u.1 ++ u.1.map (fun (p : ℕ × ℕ) => (p.1 + 1,p.2 + u.2.length))).dedup

def table (z : List (ℕ × ℕ)) (xs : List (List Bool)) :=
  xs.foldr (fun x t => tableStep (t,x)) z

theorem tableStep_fast : Fast tableStep := by
  have a : Fast (fun a : List (ℕ × ℕ) × List Bool => a.1) := .prim .fst
  have b : Fast (fun a : List (ℕ × ℕ) × List Bool => a.2) := .prim .snd
  have k : Fast (fun a : ℕ × (ℕ × ℕ) => a.2) := .prim .snd
  have e := (k.out₁.add (.fixed 1)).zipOut (k.out₂.add (.prim .fst))
  exact (a.listJoin ((b.length.zipOut a).thenDo e.each)).thenDo (.prim .distinct)

theorem table_iff (z : List (ℕ × ℕ)) (xs : List (List Bool)) (p : ℕ × ℕ) :
    p ∈ table z xs ↔ ∃ u ∈ z, ∃ ys : List ℕ, ys.Sublist (xs.map List.length) ∧
      (u.1 + ys.length,u.2 + ys.sum) = p := by
  induction xs generalizing p with
  | nil =>
    simp [table]
  | cons x xs ih =>
    change p ∈ tableStep (table z xs,x) ↔ _
    simp only [tableStep,List.mem_dedup,List.mem_append,List.mem_map,List.map_cons]
    constructor
    · rintro (hp | ⟨a,ha,rfl⟩)
      · obtain ⟨u,hu,ys,hy,e⟩ := (ih p).mp hp
        exact ⟨u,hu,ys,hy.cons _,e⟩
      · obtain ⟨u,hu,ys,hy,rfl⟩ := (ih a).mp ha
        exact ⟨u,hu,x.length::ys,hy.cons₂ _, by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩
    · rintro ⟨u,hu,ys,hy,rfl⟩
      cases hy with
      | cons _ h => exact Or.inl ((ih _).mpr ⟨u,hu,_,h,rfl⟩)
      | cons₂ _ h =>
        exact Or.inr ⟨_,(ih _).mpr ⟨u,hu,_,h,rfl⟩,by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩

theorem unary_sum_bound (xs : List (List Bool)) :
    (xs.map List.length).sum ≤ width xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,width_cons,width_mask]
    omega

theorem table_count (z : List (ℕ × ℕ)) (xs : List (List Bool)) :
    (table z xs).length ≤ width (z,xs) * ((width (z,xs)+1) * (width (z,xs)+1)) := by
  let n := width (z,xs)
  have hz : z.length ≤ n := by unfold n;rw [width_pair];have := width_len z;omega
  have hx : width xs ≤ n := by unfold n;rw [width_pair];omega
  by_cases e : xs = []
  · subst xs
    change z.length ≤ n * ((n+1)*(n+1))
    exact hz.trans (Nat.le_mul_of_pos_right n (by positivity))
  have nodup : (table z xs).Nodup := by
    cases xs with
    | nil => contradiction
    | cons x xs => exact List.nodup_dedup _
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun u => (u.1.1+u.2.1,u.1.2+u.2.2)
  have sub : (table z xs).toFinset ⊆
      (z.toFinset ×ˢ (range (n+1) ×ˢ range (n+1))).image f := by
    intro p hp
    obtain ⟨u,hu,ys,hy,rfl⟩ := (table_iff z xs _).mp (List.mem_toFinset.mp hp)
    have h1 := hy.length_le
    rw [List.length_map] at h1
    have h2 := hy.sum_le_sum (fun _ _ => Nat.zero_le _)
    refine mem_image.mpr ⟨(u,(ys.length,ys.sum)),mem_product.mpr
      ⟨List.mem_toFinset.mpr hu,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩,rfl⟩
    · exact Nat.lt_succ_of_le (h1.trans ((width_len xs).trans hx))
    · exact Nat.lt_succ_of_le (h2.trans ((unary_sum_bound xs).trans hx))
  rw [← List.toFinset_card_of_nodup nodup]
  apply le_trans ((card_le_card sub).trans card_image_le)
  rw [card_product, card_product,card_range]
  exact Nat.mul_le_mul_right _ (z.toFinset_card_le.trans hz)

def tableSize (n : ℕ) := n * ((n+1)*(n+1)) * (6*n+8) + 1

theorem table_size_poly : Poly tableSize := by
  have r := Poly.var.plus (.const 1)
  exact ((Poly.var.times (r.times r)).times (((Poly.const 6).times .var).plus (.const 8))).plus
    (.const 1)

theorem table_size (z : List (ℕ × ℕ)) (xs : List (List Bool)) :
    width (table z xs) ≤ tableSize (width (z,xs)) := by
  let n := width (z,xs)
  refine (width_bound _ (6*n+7) ?_).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (table_count z xs)) _)
  intro p hp
  obtain ⟨⟨a,b⟩,hu,ys,hy,rfl⟩ := (table_iff z xs _).mp hp
  have he : width z + width xs = n := (width_pair z xs).symm
  have hw := width_elem hu
  have h1 := hy.length_le
  rw [List.length_map] at h1
  have h2 := hy.sum_le_sum (fun _ _ => Nat.zero_le _)
  have h3 := width_len xs
  have h4 := unary_sum_bound xs
  have h5 := size_add a ys.length
  have h6 := size_add b ys.sum
  have h7 := size_linear ys.sum
  have h8 := size_linear ys.length
  simp only [width_pair,width_num] at hw ⊢
  omega

theorem table_fast : Fast (fun xs => table [(0,0)] xs) :=
  ((Fast.fixed [(0,0)]).zipOut (.prim .copy)).thenDo
    (tableStep_fast.scanList table_size_poly table_size)

def unaryDecision (flag : Bool) (xs : List (List Bool)) :=
  validItems (xs.map List.length) &&
    (table [(0,0)] xs).any (acceptPair flag (xs.map List.length))

theorem unaryDecision_fast (flag : Bool) : Fast (unaryDecision flag) := by
  have w : Fast (fun xs : List (List Bool) => xs.map List.length) := (Fast.prim .len).mapList
  have a := ((acceptPair_fast flag).each).thenDo
    ((Fast.prim (Basic.copy (A := Bool))).scanAny)
  have a' : Fast (fun u : List ℕ × List (ℕ × ℕ) => u.2.any (acceptPair flag u.1)) := by
    convert a using 1
    funext u
    simp [Function.comp_def]
  exact (w.thenDo validItems_fast).both ((w.zipOut table_fast).thenDo a')

theorem split_pseudo (flag : Bool) : Pseudo (splitYes flag) := by
  refine ⟨_,unaryDecision_fast flag,fun xs => ?_⟩
  simp only [unaryDecision,Bool.and_eq_true,List.any_eq_true,table_iff,
    List.mem_singleton,exists_eq_left,zero_add,splitYes]
  constructor
  · rintro ⟨h,p,⟨ys,hys,rfl⟩,e⟩
    exact ⟨h,ys,hys,e⟩
  · rintro ⟨h,ys,hys,e⟩
    exact ⟨h,_,⟨ys,hys,rfl⟩,e⟩

end Atlas.Discrepancy.BitModel
