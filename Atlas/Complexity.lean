import Mathlib.Data.Nat.Size
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bit computation model for the complexity results.

Inputs are typed strings with a prefix-free binary format. The programs below
are a uniform algebra of operations on strings, products and lists. Every
elementary operation is charged quadratically in its bit traffic, covering
scans, copying and schoolbook arithmetic. Iterations are clocked by the length
of an explicitly produced list, with an explicit polynomial size invariant.
The model is independent of Mathlib's TM2 interpreter. -/
namespace Atlas.Discrepancy.BitModel

class Wire (A : Type) where
  encode : A → List Bool
  separate : ∀ {x y : A} {u v : List Bool}, encode x ++ u = encode y ++ v → x = y ∧ u = v

open Wire
variable {A B C : Type} [Wire A] [Wire B] [Wire C]

def width (x : A) := (encode x).length

theorem unique_code : Function.Injective (encode : A → List Bool) := fun _ _ h =>
  (separate (u := []) (v := []) (by rw [h])).1

instance boolCode : Wire Bool where
  encode b := [b]
  separate := by intro x y u v h; exact List.cons.inj h

instance pairCode : Wire (A × B) where
  encode p := encode p.1 ++ encode p.2
  separate := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ u v e
    simp only [List.append_assoc] at e
    obtain ⟨rfl,h⟩ := separate e
    obtain ⟨rfl,rfl⟩ := separate h
    exact ⟨rfl,rfl⟩

def listCode : List A → List Bool
  | [] => [false]
  | x :: xs => true :: (encode x ++ listCode xs)

instance seqCode : Wire (List A) where
  encode := listCode
  separate := by
    intro xs
    induction xs with
    | nil =>
      intro ys u v h
      cases ys <;> simp [listCode] at h ⊢
      exact h
    | cons x xs ih =>
      intro ys u v h
      cases ys with
      | nil => simp [listCode] at h
      | cons y ys =>
        simp only [listCode,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
        obtain ⟨rfl,e⟩ := separate h
        obtain ⟨rfl,rfl⟩ := ih e
        exact ⟨rfl,rfl⟩

theorem unpack_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | z => simp
  | f b n h ih => rw [Nat.bits_append_bit _ _ h,List.foldr_cons,ih]

instance natCode : Wire ℕ where
  encode n := encode n.bits
  separate := by
    intro x y u v h
    obtain ⟨e,h'⟩ := separate h
    have he := congrArg (fun xs : List Bool => xs.foldr Nat.bit 0) e
    exact ⟨by simpa only [unpack_bits] using he,h'⟩

@[simp] theorem width_bool (b : Bool) : width b = 1 := rfl
@[simp] theorem width_pair (a : A) (b : B) : width (a,b) = width a + width b :=
  List.length_append
@[simp] theorem width_nil : width ([] : List A) = 1 := rfl
@[simp] theorem width_cons (x : A) (xs : List A) :
    width (x::xs) = width x + width xs + 1 := by
  change (true :: (encode x ++ listCode xs)).length = _
  rw [List.length_cons,List.length_append]
  rfl

theorem width_mask (xs : List Bool) : width xs = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [width_cons,width_bool,ih,List.length_cons]; omega

@[simp] theorem width_num (x : ℕ) : width x = 2 * x.size + 1 := by
  change width x.bits = _
  rw [width_mask,Nat.size_eq_bits_len]

theorem width_elem {xs : List A} {x : A} (h : x ∈ xs) : width x ≤ width xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [width_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem width_len (xs : List A) : xs.length ≤ width xs := by
  induction xs <;> simp only [width_nil,width_cons,List.length_cons,List.length_nil] <;> omega

theorem width_bound (xs : List A) (n : ℕ) (h : ∀ x ∈ xs, width x ≤ n) :
    width xs ≤ xs.length * (n+1) + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    rw [width_cons,List.length_cons,Nat.succ_mul]
    omega

theorem width_pair_list (xs : List A) (ys : List B) :
    width (xs.zip ys) ≤ width xs + width ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,width_cons,width_pair]
      have := ih ys
      omega

theorem width_append (xs ys : List A) :
    width (xs ++ ys) + 1 = width xs + width ys := by
  induction xs with
  | nil => simp;omega
  | cons x xs ih => rw [List.cons_append,width_cons,width_cons];omega

theorem width_flatten (xs : List (List A)) : width xs.flatten ≤ width xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.flatten_cons,width_cons]
    have := width_append x xs.flatten
    omega

theorem size_add (a b : ℕ) : (a+b).size ≤ a.size+b.size+1 := by
  apply Nat.size_le.mpr
  have h : a < 2^(a.size+b.size) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h' : b < 2^(a.size+b.size) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ];omega

theorem size_mul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_sum (xs : List ℕ) : xs.sum.size ≤ width xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,width_cons,width_num]
    exact (size_add x xs.sum).trans (by omega)

theorem size_linear (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

/-- Syntactic natural polynomials with nonnegative coefficients. -/
inductive Poly : (ℕ → ℕ) → Prop
  | var : Poly (fun n => n)
  | const (c : ℕ) : Poly (fun _ => c)
  | plus {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | times {f g} : Poly f → Poly g → Poly (fun n => f n * g n)

theorem Poly.mono {p} (hp : Poly p) : Monotone p := by
  induction hp with
  | var => exact monotone_id
  | const => exact monotone_const
  | plus _ _ a b => exact fun _ _ h => Nat.add_le_add (a h) (b h)
  | times _ _ a b => exact fun _ _ h => Nat.mul_le_mul (a h) (b h)

theorem Poly.subst {p q} (hp : Poly p) (hq : Poly q) : Poly (fun n => p (q n)) := by
  induction hp with
  | var => exact hq
  | const => exact .const _
  | plus _ _ a b => exact a.plus b
  | times _ _ a b => exact a.times b

theorem width_subsequence {xs ys : List A} (h : xs.Sublist ys) : width xs ≤ width ys := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [width_cons];omega
  | cons₂ _ _ ih => rw [width_cons,width_cons];omega

/-- The primitive set is fixed. No arbitrary functions may be used as
unit-cost instructions. All operations are on finite bit strings. -/
inductive Basic : {A B : Type} → [Wire A] → [Wire B] → (A → B) → Prop
  | copy {A : Type} [Wire A] : Basic (fun x : A => x)
  | const {A : Type} [Wire A] {B : Type} [Wire B] (b : B) : Basic (fun _ : A => b)
  | fst {A : Type} [Wire A] {B : Type} [Wire B] : Basic (fun x : A × B => x.1)
  | snd {A : Type} [Wire A] {B : Type} [Wire B] : Basic (fun x : A × B => x.2)
  | ite {A : Type} [Wire A] : Basic (fun x : Bool × A × A => if x.1 then x.2.1 else x.2.2)
  | eq {A : Type} [Wire A] [DecidableEq A] : Basic (fun x : A × A => decide (x.1 = x.2))
  | le : Basic (fun x : ℕ × ℕ => decide (x.1 ≤ x.2))
  | add : Basic (fun x : ℕ × ℕ => x.1 + x.2)
  | mul : Basic (fun x : ℕ × ℕ => x.1 * x.2)
  | sub : Basic (fun x : ℕ × ℕ => x.1 - x.2)
  | len {A : Type} [Wire A] : Basic (fun xs : List A => xs.length)
  | single {A : Type} [Wire A] : Basic (fun x : A => [x])
  | join {A : Type} [Wire A] : Basic (fun x : List A × List A => x.1 ++ x.2)
  | zip {A : Type} [Wire A] {B : Type} [Wire B] : Basic (fun x : List A × List B => x.1.zip x.2)
  | flatten {A : Type} [Wire A] : Basic (fun xs : List (List A) => xs.flatten)
  | sum : Basic (fun xs : List ℕ => xs.sum)
  | all : Basic (fun xs : List Bool => xs.all id)
  | pick : Basic (fun x : List Bool × ℕ => x.1[x.2]?.getD false)
  | pop {A : Type} [Wire A] : Basic (fun xs : List A => xs.tail)
  | read {A : Type} [Wire A] : Basic (fun x : List A × A => x.1.headD x.2)
  | distinct {A : Type} [Wire A] [DecidableEq A] : Basic (fun x : List A => x.dedup)
  | ranks {A : Type} [Wire A] : Basic (fun x : List A => List.range x.length)

theorem Basic.expansion {f : A → B} (h : Basic f) :
    ∃ p, Poly p ∧ ∀ x, width (f x) ≤ p (width x) := by
  cases h with
  | const b => exact ⟨_,.const (width b),fun _ => le_rfl⟩
  | copy => exact ⟨_,.var,fun _ => le_rfl⟩
  | fst => exact ⟨_,.var,fun ⟨_,_⟩ => by rw [width_pair];apply Nat.le_add_right⟩
  | snd => exact ⟨_,.var,fun ⟨_,_⟩ => by rw [width_pair];apply Nat.le_add_left⟩
  | ite =>
    refine ⟨_,.var,?_⟩
    rintro ⟨x,y,z⟩
    cases x <;> simp only [Bool.false_eq_true,if_true,if_false,width_pair] <;> omega
  | eq | le | all | pick => exact ⟨_,.const 1,fun _ => le_rfl⟩
  | add =>
    refine ⟨_,Poly.var.plus (.const 1),?_⟩
    rintro ⟨x,y⟩
    simp only [width_pair,width_num]
    have := size_add x y
    omega
  | mul =>
    refine ⟨_,.var,?_⟩
    rintro ⟨x,y⟩
    simp only [width_pair,width_num]
    have := size_mul x y
    omega
  | sub =>
    refine ⟨_,.var,?_⟩
    rintro ⟨x,y⟩
    simp only [width_pair,width_num]
    have := Nat.size_le_size (Nat.sub_le x y)
    omega
  | len =>
    refine ⟨_,((Poly.const 2).times .var).plus (.const 1),fun xs => ?_⟩
    simp only [width_num]
    have := (size_linear xs.length).trans (width_len xs)
    omega
  | single =>
    refine ⟨_,Poly.var.plus (.const 2),fun x => ?_⟩
    rw [width_cons,width_nil]
  | join =>
    refine ⟨_,.var,?_⟩
    rintro ⟨x,y⟩
    simp only [width_pair]
    have := width_append x y;omega
  | zip => exact ⟨_,.var,fun ⟨x,y⟩ => by rw [width_pair];exact width_pair_list x y⟩
  | flatten => exact ⟨_,.var,width_flatten⟩
  | sum =>
    refine ⟨_,((Poly.const 2).times .var).plus (.const 1),fun xs => ?_⟩
    simp only [width_num];have := size_sum xs;omega
  | pop =>
    refine ⟨_,.var,fun xs => ?_⟩
    cases xs <;> simp; omega
  | read =>
    refine ⟨_,.var,?_⟩
    rintro ⟨xs,y⟩
    cases xs <;> simp; omega
  | distinct => exact ⟨_,.var,fun xs => width_subsequence (List.dedup_sublist xs)⟩
  | ranks =>
    refine ⟨_,(Poly.var.times (((Poly.const 2).times .var).plus (.const 2))).plus (.const 1),
      fun xs => ?_⟩
    refine (width_bound _ (2*width xs+1) ?_).trans ?_
    · intro i hi
      rw [width_num]
      have := (size_linear i).trans ((List.mem_range.mp hi).le.trans (width_len xs))
      omega
    rw [List.length_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (width_len xs)) _


def scanCost (f : A × B → A) (t : A × B → ℕ) (z : A) : List B → ℕ
  | [] => width z + 1
  | x :: xs => scanCost f t z xs + t (xs.foldr (fun b a => f (a,b)) z,x) + width x + 1

/-- Proof-relevant time is indexed alongside the function. Sequential
composition adds the actual two charges. In a scan, the growth condition
must hold for every initial accumulator and every finite suffix. -/
inductive Runs : {A B : Type} → [Wire A] → [Wire B] → (A → B) → (A → ℕ) → Prop
  | atom {A B : Type} [Wire A] [Wire B] {f : A → B} (h : Basic f) :
      Runs f (fun x => (width x + width (f x) + 1)^2)
  | comp {A B C : Type} [Wire A] [Wire B] [Wire C] {f : A → B} {g : B → C} {u v} :
      Runs f u → Runs g v → Runs (fun x => g (f x)) (fun x => u x + v (f x))
  | pair {A B C : Type} [Wire A] [Wire B] [Wire C] {f : A → B} {g : A → C} {u v} :
      Runs f u → Runs g v →
      Runs (fun x => (f x,g x)) (fun x => u x + v x + width x + width (f x) + width (g x))
  | each {A B C : Type} [Wire A] [Wire B] [Wire C] {f : A × B → C} {u} :
      Runs f u → Runs (fun x : A × List B => x.2.map (fun b => f (x.1,b)))
        (fun x => (x.2.map (fun b => u (x.1,b) + width (x.1,b) + width (f (x.1,b)) + 1)).sum +
          width x)
  | scan {A B : Type} [Wire A] [Wire B] {f : A × B → A} {u p} :
      Runs f u → Poly p →
      (∀ (z : A) (ys : List B), width (ys.foldr (fun b a => f (a,b)) z) ≤ p (width (z,ys))) →
      Runs (fun x : A × List B => x.2.foldr (fun b a => f (a,b)) x.1)
        (fun x => scanCost f u x.1 x.2)

def Fast (f : A → B) : Prop := ∃ t, Runs f t

def Budget (f : A → B) (t : A → ℕ) :=
  ∃ p, Poly p ∧ ∀ x, t x + width (f x) ≤ p (width x)

omit [Wire A] in
theorem width_map_cost (xs : List A) (t : A → ℕ) (M : ℕ) (h : ∀ a ∈ xs, t a ≤ M) :
    (xs.map t).sum ≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun a ha => h a (by simp [ha]))) (h x (by simp))

theorem each_bound (f : A × B → C) (u : A × B → ℕ) (h : Budget f u) :
    Budget (fun x : A × List B => x.2.map (fun b => f (x.1,b)))
      (fun x => (x.2.map (fun b => u (x.1,b) + width (x.1,b) + width (f (x.1,b)) + 1)).sum +
        width x) := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨_,((Poly.var.times ((hp.plus .var).plus (.const 1))).plus .var).plus
    ((Poly.var.times (hp.plus (.const 1))).plus (.const 1)),?_⟩
  rintro ⟨a,xs⟩
  have hw : xs.length ≤ width (a,xs) := by rw [width_pair];have := width_len xs;omega
  have le (b : B) (hb' : b ∈ xs) : width (a,b) ≤ width (a,xs) := by
    rw [width_pair,width_pair]
    exact Nat.add_le_add_left (width_elem hb') _
  have hb' (b : B) (hy : b ∈ xs) : u (a,b) + width (f (a,b)) ≤ p (width (a,xs)) :=
    (hb _).trans (hp.mono (le b hy))
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    refine (width_map_cost _ _ (p (width (a,xs)) + width (a,xs) + 1) ?_).trans
      (Nat.mul_le_mul_right _ hw)
    intro b hy
    have := hb' b hy
    have := le b hy
    dsimp only
    omega
  · refine (width_bound _ (p (width (a,xs))) ?_).trans ?_
    · intro c hc
      obtain ⟨b,hy,rfl⟩ := List.mem_map.mp hc
      exact le_trans (Nat.le_add_left _ _) (hb' b hy)
    · rw [List.length_map]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _

theorem scan_bound (f : A × B → A) (u : A × B → ℕ) (h : Budget f u)
    (p : ℕ → ℕ) (hp : Poly p)
    (hsize : ∀ (z : A) (ys : List B),
      width (ys.foldr (fun b a => f (a,b)) z) ≤ p (width (z,ys))) :
    Budget (fun x : A × List B => x.2.foldr (fun b a => f (a,b)) x.1)
      (fun x => scanCost f u x.1 x.2) := by
  obtain ⟨q,hq,hb⟩ := h
  let r := fun n => q (p n + n) + n + 1
  have hr : Poly r := ((hq.subst (hp.plus .var)).plus .var).plus (.const 1)
  refine ⟨_,(((Poly.var.times hr).plus .var).plus (.const 1)).plus hp,?_⟩
  rintro ⟨a,xs⟩
  let n := width (a,xs)
  have hs (ys : List B) (hyl : width (a,ys) ≤ n) :
      scanCost f u a ys ≤ ys.length * r n + n + 1 := by
    induction ys with
    | nil => simp only [scanCost,List.length_nil,zero_mul,zero_add]
             rw [width_pair] at hyl
             omega
    | cons b ys ih =>
      have le : width (a,ys) ≤ n := by rw [width_pair,width_cons] at hyl;rw [width_pair];omega
      have hy := ih le
      have l : width b ≤ n := by rw [width_pair,width_cons] at hyl;omega
      let z := ys.foldr (fun b a => f (a,b)) a
      have e : width z ≤ p n := (hsize _ _).trans (hp.mono le)
      have j : width (z,b) ≤ p n + n := by rw [width_pair];exact Nat.add_le_add e l
      have hu : u (z,b) ≤ q (p n + n) :=
        le_trans (Nat.le_add_right _ _) ((hb _).trans (hq.mono j))
      rw [scanCost,List.length_cons,Nat.succ_mul]
      change scanCost f u a ys + u (z,b) + width b + 1 ≤ _ + r n + n + 1
      have he : r n = q (p n + n) + n + 1 := rfl
      omega
  refine Nat.add_le_add ((hs xs le_rfl).trans ?_) (hsize _ _)
  have hlen : xs.length ≤ n := (width_len xs).trans (by unfold n;rw [width_pair];omega)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) n) 1

theorem Runs.bound {f : A → B} {t} (h : Runs f t) : Budget f t := by
  induction h with
  | atom h =>
    obtain ⟨p,hp,hw⟩ := h.expansion
    have he := (Poly.var.plus hp).plus (.const 1)
    refine ⟨_,(he.times he).plus hp,fun x => Nat.add_le_add ?_ (hw x)⟩
    simp only [sq]
    have e := Nat.add_le_add_right (Nat.add_le_add_left (hw x) (width x)) 1
    exact Nat.mul_le_mul e e
  | comp _ _ a b =>
    obtain ⟨p,hp,hw⟩ := a
    obtain ⟨q,hq,hq'⟩ := b
    refine ⟨_,hp.plus (hq.subst hp),fun x => ?_⟩
    rw [add_assoc]
    exact Nat.add_le_add (le_trans (Nat.le_add_right _ _) (hw x))
      ((hq' _).trans (hq.mono (le_trans (Nat.le_add_left _ _) (hw x))))
  | pair _ _ a b =>
    obtain ⟨p,hp,hw⟩ := a
    obtain ⟨q,hq,hq'⟩ := b
    refine ⟨_,(((hp.plus hp).plus hq).plus hq).plus .var,fun x => ?_⟩
    simp only [width_pair]
    have := hw x
    have := hq' x
    omega
  | each _ a => exact each_bound _ _ a
  | scan _ hp hs a => exact scan_bound _ _ a _ hp hs

theorem Fast.bit_bound {f : A → B} (h : Fast f) :
    ∃ t p, Runs f t ∧ Poly p ∧ ∀ x, t x + width (f x) ≤ p (width x) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨p,hp,hb⟩ := ht.bound
  exact ⟨t,p,ht,hp,hb⟩


theorem Fast.prim {f : A → B} (h : Basic f) : Fast f := ⟨_,.atom h⟩

theorem Fast.thenDo {f : A → B} {g : B → C} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => g (f x)) := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,h'⟩ := hg
  exact ⟨_,.comp h h'⟩

theorem Fast.zipOut {f : A → B} {g : A → C} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x,g x)) := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,h'⟩ := hg
  exact ⟨_,.pair h h'⟩

theorem Fast.scanList {f : A × B → A} {p} (hf : Fast f) (hp : Poly p)
    (h : ∀ (z : A) (ys : List B), width (ys.foldr (fun b a => f (a,b)) z) ≤ p (width (z,ys))) :
    Fast (fun x : A × List B => x.2.foldr (fun b a => f (a,b)) x.1) := by
  obtain ⟨_,r⟩ := hf
  exact ⟨_,.scan r hp h⟩

theorem Fast.each {f : A × B → C} (hf : Fast f) :
    Fast (fun x : A × List B => x.2.map (fun b => f (x.1,b))) := by
  obtain ⟨_,r⟩ := hf
  exact ⟨_,.each r⟩

theorem Fast.mapList {f : A → B} (hf : Fast f) : Fast (fun xs : List A => xs.map f) :=
  ((Fast.prim (.const true)).zipOut (.prim .copy)).thenDo
    (((Fast.prim (.snd (A := Bool))).thenDo hf).each)

theorem Fast.branchOn {c : A → Bool} {f g : A → B} (hc : Fast c) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if c x then f x else g x) :=
  (hc.zipOut (hf.zipOut hg)).thenDo (.prim .ite)

theorem Fast.both {c d : A → Bool} (hc : Fast c) (hd : Fast d) :
    Fast (fun x => c x && d x) := by
  convert hc.branchOn hd (.prim (.const false)) using 1
  funext x
  cases c x <;> rfl

theorem Fast.negate {c : A → Bool} (hc : Fast c) :
    Fast (fun x => !(c x)) := by
  convert hc.branchOn (.prim (.const false)) (.prim (.const true)) using 1
  funext x
  cases c x <;> rfl

theorem Fast.same [DecidableEq B] {f g : A → B} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => decide (f x = g x)) := (hf.zipOut hg).thenDo (.prim .eq)

theorem Fast.compare {f g : A → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => decide (f x ≤ g x)) := (hf.zipOut hg).thenDo (.prim .le)

theorem Fast.add {f g : A → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x + g x) := (hf.zipOut hg).thenDo (.prim .add)

theorem Fast.mul {f g : A → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x * g x) := (hf.zipOut hg).thenDo (.prim .mul)

theorem Fast.sub {f g : A → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x - g x) := (hf.zipOut hg).thenDo (.prim .sub)

theorem Fast.filterList {f : A → Bool} (hf : Fast f) :
    Fast (fun xs : List A => xs.filter f) := by
  have h := (hf.branchOn (.prim .single) (.prim (.const []))).mapList.thenDo (.prim .flatten)
  convert h using 1
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : f x <;> simp only [List.filter_cons,e,List.map_cons,List.flatten_cons,
      Bool.false_eq_true,if_false,if_true,List.nil_append,List.cons_append] <;> rw [ih]

/-- A typed many-one reduction acts on the input alone. -/
def Reduces (L : A → Prop) (M : B → Prop) :=
  ∃ f : A → B, Fast f ∧ ∀ x, L x ↔ M (f x)

/-- A witness is a list of bits. Both sides of this definition use a
uniform, clock-bounded verifier in the binary representation above. -/
def InNP (L : A → Prop) :=
  ∃ (p : ℕ → ℕ) (v : A × List Bool → Bool), Poly p ∧ Fast v ∧
    ∀ x, L x ↔ ∃ b : List Bool, b.length ≤ p (width x) ∧ v (x,b) = true

def Hard (L : A → Prop) :=
  ∀ {D : Type} [Wire D] (M : D → Prop), InNP M → Reduces M L

def Complete (L : A → Prop) := InNP L ∧ Hard L

theorem Reduces.trans {L : A → Prop} {M : B → Prop} {N : C → Prop}
    (h : Reduces L M) (g : Reduces M N) : Reduces L N := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨f',hf',e'⟩ := g
  exact ⟨_,hf.thenDo hf',fun x => (e x).trans (e' _)⟩

theorem Hard.via {L : A → Prop} {M : B → Prop} (h : Hard L)
    (g : Reduces L M) : Hard M := by
  intro D _ N hN
  exact (h _ hN).trans g

theorem Complete.via {L : A → Prop} {M : B → Prop} (h : Complete L)
    (g : Reduces L M) (v : InNP M) : Complete M := ⟨v,Hard.via h.2 g⟩

theorem InNP.sameLanguage {L M : A → Prop} (h : InNP L) (eq : ∀ x, L x ↔ M x) : InNP M :=
  (show L = M from funext fun x => propext (eq x)) ▸ h

theorem Complete.sameLanguage {L M : A → Prop} (h : Complete L) (eq : ∀ x, L x ↔ M x) :
    Complete M :=
  (show L = M from funext fun x => propext (eq x)) ▸ h

/-- Pseudopolynomial time means polynomial bit time after rewriting
each input magnitude in unary. The unary length is the represented value. -/
def Pseudo (L : List ℕ → Prop) :=
  ∃ v : List (List Bool) → Bool, Fast v ∧
    ∀ ys, v ys = true ↔ L (ys.map List.length)

def WeakComplete (L : List ℕ → Prop) := Complete L ∧ Pseudo L
end Atlas.Discrepancy.BitModel
