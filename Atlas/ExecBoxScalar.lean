import Atlas.BitCostApplication

/-! Scalar instrument for ellipsoid execution. A WireQ contains a rational
value and the chronological list of calls producing it. No call depends on
a width choice. The proof uses one guard bit beyond a size exponent.
The fold for summation records each partial sum, including the last zero. -/
namespace Atlas.Discrepancy.Execution.Box
open Ellipsoid BitCost Finset

def SizedLog (s : ℕ) (l : List Op) := ∀ o ∈ l, legal (s+1) o

variable {s t : ℕ} {u v : List Op} {o : Op}

theorem SizedLog.raise (h : SizedLog s u) (e : s ≤ t) : SizedLog t u :=
  fun x hx => legal_mono (Nat.succ_le_succ e) x (h _ hx)

theorem SizedLog.cat (h : SizedLog s u) (g : SizedLog s v) : SizedLog s (u ++ v) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (g x)

theorem SizedLog.cons (h : SizedLog s u) (g : legal (s+1) o) : SizedLog s (o :: u) :=
  fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ g) (h x)

theorem emptyLog (s : ℕ) : SizedLog s [] := by simp [SizedLog]

theorem oneLog (h : legal (s+1) o) : SizedLog s [o] := (emptyLog _).cons h

structure WireQ where
  val : ℚ
  log : List Op

def Ready (s : ℕ) (x : WireQ) := sized s x.val ∧ SizedLog s x.log

def load (x : ℚ) : WireQ := ⟨x,[]⟩
def add (x y : WireQ) : WireQ :=
  ⟨x.val+y.val,x.log ++ y.log ++ [.plus x.val y.val]⟩
def sub (x y : WireQ) : WireQ :=
  ⟨x.val-y.val,x.log ++ y.log ++ [.minus x.val y.val]⟩
def mul (x y : WireQ) : WireQ :=
  ⟨x.val*y.val,x.log ++ y.log ++ [.times x.val y.val]⟩
def div (x y : WireQ) : WireQ :=
  ⟨x.val/y.val,x.log ++ y.log ++ [.quot x.val y.val]⟩
def square (x : WireQ) : WireQ :=
  ⟨x.val^2,x.log ++ [.times x.val x.val]⟩
def absolute (x : WireQ) : WireQ := ⟨|x.val|,x.log ++ [.absolute x.val]⟩
def inverse (x : WireQ) : WireQ := ⟨x.val⁻¹,x.log ++ [.reciprocal x.val]⟩
def upper (x : WireQ) : WireQ := ⟨approxRoot x.val,x.log ++ [.approx x.val]⟩
def project (h x : WireQ) : WireQ :=
  ⟨snap h.val x.val,h.log ++ x.log ++ [.roundGrid h.val x.val]⟩
def below (x : WireQ) : WireQ := ⟨min 0 x.val,x.log ++ [.minimum 0 x.val]⟩
def powTwo : ℕ → WireQ
  | 0 => load 1
  | k+1 => mul (powTwo k) (load 2)

variable {x y : WireQ}

theorem load_ready {x : ℚ} (h : sized s x) : Ready s (load x) :=
  ⟨h,emptyLog s⟩

theorem Ready.raise (h : Ready s x) (e : s ≤ t) : Ready t x :=
  ⟨sized_mono e h.1,h.2.raise e⟩

theorem Ready.fits (h : Ready s x) : BitCost.fits (s+1) x.val := guard_bit h.1

theorem Ready.add (h : Ready s x) (g : Ready t y) : Ready (s+t+1) (add x y) := by
  have a := h.raise (show s ≤ s+t+1 by omega)
  have b := g.raise (show t ≤ s+t+1 by omega)
  exact ⟨size_add h.1 g.1,(a.2.cat b.2).cat (oneLog (o := .plus _ _) ⟨a.fits,b.fits⟩)⟩

theorem Ready.sub (h : Ready s x) (g : Ready t y) : Ready (s+t+1) (sub x y) := by
  have a := h.raise (show s ≤ s+t+1 by omega)
  have b := g.raise (show t ≤ s+t+1 by omega)
  exact ⟨size_sub h.1 g.1,(a.2.cat b.2).cat (oneLog (o := .minus _ _) ⟨a.fits,b.fits⟩)⟩

theorem Ready.mul (h : Ready s x) (g : Ready t y) : Ready (s+t) (mul x y) := by
  have a := h.raise (Nat.le_add_right s t)
  have b := g.raise (Nat.le_add_left t s)
  exact ⟨size_mul h.1 g.1,(a.2.cat b.2).cat (oneLog (o := .times _ _) ⟨a.fits,b.fits⟩)⟩

theorem Ready.div (h : Ready s x) (g : Ready t y) : Ready (s+t) (div x y) := by
  have a := h.raise (Nat.le_add_right s t)
  have b := g.raise (Nat.le_add_left t s)
  exact ⟨size_div h.1 g.1,(a.2.cat b.2).cat (oneLog (o := .quot _ _) ⟨a.fits,b.fits⟩)⟩

theorem Ready.square (h : Ready s x) : Ready (s+s) (square x) :=
  ⟨size_sq h.1,(h.2.cat (oneLog (o := .times _ _) ⟨h.fits,h.fits⟩)).raise (Nat.le_add_right s s)⟩

theorem Ready.absolute (h : Ready s x) : Ready s (absolute x) :=
  ⟨size_absQ h.1,h.2.cat (oneLog (o := .absolute _) h.fits)⟩

theorem Ready.inverse (h : Ready s x) : Ready s (inverse x) :=
  ⟨size_inv h.1,h.2.cat (oneLog (o := .reciprocal _) h.fits)⟩

theorem Ready.upper (h : Ready s x) : Ready (s+s+1+s) (upper x) :=
  ⟨size_root h.1,(h.2.cat (oneLog (o := .approx _) h.fits)).raise (by omega)⟩

theorem Ready.project (h : Ready s x) (g : Ready t y) : Ready (t+s+1+s) (project x y) := by
  have a := h.raise (show s ≤ t+s+1+s by omega)
  have b := g.raise (show t ≤ t+s+1+s by omega)
  exact ⟨size_snap h.1 g.1,(a.2.cat b.2).cat (oneLog (o := .roundGrid _ _) ⟨a.fits,b.fits⟩)⟩

theorem Ready.below (h : Ready s x) : Ready s (below x) := by
  refine ⟨?_,h.2.cat (oneLog (o := .minimum _ _) ⟨guard_bit (zero_size _),h.fits⟩)⟩
  change sized s (min 0 x.val)
  rcases min_choice (0:ℚ) x.val with q|q
  · rw [q]; exact zero_size _
  · rw [q]; exact h.1

theorem pow_ready (k : ℕ) : Ready k (powTwo k) := by
  induction k with
  | zero => exact load_ready size_one
  | succ k ih => exact ih.mul (load_ready size_two)

theorem pow_val (k : ℕ) : (powTwo k).val = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powTwo,mul,load,ih,pow_succ]

theorem pow_len (k : ℕ) : (powTwo k).log.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powTwo,mul,load,ih]

variable {I : Type} [Fintype I] [LinearOrder I]

def indices (I : Type) [Fintype I] [LinearOrder I] : List I := univ.sort (· ≤ ·)
def foldQ (f : I → WireQ) (l : List I) :=
  l.foldr (fun i r => add (f i) r) (load 0)
def sumQ (f : I → WireQ) := foldQ f (indices I)

omit [Fintype I] [LinearOrder I] in
theorem fold_val (f : I → WireQ) (l : List I) :
    (foldQ f l).val = (l.map fun i => (f i).val).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [foldQ,List.foldr_cons,add,List.map_cons,List.sum_cons] at *;rw [ih]

theorem sum_val (f : I → WireQ) : (sumQ f).val = ∑ i, (f i).val := by
  rw [sumQ,indices,fold_val,←List.sum_toFinset _ (sort_nodup _ _),sort_toFinset]

omit [Fintype I] [LinearOrder I] in
theorem fold_len (f : I → WireQ) (l : List I) (c : ℕ) (h : ∀ i, (f i).log.length = c) :
    (foldQ f l).log.length = l.length * (c+1) := by
  induction l with
  | nil => simp [foldQ,load]
  | cons i l ih =>
    simp only [foldQ,List.foldr_cons,add,List.length_append,List.length_cons,List.length_nil,
      h,Nat.succ_mul] at *
    rw [ih]
    omega

theorem sum_len (f : I → WireQ) (c : ℕ) (h : ∀ i, (f i).log.length = c) :
    (sumQ f).log.length = Fintype.card I * (c+1) := by
  rw [sumQ,fold_len f _ _ h,indices,length_sort,card_univ]

omit [Fintype I] [LinearOrder I] in
theorem fold_ready (f : I → WireQ) (l : List I) (h : ∀ i, Ready s (f i)) :
    Ready (l.length * (s+1)) (foldQ f l) := by
  induction l with
  | nil => exact load_ready (zero_size _)
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul]
    exact ((h i).add ih).raise (by omega)

theorem sum_ready (f : I → WireQ) (h : ∀ i, Ready s (f i)) :
    Ready (Fintype.card I * (s+1)) (sumQ f) := by
  simpa only [indices,length_sort,card_univ] using fold_ready f (indices I) h

def emit (f : I → List Op) := (indices I).flatMap f
theorem emit_len (f : I → List Op) (c : ℕ) (h : ∀ i, (f i).length = c) :
    (emit f).length = Fintype.card I * c := by
  rw [emit,List.length_flatMap,List.sum_eq_card_nsmul _ c,smul_eq_mul,
    List.length_map,indices,length_sort,card_univ]
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact h i

theorem emit_safe (f : I → List Op) (h : ∀ i, SizedLog s (f i)) : SizedLog s (emit f) := by
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  exact h i _ hi
end Atlas.Discrepancy.Execution.Box
