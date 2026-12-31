import Atlas.SolverRates
/-!
# Arithmetic primitives as fixed-width Boolean networks

A Net evaluates a Boolean network on one assignment, recording its gate count.
AND, OR, XOR and NOT cost one each. Constants, fanout, pairing and wire
reordering are free. A natural number represents a bundle of little-endian
bits. The only uncharged operations on data bundles are `lo`, dropping the
low wire with `x / 2`, and concatenating a low wire with `pushBit`. Recursion
is on public widths. No comparison, digit operation on wider words, or
data-dependent loop is a primitive. The evaluator uses naturals for the
semantics of wires, with integer notation also used in specifications and
gate-count bookkeeping.
-/
namespace Atlas.Discrepancy.BitCost

structure Net (α : Type) where
  out : α
  gates : ℕ
deriving Repr

def bx (a b : Bool) : Net Bool := ⟨a ^^ b,1⟩
def ba (a b : Bool) : Net Bool := ⟨a && b,1⟩
def bo (a b : Bool) : Net Bool := ⟨a || b,1⟩
def bn (a : Bool) : Net Bool := ⟨!a,1⟩

def lo (a : ℕ) : Bool := decide (a % 2 = 1)
def pushBit (a : ℕ) (b : Bool) := 2*a+b.toNat

theorem split_word (x : ℕ) : 2*(x/2)+(lo x).toNat = x := by
  unfold lo
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

theorem half_fits {x n : ℕ} (h : x < 2^(n+1)) : x/2 < 2^n := by
  rw [pow_succ] at h
  omega

def mux (s a b : Bool) : Net Bool :=
  let ns := bn s
  let x := ba s a
  let y := ba ns.out b
  let z := bo x.out y.out
  ⟨z.out,ns.gates+x.gates+y.gates+z.gates⟩

theorem mux_spec (s a b : Bool) :
    (mux s a b).out = (if s then a else b) ∧ (mux s a b).gates = 4 := by
  cases s <;> cases a <;> cases b <;> decide

def addCell (a b c : Bool) : Net (Bool × Bool) :=
  let t := bx a b
  let u := bx t.out c
  let v := ba a b
  let w := ba c t.out
  let z := bo v.out w.out
  ⟨(u.out,z.out),t.gates+u.gates+v.gates+w.gates+z.gates⟩

theorem addCell_spec (a b c : Bool) :
    let z := addCell a b c
    z.out.1.toNat + 2*z.out.2.toNat = a.toNat+b.toNat+c.toNat ∧ z.gates=5 := by
  cases a <;> cases b <;> cases c <;> decide

def subCell (a b c : Bool) : Net (Bool × Bool) :=
  let t := bx a b
  let u := bx t.out c
  let na := bn a
  let nt := bn t.out
  let v := ba na.out b
  let w := ba c nt.out
  let z := bo v.out w.out
  ⟨(u.out,z.out),t.gates+u.gates+na.gates+nt.gates+v.gates+w.gates+z.gates⟩

theorem subCell_spec (a b c : Bool) :
    let z := subCell a b c
    z.out.1.toNat + b.toNat + c.toNat = a.toNat+2*z.out.2.toNat ∧ z.gates=7 := by
  cases a <;> cases b <;> cases c <;> decide

def selectWord : ℕ → Bool → ℕ → ℕ → Net ℕ
  | 0, _, _, _ => ⟨0,0⟩
  | n+1, s, a, b =>
    let z := mux s (lo a) (lo b)
    let r := selectWord n s (a/2) (b/2)
    ⟨pushBit r.out z.out,r.gates+z.gates⟩

theorem select_spec (n : ℕ) (s : Bool) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    (selectWord n s a b).out = (if s then a else b) ∧
    (selectWord n s a b).gates = 4*n := by
  induction n generalizing a b with
  | zero => simp only [pow_zero] at ha hb; simp [selectWord,show a=0 by omega,show b=0 by omega]
  | succ n ih =>
    have h := ih (half_fits ha) (half_fits hb)
    simp only [selectWord,h.1,h.2,(mux_spec _ _ _).1,(mux_spec _ _ _).2,pushBit]
    cases s <;> simp [split_word,Nat.mul_succ]

def addWith : ℕ → ℕ → ℕ → Bool → Net ℕ
  | 0, _, _, c => ⟨c.toNat,0⟩
  | n+1, a, b, c =>
    let z := addCell (lo a) (lo b) c
    let r := addWith n (a/2) (b/2) z.out.2
    ⟨pushBit r.out z.out.1,r.gates+z.gates⟩

theorem addWith_spec (n : ℕ) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) (c : Bool) :
    (addWith n a b c).out = a+b+c.toNat ∧ (addWith n a b c).gates=5*n := by
  induction n generalizing a b c with
  | zero => simp only [pow_zero] at ha hb; simp [addWith,show a=0 by omega,show b=0 by omega]
  | succ n ih =>
    have h := ih (half_fits ha) (half_fits hb) (addCell (lo a) (lo b) c).out.2
    have e := addCell_spec (lo a) (lo b) c
    simp only [addWith,pushBit,h.1,h.2,e.2]
    have ha' := split_word a
    have hb' := split_word b
    have u := e.1
    omega

def addWord (n a b : ℕ) := addWith n a b false

theorem add_spec (n : ℕ) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    (addWord n a b).out = a+b ∧ (addWord n a b).gates=5*n := by
  simpa [addWord] using addWith_spec n ha hb false

def subWith : ℕ → ℕ → ℕ → Bool → Net (ℕ × Bool)
  | 0, _, _, c => ⟨(0,c),0⟩
  | n+1, a, b, c =>
    let z := subCell (lo a) (lo b) c
    let r := subWith n (a/2) (b/2) z.out.2
    ⟨(pushBit r.out.1 z.out.1,r.out.2),r.gates+z.gates⟩

theorem subWith_spec (n : ℕ) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) (c : Bool) :
    let y := subWith n a b c
    y.out.1 < 2^n ∧ y.out.1 + b + c.toNat = a + 2^n*y.out.2.toNat ∧ y.gates=7*n := by
  induction n generalizing a b c with
  | zero => simp only [pow_zero] at ha hb; simp [subWith,show a=0 by omega,show b=0 by omega]
  | succ n ih =>
    have h := ih (half_fits ha) (half_fits hb) (subCell (lo a) (lo b) c).out.2
    obtain ⟨hg,he,hc⟩ := h
    have e := subCell_spec (lo a) (lo b) c
    have ht : (subCell (lo a) (lo b) c).out.1.toNat ≤ 1 := by
      cases (subCell (lo a) (lo b) c).out.1 <;> decide
    have ha' := split_word a
    have hb' := split_word b
    have u := e.1
    simp only [subWith,pushBit,hc,e.2,pow_succ]
    rw [show 2^n*2=2*2^n from Nat.mul_comm _ _, mul_assoc]
    omega

def subWord (n a b : ℕ) := subWith n a b false

theorem sub_spec (n : ℕ) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    let y := subWord n a b
    y.out.1 < 2^n ∧ y.out.2 = decide (a < b) ∧
    (b ≤ a → y.out.1 = a-b) ∧ y.gates=7*n := by
  obtain ⟨hg,he,hc⟩ := subWith_spec n ha hb false
  unfold subWord
  refine ⟨hg,?_,?_,hc⟩
  · cases e : (subWith n a b false).out.2 <;> simp [e] at he ⊢ <;> omega
  · intro h
    cases e : (subWith n a b false).out.2 <;> simp [e] at he ⊢ <;> omega

end Atlas.Discrepancy.BitCost
