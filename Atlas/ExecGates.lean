import Atlas.BitCostApplication

/-! Arithmetic execution with a separate bit width for each call.
Widths are computed from the actual operands. Charging the larger static
width to every network is unnecessary. Wire sizing is part of the arithmetic
cost model, with no charge for routing, allocation or dispatch. -/
namespace Atlas.Discrepancy.Execution
open BitCost BitModel

def ratWidth (x : ℚ) := max x.num.natAbs.size x.den.size

def bitsOf : Op → ℕ
  | .plus a b | .minus a b | .times a b | .quot a b | .minimum a b
  | .less a b | .le a b | .same a b | .roundGrid a b => max (ratWidth a) (ratWidth b)
  | .negate a | .absolute a | .reciprocal a | .floor a | .ceil a
  | .ceilNat a | .approx a => ratWidth a
  | .natAdd a b | .natSub a b | .natMul a b | .natLe a b
  | .natDiv a b | .natGcd a b => max a.size b.size
  | .natLog a | .natRoot a => a.size

theorem min_legal {w : ℕ} {o : Op} (h : legal w o) :
    bitsOf o ≤ w ∧ legal (bitsOf o) o := by
  cases o <;>
    simp only [legal,bitsOf,fits,ratWidth,←Nat.size_le,max_le_iff] at *
  all_goals first | exact ⟨h,by omega⟩ | omega

def drive (o : Op) := evaluate (bitsOf o) o
def prices (s : List Op) := s.map fun o => gateCount (bitsOf o) o
def work (s : List Op) := (prices s).sum
def peakBits (s : List Op) := (s.map bitsOf).foldr max 0

structure Receipt (s : List Op) (count bits : ℕ) : Prop where
  calls : s.length ≤ count
  operands : ∀ o ∈ s, legal bits o

variable {s t : List Op} {n m w v : ℕ}

theorem Receipt.widen (h : Receipt s n w) (e : w ≤ v) : Receipt s n v :=
  ⟨h.calls, fun o ho => legal_mono e o (h.operands o ho)⟩

theorem Receipt.extend (h : Receipt s n w) (e : n ≤ m) : Receipt s m w :=
  ⟨h.calls.trans e,h.operands⟩

theorem Receipt.cat (a : Receipt s n w) (b : Receipt t m w) :
    Receipt (s ++ t) (n+m) w :=
  ⟨by rw [List.length_append];exact Nat.add_le_add a.calls b.calls,
   List.forall_mem_append.mpr ⟨a.operands,b.operands⟩⟩

theorem replay_cost (h : ∀ o ∈ s, legal w o) :
    (s.map drive).map Net.out = s.map reference ∧
    (s.map drive).map Net.gates = prices s ∧
    peakBits s ≤ w ∧ work s ≤ s.length * allowance w := by
  induction s with
  | nil => simp [prices,work,peakBits]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih hl
    obtain ⟨hw,g⟩ := min_legal ha
    obtain ⟨hv,hc⟩ := scalar_spec _ _ g
    have hu := (charge_le _ a).trans (allowance_poly.mono hw)
    simp only [work,prices,peakBits,drive,List.map_cons,List.foldr_cons,List.sum_cons,
      List.length_cons,Nat.succ_mul] at *
    rw [hv,hc,h₁,h₂]
    exact ⟨rfl,rfl,max_le hw h₃,(Nat.add_le_add hu h₄).trans_eq (add_comm _ _)⟩

/-- The results of replay and the bill count the same evaluated networks. -/
structure Billed (s : List Op) (count bits : ℕ) : Prop extends Receipt s count bits where
  values : (s.map drive).map Net.out = s.map reference
  gates : (s.map drive).map Net.gates = prices s
  width : peakBits s ≤ bits
  bound : work s ≤ count * allowance bits

theorem Receipt.bill (h : Receipt s n w) : Billed s n w := by
  obtain ⟨a,b,c,d⟩ := replay_cost h.operands
  exact ⟨h,a,b,c,d.trans (Nat.mul_le_mul_right _ h.calls)⟩

end Atlas.Discrepancy.Execution
