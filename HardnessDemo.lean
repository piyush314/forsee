import Atlas.SourceHardness

/-! Run with lake env lean HardnessDemo.lean. -/
open Atlas.Discrepancy.BitModel Atlas.Discrepancy.BitModel.Cook

namespace HardnessDemo

def bits2 : Alphabet Bool := ⟨[false,true],by intro b;cases b <;> simp,
  Bool.toNat,by intro a b;cases a <;> cases b <;> decide⟩

def ripple : Local Bool :=
  ⟨fun _ present b => present && b, fun _ u _ a r => a || (u && r), id⟩

#guard (tableau bits2 ripple [false,true] 1).length == 99
example : threeSAT (tableau bits2 ripple [false,true] 1) :=
  (tableau_correct ..).mp ⟨fun _ => true,rfl⟩

example : ¬ threeSAT (tableau bits2 ripple [false,false] 1) := by
  rw [←tableau_correct]
  rintro ⟨b,h⟩
  simp [ripple, history, initialRow] at h

def scan : Machine Bool Bool :=
  ⟨false,id,false,fun q a _ => (q || a,a,.east),id⟩
#guard !(Cook.run scan [false,true] (fun _ => false) 1).q
#guard (Cook.run scan [false,true] (fun _ => false) 2).q

def large : ℕ := 2^160 + 37
def yes : Formula :=
  [((large,true),(large,true),(large,true)),((large,false),(9,true),(9,false))]
def no : Formula :=
  [((5,true),(5,true),(5,true)),((5,false),(5,false),(5,false))]

def sums : List ℕ → List ℕ
  | [] => [0]
  | a :: xs => let s := sums xs; s ++ s.map (a + ·)
def brute (f : Formula) :=
  let xs := Pack.toWeights f
  (sums xs).any fun a => 2*a == xs.sum

#eval Pack.toWeights yes
#eval Pack.toWeights no
#guard Pack.toWeights [] == [1,1]
#guard brute []
#guard brute yes
#guard !(brute no)
example : ¬ partitionLang (Pack.toWeights no) := by
  rw [←Pack.weights_iff]
  rintro ⟨σ,h⟩
  simp [no,clauseSat,literal] at h
end HardnessDemo
