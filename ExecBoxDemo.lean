import Atlas.ExecBox
import Atlas.ExecGates

/-! Run with lake env lean ExecBoxDemo.lean. Re-evaluate actual solver
operands using the narrowest legal network for each arithmetic call. -/
namespace ExecBoxDemo
open Atlas.Discrepancy.Ellipsoid Atlas.Discrepancy.BitCost
open Atlas.Discrepancy.Execution

def inspect (s : List Op) := (s.length,peakBits s,work s)

def recheck (s : List Op) : Bool :=
  let q := s.map drive
  q.map Net.out == s.map reference && q.map Net.gates == prices s

def empty : Data (Fin 0) (Fin 1) := ⟨fun _ _ => 0,fun _ => 1⟩
def unit : Data (Fin 1) (Fin 1) := ⟨fun _ _ => 1,fun _ => -1/2⟩
def e := boxRun empty 1
def fast := boxRun unit 1
def moved := boxRun unit (999/1000)

#guard e.2.length == 1 && recheck e.2
#guard List.ofFn fast.1 == [0] && recheck fast.2
#guard List.ofFn moved.1 == List.ofFn (boxSolve unit (999/1000))
#guard fast.2.length < moved.2.length && recheck moved.2
#guard !fast.2.any (fun op => match op with | .roundGrid .. => true | _ => false)
#guard moved.2.any (fun op => match op with | .roundGrid .. => true | _ => false)
#eval (inspect e.2,inspect fast.2,inspect moved.2)
#eval List.ofFn moved.1
end ExecBoxDemo
