import Atlas.ExecEndToEnd

/-! Real traces of both solvers. No enumeration of a worst-case iteration
budget is necessary on these examples. -/
namespace ExecutionDemo
open Atlas.Discrepancy.Ellipsoid Atlas.Discrepancy.Execution Atlas.Discrepancy.BitCost

def D : Data (Fin 1) (Fin 1) := ⟨fun _ _ => 1,fun _ => -1/2⟩

def a := runThree D 1
def b := runHeavy D 1 1
def c := runHeavy D 4 1

def summary (ops : List Op) := (ops.length,peakBits ops,work ops)
def replayOK (ops : List Op) : Bool :=
  let r := ops.map drive
  r.map Net.out == ops.map reference && (r.map Net.gates).sum == work ops

#guard List.ofFn a.1 == List.ofFn (algorithmThree D 1)
#guard b.1.2 == 2 && c.1.2 == 1
#guard List.ofFn b.1.1 == List.ofFn (heavySolve D 1 1).1
#guard List.ofFn c.1.1 == List.ofFn (heavySolve D 4 1).1
#eval (sizeThree D 1, List.ofFn a.1,summary a.2)
#eval (sizeHeavy D 1 1, List.ofFn b.1.1,b.1.2,summary b.2)
#eval (sizeHeavy D 4 1, List.ofFn c.1.1,c.1.2,summary c.2)
#guard replayOK a.2 && replayOK b.2 && replayOK c.2
end ExecutionDemo
