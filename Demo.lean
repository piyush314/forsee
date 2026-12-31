import Atlas

/- Run with lake env lean Demo.lean after building the project. -/
open Atlas.Preconditioning.Fold

namespace FoldDemo
def A : Rows 2 1 := ![![2,3],![3,2]]
def B : Rows 1 1 := ![![3,2]]
def grid : Grid := ⟨2/3,1,3/2,1⟩
def sol := solve grid A B 1 0
#eval (List.ofFn sol, objective A B 1 0 sol, objective A B 1 2 sol)
#guard objective A B 1 0 sol == 403
#guard objective A B 1 2 sol == 637
#guard objective A B 1 0 (fun _ => 1) == 468

def X : Rows 1 3 := ![![1,1,1,0]]
def Y : Rows 4 3 := (unitGauge 3).fwd
def H : Rows 4 3 :=
  ![![1/2,1/2,1/2,1/2],![1/2,-1/2,1/2,-1/2],![1/2,1/2,-1/2,-1/2],![1/2,-1/2,-1/2,1/2]]
def had : Pattern 1 3 0 := ⟨fun _ => 0,fun _ => ⟨H,H⟩⟩
def run (cal : List (Rows 1 3)) (budget : ℕ) :=
  (planner ⟨1,1,1,0⟩ X Y 1 0 126 cal [had] budget 16).map
    (fun z => (z.predict,z.measure,z.cost))

#eval (run [] 1, run [X] 1, run [X] 0)
#guard run [] 1 == some (12,12,1)
#guard run [X] 1 == some (16,0,1)
#guard run [X] 0 == none
#guard loss 126 X Y (bare had) == 3/64516
end FoldDemo

namespace Screens
open FoldDemo
#guard identityTest (terms A B 1 0) == false
#guard identityTest (terms Y Y 1 0) == true
#guard screened grid A B 1 0 1 == 2/3
end Screens

namespace WalkDemo
open Atlas.Discrepancy.Walk
def V : Matrix (Fin 2) (Fin 1) ℚ := !![1;1]
def theta : Fin 2 → ℚ := ![1/2,1/2]
#eval List.ofFn (qDraw V theta 1 (1/2))
#eval List.ofFn (qDraw V theta 1 (3/4))
#guard (qDraw V theta 1 (1/2) 0 + qDraw V theta 1 (1/2) 1) == 1
#guard ticketDepth (qTickets V theta 1) == 1
end WalkDemo

namespace SolverDemo
open Atlas.Discrepancy.Ellipsoid
def D : Data (Fin 1) (Fin 1) := ⟨fun _ _ => 1,fun _ => -1/2⟩
def E : Data (Fin 2) (Fin 1) := ⟨fun _ _ => 1,fun _ => -3/4⟩
#guard costQ D (boxSolve D (1/100)) ≤ 1/100
#guard algorithmThree D (1/100) 0 == 0
#guard rankQ E == 1
#eval List.ofFn (algorithmThree E (1/100))
#guard costQ E (algorithmThree E (1/100)) == 1/16
#eval (List.ofFn (heavySolve E 1 (1/100)).1, (heavySolve E 1 (1/100)).2)
#guard (heavySolve E 1 (1/100)).2 == 4
end SolverDemo

namespace ReductionDemo
open Atlas.Preconditioning Atlas.Discrepancy.BitModel
#guard paddedCode [1,5,11,5] == [2,6,12,6,1,1,1,1]
#guard unaryDecision false (unaryCode [1,5,11,5])
#guard unaryDecision true (unaryCode (paddedCode [1,5,11,5]))
#guard !(unaryDecision true (unaryCode (paddedCode [1,2,5])))
def triangle : GraphData := ([false,false,false],[(0,1),(0,2),(1,2)],2,0)
#guard matrixCheck true (printQ triangle,[false,true,true])
#guard matrixCheck false (printH triangle,[false,true,true])
#guard !(matrixCheck true (printQ triangle,[true,true,true]))
#guard !(matrixCheck false (printH triangle,[true,true,true]))
#guard !(matrixCheck false (printH (graphMap ([], [], 42, 0)),[]))
end ReductionDemo

namespace SolverDemo
open Atlas.Discrepancy.Ellipsoid
def F : Data (Fin 2) (Fin 1) := ⟨fun i _ => if i=0 then 2 else 1,fun _ => -3/4⟩
#eval let z := heavyMeasured F 1 (1/100)
      (List.ofFn z.1, costQ F z.1,z.2)
#guard (heavySolve F 1 (1/100)).2 == 2
#guard costQ F (heavyMeasured F 1 (1/100)).1 == 1/16
end SolverDemo
