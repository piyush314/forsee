import Atlas.JacobiStagnation
import Atlas.JacobiPlanner

/-! Run using lake env lean JacobiDemo.lean. Tolerances bound residual
norm and ordered eigenvalue errors, so the recorded mass is squared. -/
namespace JacobiDemo
open Atlas.Preconditioning.Fold Atlas.Preconditioning.Fold.Structured
open Matrix
open scoped Matrix

def M : SquareQ 1 := !![5,2;2,2]
def bad : SquareQ 1 := !![5,2;0,2]
def tied : SquareQ 2 := !![3,0,0;0,3,0;0,0,2]

def run (ε : ℚ) : IO Unit := do
  let some s := solveTolerance M 1 ε | throw (IO.userError "solver domain")
  let steps := usedPlanes M ε
  let cap := rotationBudget M ε
  let bits := precisionBudget M ε
  IO.println s!"Tolerance {ε}, bisections {bits}, planes {steps} of {cap}"
  unless s.residualSq ≤ ε^2 && |s.diagonal 0 - 6| ≤ ε && |s.diagonal 1 - 1| ≤ ε &&
      steps ≤ cap && (spectralRun M 1 bits (steps-1)).residualSq > ε^2 do
    throw (IO.userError "budget test")

#eval run (1/10)
#eval run (1/10^8)
#guard (solveTolerance bad 1 (1/10)).isNone
#guard (solveTolerance M 1 0).isNone
#guard (solveTolerance tied 2 (1/10^6)).any fun s =>
  s.residualSq == 0 && List.ofFn s.diagonal == [3,3,2]
#guard usedPlanes tied (1/10^6) == 0
#guard (spectralRun (frozenMatrix 4) 1 4 100).residualSq == 8
#guard (solveTolerance (frozenMatrix 4) 1 (1/10)).any fun s =>
  s.residualSq ≤ 1/100

def X : Rows 2 2 := ![![1,2,3],![3,1,4]]
def Y : Rows 2 2 := ![![2,3,0],![1,-1,3]]
def testPlanner : IO Unit := do
  let ε : ℚ := 1/10^5
  let some p := proposalsAt X Y 0 ε {t := 2} | throw (IO.userError "rejected settings")
  let some s := p.spectrum | throw (IO.userError "no spectrum")
  let cfg := tunedSettings X Y ε
  IO.println s!"K = 3, bisections {cfg.bisectSteps}, planes {cfg.planeSteps} of {rotationBudget (gramQ X Y) ε}"
  unless s.residualSq ≤ ε^2 && p.alignment.isSome do throw (IO.userError "spectrum error")

#eval testPlanner
def I2 : Rows 2 1 := ![![1,0],![0,1]]
#guard (proposalsAt I2 I2 0 (-1)).isNone
#guard (proposalsAt I2 I2 0 1 {t := 3}).isNone
#guard (runStructuredAt ⟨1,1,1,0⟩ I2 I2 1 (1/10^4) {} (quantFactor 8) 0 126 [I2] 1 1).any
    fun z => z.measure == 0 && z.cost == 1

end JacobiDemo
