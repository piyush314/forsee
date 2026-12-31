import Atlas.CutHard
import Atlas.PartitionRadix

/-! Run with lake env lean CutDemo.lean after building the project. -/
open Atlas.Discrepancy.BitModel
namespace CutDemo

/-- This variable name has 161 bits. The graph still has 23 vertices. -/
def largeName : ℕ := 2^160 + 37
def yes : Formula :=
  [((largeName,true),(largeName,true),(largeName,true)),
   ((largeName,false),(9,true),(9,false))]
def no : Formula :=
  [((5,true),(5,true),(5,true)),((5,false),(5,false),(5,false))]

def witness (f : Formula) (σ : ℕ → Bool) :=
  (List.range (graphDim (Cut.build f))).map (Cut.paint σ f)

def summary (f : Formula) :=
  let g := Cut.build f
  (graphDim g,(edgesOf g).length,(signedCut g).1)

#eval summary yes
#eval Cut.score (Cut.paint (fun _ => true) yes) (Cut.cutEdges yes)
#guard summary yes == (23,26,22)
#guard smallGraph (Cut.build no)
#guard smallGraph (Cut.build yes)
#guard checkCut (Cut.build yes,witness yes (fun _ => true))
#guard !(checkCut (Cut.build yes,witness yes (fun _ => false)))
#guard !(checkCut (Cut.build no,witness no (fun _ => true)))
#guard !(checkCut (Cut.build no,witness no (fun _ => false)))
#guard checkCut (Cut.build [],witness [] (fun _ => false))
#guard summary [] == (1,0,0)
#guard digits [3,4,2] == 579
#guard digits [8,0,4] == 1032

example : ¬ cutLang (Cut.build no) := by
  rw [← Cut.build_equiv]
  rintro ⟨σ,h⟩
  simp [no,clauseSat,literal] at h

end CutDemo
