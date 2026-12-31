import Atlas.Structured

/-! Run with lake env lean StructuredDemo.lean.
Rows m k represents m vectors of length k+1. Store B by column.
The third argument of proposals counts domains beyond the first. -/
namespace StructuredDemo
open Atlas.Preconditioning.Fold Atlas.Preconditioning.Fold.Structured
open Finset

def A0 : Rows 4 3 := ![![8,0,0,0],![0,4,0,0],![0,0,1,0],![0,0,0,1]]
def B0 : Rows 4 3 := ![![2,0,0,0],![0,1,0,0],![0,0,5,0],![0,0,0,4]]
def X : Rows 2 2 := ![![1,2,3],![3,1,4]]
def Y : Rows 2 2 := ![![2,3,0],![1,-1,3]]
def I2 : Rows 2 1 := ![![1,0],![0,1]]
def D2 : Rows 2 1 := ![![2,0],![0,0]]
def A4 : Rows 4 1 := ![![1,0],![0,2],![-1,0],![0,-2]]

#guard (columnSpread D2 1 univ 0).raw == some 2
#guard (columnSpread D2 1 univ 0).smooth == 9/5
#guard (columnSpread D2 1 univ 1).raw == none
#guard (columnSpread D2 1 univ 1).smooth == 1
#guard let p := partitionAt A4 I2 1 (1/1000)
       List.ofFn p.labels == [0,1,0,1] && p.priceQ == 10 && p.radiusFactor == 1
#guard let p := partitionAt (m := 2) (fun _ _ => 1) I2 2 (1/1000)
       List.ofFn p.labels == [0,1,2]
#guard (proposals I2 I2 2).isNone && (proposals I2 I2 0 {bits := 1}).isNone
#guard (proposals I2 I2 0 {t := 3}).isNone && (proposals I2 I2 0 {slices := some [3]}).isNone
#guard (proposals I2 I2 0 {firstOffset := 0}).isNone
#guard (hadamardQ 1).isNone && (signScore I2 I2).isSome
#guard (sliceCovariance A0 A0 2 (by decide)).covariance.getD 0 > 0
#guard (sliceCovariance I2 I2 2 (by decide)).covariance == some 0

def checkNotebook : IO Unit := do
  let some s := proposals A0 B0 1 {slices := some [2]} | throw (IO.userError "inputs")
  let p := s.partition
  let some r := s.spectrum | throw (IO.userError "spectrum")
  let some a := s.alignment | throw (IO.userError "alignment")
  let [⟨_,l⟩] := s.hierarchy | throw (IO.userError "hierarchy")
  let spreads := List.ofFn fun i => univ.sup' univ_nonempty fun j => (p.spread i j).smooth
  let scores := s.scores.map fun (name,c) => (name,c.etaA,c.etaB)
  IO.println s!"Labels {repr (List.ofFn p.labels)}, weighted cost {p.priceQ}, spreads {repr spreads}"
  IO.println s!"Sorted Gram values {repr (List.ofFn r.diagonal)}, squared residual {r.residualSq}"
  IO.println s!"Objective {a.objectiveQ}, Eq. 27 bound {repr a.bound27}"
  IO.println s!"Covariance {repr l.covariance}, hierarchy / flat {repr l.ratio}"
  IO.println s!"Coherence {repr scores}"
  IO.println s!"{s.patterns.length} rational patterns"
  unless List.ofFn p.labels == [0,1,1,1] && p.priceQ == 427 &&
      List.ofFn r.diagonal == [1636/23,1048/23,679/23,409/23] && r.residualSq == 0 &&
      r.headEnergy + r.tailEnergy == 164 && a.bound27.isSome &&
      l.flat == 943 && l.hierarchy == 241 && l.covariance == some (-351/1886) &&
      l.ratio == some (241/943) && s.patterns.length == 13 &&
      scores.contains ("identity",some 4,some 4) && scores.contains ("Hadamard",some 1,some 1) do
    throw (IO.userError "notebook mismatch")

#eval checkNotebook

#guard let z := proposals (m := 1) (fun _ _ => 0) B0 1
       z.any fun s => s.spectrum.isNone && s.alignment.isNone &&
         s.hierarchy.all (fun l => l.2.ratio.isNone) && s.scores.all (fun r => r.2.leading == 0)

#guard let q := proposals X Y 0 {t := 2}
       q.any fun s => (s.spectrum.any fun r => r.residualSq < 1/10^10 &&
          r.headEnergy + r.tailEnergy == 2 * power X) && (s.alignment.any fun a => a.bound27.isNone)

def calibrated := runStructured ⟨1,1,1,0⟩ I2 I2 1 {} (quantFactor 8) 0 126 [I2] 1 1
#guard calibrated.any fun z => z.measure == 0 && z.cost == 1
#eval calibrated.map fun z => (z.predict,z.measure,z.cost)

end StructuredDemo
