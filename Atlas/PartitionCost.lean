import Atlas.PartitionWitness
import Atlas.ComplexityCosts

/-! The generator maps, filters, deduplicates and packs finite lists.
The binary magnitude of a variable identifier never controls an iteration. -/
namespace Atlas.Discrepancy.BitModel
namespace Pack
open Cook

theorem opposite_fast : Fast opposite := by
  have hv (b : Bool) : Fast (fun i => varItem (i,b)) :=
    (Fast.fixed 1).zipOut (((Fast.prim .copy).zipOut (.fixed b)).zipOut (.fixed dummy))
  exact fast_cons (hv false) (fast_single (hv true))

theorem row_fast : Fast rowCheck := by
  have a : Fast (fun c : Clause => c) := .prim .copy
  have v : Fast varItem := (Fast.fixed 1).zipOut ((Fast.prim .copy).zipOut (.fixed dummy))
  have s (b : Bool) : Fast (fun c => slack c b) :=
    (Fast.fixed 2).zipOut ((Fast.fixed (0,b)).zipOut (.prim .copy))
  exact fast_cons (a.out₁.thenDo v) (fast_cons (a.out₂.out₁.thenDo v)
    (fast_cons (a.out₂.out₂.thenDo v) (fast_cons (s false) (fast_cons (s true)
      (fast_cons (s true) (.fixed [anchor,anchor]))))))

theorem columns_fast : Fast columns := by
  have a : Fast (fun c : Clause => c) := .prim .copy
  have f : Fast (fun c : Clause =>
      [opposite c.1.1,opposite c.2.1.1,opposite c.2.2.1,rowCheck c]) :=
    fast_cons (a.out₁.out₁.thenDo opposite_fast)
      (fast_cons (a.out₂.out₁.out₁.thenDo opposite_fast)
      (fast_cons (a.out₂.out₂.out₁.thenDo opposite_fast) (fast_single row_fast)))
  exact fast_cons (.fixed (opposite 0)) (f.mapList.thenDo (.prim .flatten))

theorem items_fast : Fast items :=
  (columns_fast.thenDo (.prim .flatten)).thenDo (.prim .distinct)

theorem multiplicity_fast : Fast (fun x : Item × Column => multiplicity x.1 x.2) := by
  have h : Fast (fun x : Item × Item => hit x.1 x.2) := by
    have e : Fast (fun x : Item × Item => decide (x.1 = x.2)) := .prim .eq
    convert e.branchOn (.fixed 1) (.fixed 0) using 1
    funext x; simp [hit]
  exact h.each.sumOf

theorem weights_fast : Fast toWeights := by
  have h : Fast (fun x : List Column × Item => digits (x.1.map (multiplicity x.2))) :=
    (((Fast.prim .snd).zipOut (.prim .fst)).thenDo multiplicity_fast.each).thenDo digits_fast
  exact (columns_fast.zipOut items_fast).thenDo h.each

end Pack

theorem sat_reduces_partition : Reduces threeSAT partitionLang :=
  ⟨_,Pack.weights_fast,Pack.weights_iff⟩

theorem partition_generator_cost :
    ∃ t p, Runs Pack.toWeights t ∧ Poly p ∧
    ∀ f, t f + width (Pack.toWeights f) ≤ p (width f) := Pack.weights_fast.bit_bound

end Atlas.Discrepancy.BitModel
