import Atlas.ExecGates
import Atlas.ExecBoxChoice
import Atlas.ExecPostRank

/-! Shared row energies, threshold, heavy membership and face offsets.
Finset traversal and array selection are structural. Scalar additions in
the folds and both the pivot and threshold comparisons are charged. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost Finset
open Box (WireQ Ready load sumQ sum_val sum_len sum_ready emit emit_len emit_safe)
variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

local instance : Zero (ℚ × List Op) := ⟨(0,[])⟩

def offset (D : Data I P) (H : Finset I) (b : I → Bool) (j : P) :=
  Box.add (load (D.bias j))
    (sumQ fun i => load (if i ∈ H ∧ b i = true then D.rows i j else 0))

def faceRun (D : Data I P) (H : Finset I) (b : I → Bool) : Data I P × List Op :=
  let z := table (fun j => let z := offset D H b j; (z.val,z.log))
  (⟨fun i j => if i ∈ H then 0 else D.rows i j, table (fun j => (z j).1)⟩,
   emit (fun j => (z j).2))

def faceLimit (n p : ℕ) := p*(n+1)

theorem face_run_spec (D : Data I P) (H : Finset I) (b : I → Bool) (B : ℕ)
    (hd : encoded B D) :
    let n := Fintype.card I
    let p := Fintype.card P
    (faceRun D H b).1 = faceData D H b ∧
      Receipt (faceRun D H b).2 (faceLimit n p) (faceWidth n B+1) := by
  intro n p
  simp only [faceRun,table_eq]
  refine ⟨by simp only [faceData,table_eq,offset,Box.add,load,Box.sum_val],?_,?_⟩
  · apply le_of_eq
    apply emit_len _ (n+1)
    intro j
    simp only [offset,Box.add,List.length_append,load,List.length_nil,List.length_cons]
    rw [sum_len _ 0 (fun _ => rfl)]
    simp [n]
  · apply emit_safe
    intro j
    have h (i : I) : sized B (if i ∈ H ∧ b i = true then D.rows i j else 0) := by
      split
      · exact hd.1 i j
      · exact zero_size _
    exact ((Box.load_ready (hd.2 j)).add (sum_ready _ fun i => Box.load_ready (h i))).2

omit [Fintype I] [LinearOrder I] in
def rowEnergy (D : Data I P) (i : I) := sumQ fun j => Box.square (load (D.rows i j))

def rowCache (D : Data I P) :=
  table fun i => let z := rowEnergy D i; (z.val,z.log)

theorem cache_val (D : Data I P) (i : I) :
    (rowCache D i).1 = ∑ j, (D.rows i j)^2 := by
  simp only [rowCache,table_eq,rowEnergy,Box.sum_val,Box.square,load]

theorem cache_len (D : Data I P) (i : I) :
    (rowCache D i).2.length = Fintype.card P * 2 := by
  rw [rowCache,table_eq]
  exact sum_len _ 1 (fun _ => rfl)

def energyBits (p B : ℕ) := p*(B+B+1)

theorem cache_ready (D : Data I P) (B : ℕ) (hd : encoded B D) (i : I) :
    Ready (energyBits (Fintype.card P) B) ⟨(rowCache D i).1,(rowCache D i).2⟩ := by
  rw [rowCache,table_eq]
  exact sum_ready _ fun j => (Box.load_ready (hd.1 i j)).square

def makeThreshold (ε : ℚ) (r : ℕ) (u : I → ℚ) :=
  Box.div (Box.mul (load ε) (sumQ fun i => load (u i)))
    (Box.mul (load 3) (load (r : ℚ)))

def thresholdWidth (n p B A : ℕ) := A+n*(energyBits p B+1)+(2+n)

def initRun (D : Data I P) (ε : ℚ) : Finset I × List Op :=
  let u := rowCache D
  let r := rankRun D
  let t := makeThreshold ε r.1 fun i => (u i).1
  (univ.filter fun i => t.val < (u i).1,
    r.2 ++ emit (fun i => (u i).2) ++ t.log ++ emit (fun i => [.less t.val (u i).1]))

def initLimit (n p : ℕ) := rankLimit n p + n*(p*2) + (n+3) + n

def initWidth (n p B A : ℕ) := rankWidth n p B + thresholdWidth n p B A + energyBits p B + 1

theorem init_value (D : Data I P) (ε : ℚ) : (initRun D ε).1 = heavyQ D ε := by
  simp only [initRun,makeThreshold,Box.div,Box.mul,load,Box.sum_val,cache_val,
    (rank_run_spec D).1,heavyQ,thresholdQ]

theorem init_receipt (D : Data I P) (ε : ℚ) (A B : ℕ)
    (hd : encoded B D) (ha : sized A ε) :
    let n := Fintype.card I
    let p := Fintype.card P
    Receipt (initRun D ε).2 (initLimit n p) (initWidth n p B A) := by
  intro n p
  let t := makeThreshold ε (rankRun D).1 fun i => (rowCache D i).1
  have ht : Ready (thresholdWidth n p B A) t := by
    have hr : (rankRun D).1 ≤ 2^n := by
      rw [(rank_run_spec D).1,rankQ_spec]
      exact (Matrix.rank_le_card_height _).trans Nat.lt_two_pow_self.le
    have hs : sized 2 3 := by unfold sized;decide
    exact ((Box.load_ready ha).mul (sum_ready _ fun i =>
      Box.load_ready (cache_ready D B hd i).1)).div ((Box.load_ready hs).mul (Box.load_ready (size_nat hr)))
  have hl : t.log.length = n+3 := by
    simp only [t,makeThreshold,Box.div,Box.mul,load,List.length_append,
      List.length_cons,List.length_nil]
    rw [sum_len _ 0 (fun _ => rfl)]
    simp [n]
  let w := rankWidth n p B + thresholdWidth n p B A + energyBits p B
  have h₁ : Receipt (rankRun D).2 (rankLimit n p) (w+1) :=
    (Receipt.mk (rank_run_spec D).2 (rank_run_legal hd)).widen (by dsimp [w,n,p];omega)
  have h₂ : Receipt (emit fun i => (rowCache D i).2) (n*(p*2)) (w+1) :=
    ⟨(emit_len _ _ (cache_len D)).le,emit_safe _ fun i =>
      (cache_ready D B hd i).2.raise (by dsimp [w,p];omega)⟩
  have h₃ : Receipt t.log (n+3) (w+1) := ⟨hl.le,ht.2.raise (by unfold w;omega)⟩
  have h₄ : Receipt (emit fun i => [.less t.val (rowCache D i).1]) n (w+1) := by
    constructor
    · rw [emit_len _ 1 (fun _ => rfl),mul_one]
    · apply emit_safe
      intro i
      apply Box.oneLog
      exact ⟨(ht.raise (by unfold w;omega)).fits,
        ((cache_ready D B hd i).raise (by dsimp [w,p];omega)).fits⟩
  exact ((h₁.cat h₂).cat h₃).cat h₄

end Atlas.Discrepancy.Execution
