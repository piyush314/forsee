import Atlas.ExecBoxSearch

/-! From a numerical box-solver input to a trace, a value and a gate bill.
The only hypotheses are input bounds and a positive tolerance. There is no
hypothesis about which branch was followed or which operands were issued. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost BitModel
variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def boxRunFrom (D : Data I P) (η : ℚ) (a : Unit → ℕ × List Op) : (I → ℚ) × List Op :=
  let n := Fintype.card I
  if n ≤ 0 then (0,[.natLe n 0]) else
    let z := a ()
    let s := Box.searchRun D η z.1 0 (initial I) 0
    (s.1, .natLe n 0 :: (z.2 ++ s.2))

def boxRun (D : Data I P) (η : ℚ) := boxRunFrom D η (fun _ => Box.startRun D η)

def boxLimit (n p T : ℕ) := Box.setupCalls n p + T * Box.stepCalls n p T + 1

def boxWidth (n p T B A : ℕ) := Box.setupSize n p T B A + Box.stepSize n p T B A + 1

theorem from_spec (D : Data I P) (η : ℚ) (a : Unit → ℕ × List Op) (T : ℕ)
    (h : (a ()).1 ≤ T) (hl : (a ()).2.length = Box.setupCalls (Fintype.card I) (Fintype.card P)) :
    (boxRunFrom D η a).1 = (if Fintype.card I = 0 then 0 else search D η (a ()).1 0 (initial I) 0) ∧
    (boxRunFrom D η a).2.length ≤ boxLimit (Fintype.card I) (Fintype.card P) T := by
  simp only [boxRunFrom,Nat.le_zero]
  split
  · exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
  · simp only [Box.search_val,List.length_cons,List.length_append,
      hl,boxLimit,true_and]
    exact Nat.succ_le_succ (Nat.add_le_add_left
      ((Box.search_calls D η _ 0 T _ _ (by simpa only [Nat.add_zero] using h)).trans
        (Nat.mul_le_mul_right _ h)) _)

theorem box_run_spec (D : Data I P) (η : ℚ) (T : ℕ)
    (h : iterationBudget (Fintype.card I) (precisionBits D η) ≤ T) :
    (boxRun D η).1 = boxSolve D η ∧
    (boxRun D η).2.length ≤ boxLimit (Fintype.card I) (Fintype.card P) T := by
  have z := from_spec D η (fun _ => Box.startRun D η) T ((Box.start_val D η).trans_le h) (Box.start_len D η)
  refine ⟨z.1.trans ?_,z.2⟩
  rw [Box.start_val]
  rfl

theorem from_legal (D : Data I P) (η : ℚ) (a : Unit → ℕ × List Op) (T B A : ℕ) (hd : encoded B D)
    (ha : sized A η) (he : 0 < η)
    (ht : (a ()).1 ≤ T)
    (hl : 0 < Fintype.card I → Box.SizedLog (Box.setupSize (Fintype.card I) (Fintype.card P) T B A) (a ()).2) :
    ∀ o ∈ (boxRunFrom D η a).2, legal (boxWidth (Fintype.card I) (Fintype.card P) T B A) o := by
  let n := Fintype.card I
  let p := Fintype.card P
  let W := Box.setupSize n p T B A + Box.stepSize n p T B A
  have hn : legal (W+1) (.natLe n 0) := by
    have b : n ≤ W := by unfold W Box.setupSize;omega
    exact ⟨mag_fits (b.trans Nat.lt_two_pow_self.le), by positivity⟩
  change Box.SizedLog W (boxRunFrom D η a).2
  unfold boxRunFrom
  dsimp only
  split
  · exact Box.oneLog hn
  · next h =>
    have hn' := Nat.lt_of_not_ge h
    letI : Nonempty I := Fintype.card_pos_iff.mp hn'
    exact ((hl hn').grow
      (Box.search_safe D η B A T _ 0 (initial I) 0 hd ha he
        (by simpa only [Nat.add_zero] using ht) bounded_initial (fun _ => zero_size _))).cons hn

theorem box_run_legal (D : Data I P) (η : ℚ) (T B A : ℕ) (hd : encoded B D)
    (ha : sized A η) (he : 0 < η)
    (ht : iterationBudget (Fintype.card I) (precisionBits D η) ≤ T) :
    ∀ o ∈ (boxRun D η).2, legal (boxWidth (Fintype.card I) (Fintype.card P) T B A) o := by
  exact from_legal D η (fun _ => Box.startRun D η) T B A hd ha he ((Box.start_val D η).trans_le ht)
    (fun hn => Box.start_safe D η T B A hn hd ha ht)

theorem chooseLimit_poly {n p : ℕ → ℕ} (hn : Poly n) (hp : Poly p) :
    Poly (fun t => chooseLimit (n t) (p t)) := by
  simp only [chooseLimit,Box.lossCalls]
  repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times

theorem boxLimit_poly {n p T : ℕ → ℕ} (hn : Poly n) (hp : Poly p) (ht : Poly T) :
    Poly (fun t => boxLimit (n t) (p t) (T t)) := by
  have h := chooseLimit_poly hn hp
  simp only [boxLimit,Box.setupCalls,Box.stepCalls,Box.oracleCalls,Box.advanceCalls,
    Box.cutCalls,Box.gradientCalls]
  repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times

theorem boxWidth_poly {n p T B A : ℕ → ℕ}
    (hn : Poly n) (hp : Poly p) (ht : Poly T) (hb : Poly B) (ha : Poly A) :
    Poly (fun t => boxWidth (n t) (p t) (T t) (B t) (A t)) := by
  have hs : Poly (fun t => stateBits (n t) (T t)) := by
    simp only [stateBits]
    repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times
  have hg : Poly (fun t => cutBits (n t) (p t) (B t) (stateBits (n t) (T t))) := by
    simp only [cutBits,residualBits]
    repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times
  have hu : Poly (fun t => actionBits (n t) (stateBits (n t) (T t))
      (cutBits (n t) (p t) (B t) (stateBits (n t) (T t)))) :=
    hn.times ((hs.plus hg).plus (.const 1))
  have hv : Poly (fun t => scaledStepBits (n t) (stateBits (n t) (T t))
      (cutBits (n t) (p t) (B t) (stateBits (n t) (T t)))) := by
    simp only [scaledStepBits,rootBits,formBits]
    repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times
  simp only [boxWidth,Box.setupSize,Box.stepSize,Box.oracleSize,Box.advanceSize,
    capBits,costBits,residualBits,Box.gapSize,Box.headSize,Box.outSize,
    rootBits,formBits,centerBits,shapeBits,gridBits,deltaBits]
  repeat' first | assumption | apply Poly.const | apply Poly.plus | apply Poly.times

/-- The complete scalar trace, including exact gate counts and agreement
with the arithmetic reference. The bound depends only on input parameters. -/
theorem box_gates (D : Data I P) (η : ℚ) (B E A : ℕ) (hd : encoded B D)
    (ha : sized A η) (he : 0 < η) (hp : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    let T := limit n p B E
    let W := boxWidth n p T B A
    let z := boxRun D η
    z.1 = boxSolve D η ∧ outputs W z.2 = z.2.map reference ∧
    gateBill W z.2 = (z.2.map (gateCount W)).sum ∧
    gateBill W z.2 ≤ boxLimit n p T * allowance W := by
  intro n p T W z
  have ht := iteration_polynomial D η B E hd he hp
  obtain ⟨hv,hl⟩ := box_run_spec D η T ht
  obtain ⟨hr,hg,hu⟩ := trace_spec W z.2 (box_run_legal D η T B A hd ha he ht)
  exact ⟨hv,hr,hg,hu.trans (Nat.mul_le_mul_right _ hl)⟩
end Atlas.Discrepancy.Execution
