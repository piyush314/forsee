import Atlas.SolverClock
import Atlas.SolverWork

/-! Combined execution counters. A node of the depth-first traversal
evaluates two losses and compares them. A leaf solves one QP and runs the
ordered rounding algorithm. There are exactly 2^h leaves. -/
namespace Atlas.Discrepancy.Ellipsoid
open Finset
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def limit (n p B E : ℕ) := iterationBudget n (precisionLimit n p B E)

def measuredThree (D : Data I P) (η : ℚ) :=
  let x := boxMeasured D η
  let z := postMeasured D (table x.1)
  (z.1,x.2 + z.2)

def threeBudget (n p T : ℕ) := boxWork n p T + postBudget n p

theorem measured_three (D : Data I P) (η : ℚ) (B E : ℕ) (hd : encoded B D)
    (he : 0 < η) (hp : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    (measuredThree D η).1 = algorithmThree D η ∧
    (measuredThree D η).2 ≤ threeBudget n p (limit n p B E) := by
  intro n p
  have h := boxMeasured_spec D η _ (iteration_polynomial D η B E hd he hp)
  exact ⟨by simp only [measuredThree,h.1,(post_measured _ _).1,algorithmThree],
    Nat.add_le_add h.2 (post_measured _ _).2⟩

def faceCharge (n p : ℕ) := n*p + p
def compareCharge (n p : ℕ) := 2*p*(2*n+3)+1
def setupCharge (n p : ℕ) := n*rankCharge n p + 4*n*p + 2*n + 6

def leafMeasured (D : Data I P) (η : ℚ) (H : Finset I) (b : I → Bool) :=
  let q := boxMeasured (faceData D H b) η
  let z := postMeasured D (table (pinQ H b q.1))
  (z.1,faceCharge (Fintype.card I) (Fintype.card P) + (q.2 + z.2))

theorem leaf_measured (D : Data I P) (H : Finset I) (b : I → Bool) (η : ℚ)
    (B E : ℕ) (hd : encoded B D) (he : 0 < η) (hp : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    (leafMeasured D η H b).1 = roundQ D (table (faceSolve D η H b)) ∧
    (leafMeasured D η H b).2 ≤ faceCharge n p + threeBudget n p (limit n p B E) := by
  intro n p
  have h := boxMeasured_spec _ η _ (branch_iterations D H b η B E hd he hp)
  exact ⟨by simp only [leafMeasured,h.1,(post_measured _ _).1,faceSolve],
    Nat.add_le_add_left (Nat.add_le_add h.2 (post_measured _ _).2) _⟩

def treeMeasured (D : Data I P) (η : ℚ) (H : Finset I) :
    List I → (I → Bool) → (I → ℚ) × ℕ
  | [],b => let z := leafMeasured D η H b
            (table z.1,z.2)
  | i::s,b =>
    let l := treeMeasured D η H s (Function.update b i false)
    let u := treeMeasured D η H s (Function.update b i true)
    (table (chooseQ D l.1 u.1),l.2 + u.2 + compareCharge (Fintype.card I) (Fintype.card P))

def perLeaf (n p T : ℕ) := faceCharge n p + threeBudget n p T + compareCharge n p

theorem tree_measured (D : Data I P) (H : Finset I) (η : ℚ) (B E : ℕ) (hd : encoded B D)
    (he : 0 < η) (hp : 1/η ≤ 2^E) (s : List I) (b : I → Bool) :
    let n := Fintype.card I
    let p := Fintype.card P
    (treeMeasured D η H s b).1 =
      (branchLoop D (fun a => roundQ D (table (faceSolve D η H a))) s b).1 ∧
    (treeMeasured D η H s b).2 + compareCharge n p ≤
      2^s.length * perLeaf n p (limit n p B E) := by
  intro n p
  induction s generalizing b with
  | nil =>
    have h := leaf_measured D H b η B E hd he hp
    refine ⟨by simp only [treeMeasured,h.1,branchLoop],?_⟩
    rw [List.length_nil,pow_zero,one_mul]
    exact Nat.add_le_add_right h.2 _
  | cons i s ih =>
    have h := ih (Function.update b i false)
    have g := ih (Function.update b i true)
    rw [treeMeasured,branchLoop,List.length_cons,pow_succ,mul_comm _ 2,mul_assoc,two_mul]
    dsimp only
    rw [h.1,g.1]
    refine ⟨rfl,?_⟩
    exact le_trans (le_of_eq (by dsimp [n,p];ring)) (Nat.add_le_add h.2 g.2)

/-- Share the computed threshold and rank across all tests for membership
in H. Computing the total energy and the individual row energies separately
is included in the setup charge. -/
def heavyMeasured (D : Data I P) (ε η : ℚ) :=
  let t := thresholdQ D ε
  let H := univ.filter fun i => t < ∑ j, D.rows i j ^ 2
  let z := treeMeasured D η H (H.sort (· ≤ ·)) (fun _ => false)
  (z.1,setupCharge (Fintype.card I) (Fintype.card P) + z.2)

theorem heavy_measured (D : Data I P) (ε η : ℚ) (B E : ℕ) (hd : encoded B D)
    (he : 0 < η) (hp : 1/η ≤ 2^E) (he' : 0 < ε)
    (hr : 0 < ((rowsR D).rank:ℝ)) (hv : 0 < total (rowsR D)) :
    let n := Fintype.card I
    let p := Fintype.card P
    (heavyMeasured D ε η).1 = (heavySolve D ε η).1 ∧
    (heavyMeasured D ε η).2 ≤ setupCharge n p +
      2^⌈3*((rowsR D).rank:ℝ)/ε⌉₊ * perLeaf n p (limit n p B E) := by
  intro n p
  let H := heavyQ D ε
  have hl : H.card ≤ ⌈3*((rowsR D).rank:ℝ)/ε⌉₊ := by
    rw [show H = _ from heavyQ_spec D ε]
    exact Nat.cast_le.mp ((heavy_card (rowsR D) ε _ (Rat.cast_pos.mpr he') hr hv).le.trans
      (Nat.le_ceil _))
  have h := tree_measured D H η B E hd he hp (H.sort (· ≤ ·)) (fun _ => false)
  rw [length_sort] at h
  exact ⟨h.1,Nat.add_le_add_left (((Nat.le_add_right _ _).trans h.2).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl))) _⟩

end Atlas.Discrepancy.Ellipsoid
