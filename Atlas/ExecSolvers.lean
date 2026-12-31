import Atlas.ExecEnumeration
import Atlas.ExecBox
import Atlas.ExecPost

/-! Arithmetic execution of Algorithm 3 and heavy enumeration. Every premise
is about the input. The calls, their widths, and the two gate bounds are
derived by following the instrumented runs. -/
namespace Atlas.Discrepancy.Execution
open Ellipsoid BitCost Finset
variable {I P : Type} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def runThree (D : Data I P) (η : ℚ) :=
  let a := boxRun D η
  let b := postRun D (table a.1)
  (b.1,a.2 ++ b.2)

def threeLimit (n p B E : ℕ) := boxLimit n p (limit n p B E) + postLimit n p

def threeWidth (n p B E A : ℕ) :=
  boxWidth n p (limit n p B E) B A + postWidth n p B (startBits n p B E)

theorem three_execution (D : Data I P) (η : ℚ) (B E A : ℕ) (hd : encoded B D)
    (ha : sized A η) (he : 0 < η) (hp : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    let z := runThree D η
    z.1 = algorithmThree D η ∧ Billed z.2 (threeLimit n p B E) (threeWidth n p B E A) := by
  intro n p
  let T := limit n p B E
  have ht := iteration_polynomial D η B E hd he hp
  obtain ⟨eq,le⟩ := box_run_spec D η T ht
  have h₁ := Receipt.mk le (box_run_legal D η T B A hd ha he ht)
  have hs : ∀ i, sized (startBits n p B E) (table (boxRun D η).1 i) := by
    rw [table_eq,eq]
    exact boxSolve_size _ _ he _ ht
  have h₂ := Receipt.mk (post_run_spec _ _).2 (post_run_legal hd hs)
  exact ⟨by simp only [runThree,(post_run_spec _ _).1,eq,algorithmThree],
    ((h₁.widen (Nat.le_add_right _ _)).cat (h₂.widen (Nat.le_add_left _ _))).bill⟩

def runLeaf (D : Data I P) (η : ℚ) (H : Finset I) : Leaf I := fun b =>
  let u := faceRun D H b
  let a := boxRun u.1 η
  let z := postRun D (table (pinQ H b a.1))
  (z.1,u.2 ++ a.2 ++ z.2)

def leafLimit (n p B E : ℕ) := faceLimit n p + boxLimit n p (limit n p B E) + postLimit n p

def leafWidth (n p B E A : ℕ) :=
  faceWidth n B + 1 + boxWidth n p (limit n p B E) (faceWidth n B) A +
  postWidth n p B (startBits n p B E)

def returnBits (n p B E : ℕ) := reductionBits n p B (startBits n p B E)

theorem leaf_execution (D : Data I P) (η : ℚ) (H : Finset I) (b : I → Bool)
    (B E A : ℕ) (hd : encoded B D) (ha : sized A η) (he : 0 < η) (hp : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    let z := runLeaf D η H b
    z.1 = roundQ D (table (faceSolve D η H b)) ∧
    Receipt z.2 (leafLimit n p B E) (leafWidth n p B E A) ∧
    ∀ i, sized (returnBits n p B E) (z.1 i) := by
  intro n p
  let T := limit n p B E
  obtain ⟨hu,h₁⟩ := face_run_spec D H b B hd
  have ht := branch_iterations D H b η B E hd he hp
  have hf := size_face D H b B hd
  obtain ⟨eq,le⟩ := box_run_spec (faceData D H b) η T ht
  have h₂ := Receipt.mk le (box_run_legal _ η T (faceWidth n B) A hf ha he ht)
  have hs : ∀ i, sized (startBits n p B E) (table (pinQ H b (boxRun (faceData D H b) η).1) i) := by
    rw [table_eq,eq]
    exact faceSolve_size D H b η B E hd he hp
  have h₃ := Receipt.mk (post_run_spec _ _).2 (post_run_legal hd hs)
  have hc := (h₁.widen (Nat.le_add_right _ _)).cat (h₂.widen (Nat.le_add_left _ _))
  simp only [runLeaf,hu]
  refine ⟨by rw [(post_run_spec _ _).1,eq];rfl,
    (hc.widen (Nat.le_add_right _ _) |>.cat (h₃.widen (Nat.le_add_left _ _))),?_⟩
  rw [(post_run_spec _ _).1,table_eq,eq]
  exact (face_round_widths D H b η B E hd he hp).2.2.1

def runHeavy (D : Data I P) (ε η : ℚ) :=
  let a := initRun D ε
  let r := branchRun D (runLeaf D η a.1) (a.1.sort (· ≤ ·)) (fun _ => false)
  (r.1,a.2 ++ r.2)

def heavyLimit (n p B E : ℕ) := initLimit n p + (leafLimit n p B E + nodeLimit n p)

def heavyWidth (n p B E A : ℕ) :=
  initWidth n p B A + branchBits n p B (returnBits n p B E) (leafWidth n p B E A)

theorem heavy_execution (D : Data I P) (ε η : ℚ) (B E A : ℕ) (hd : encoded B D)
    (ha : sized A η) (hf : sized A ε) (he : 0 < η) (hp : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    let z := runHeavy D ε η
    z.1 = heavySolve D ε η ∧
      Billed z.2 (2^(heavyQ D ε).card * heavyLimit n p B E) (heavyWidth n p B E A) := by
  intro n p
  let H := heavyQ D ε
  let f := runLeaf D η H
  have leaf := fun b => leaf_execution D η H b B E A hd ha he hp
  have h₁ := init_receipt D ε A B hd hf
  have h₂ := branch_receipt D f (H.sort (· ≤ ·)) (fun _ => false) hd
    (fun b => (leaf b).2.1) (fun b => (leaf b).2.2) (by rw [length_sort];exact card_le_univ _)
  rw [length_sort] at h₂
  have eq : (fun t => (f t).1) = fun b => roundQ D (table (faceSolve D η H b)) :=
    funext fun b => (leaf b).1
  simp only [runHeavy,init_value]
  constructor
  · rw [branch_value,eq];rfl
  · have h := (h₁.widen (Nat.le_add_right _ _)).cat (h₂.widen (Nat.le_add_left _ _))
    apply Receipt.bill
    apply h.extend
    rw [heavyLimit,mul_add _ (initLimit n p) _]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < (2:ℕ)) (heavyQ D ε).card)) _

end Atlas.Discrepancy.Execution
