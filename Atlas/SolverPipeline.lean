import Atlas.SolverRound

/-!
# Heavy-row enumeration with computed starts

A branch absorbs its fixed rows into the offset, zeros their coefficients,
solves the remaining relaxation on a full cube and pins the fixed entries.
Depth-first enumeration carries the winning binary vector and a leaf count.
-/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def faceData (D : Data I P) (H : Finset I) (b : I → Bool) : Data I P :=
  ⟨fun i j => if i ∈ H then 0 else D.rows i j,
   table (fun j => D.bias j + ∑ i, if i ∈ H ∧ b i = true then D.rows i j else 0)⟩

def pinQ (H : Finset I) (b : I → Bool) (x : I → ℚ) :=
  fun i => if i ∈ H then (if b i then 1 else 0) else x i

noncomputable section
def pinR (H : Finset I) (b : I → Bool) (x : I → ℝ) :=
  fun i => if i ∈ H then (if b i then 1 else 0) else x i

end

def faceSolve (D : Data I P) (η : ℚ) (H : Finset I) (b : I → Bool) :=
  pinQ H b (boxSolve (faceData D H b) η)

def thresholdQ (D : Data I P) (ε : ℚ) :=
  ε * (∑ i, ∑ j, D.rows i j ^ 2) / (3 * rankQ D)

def heavyQ (D : Data I P) (ε : ℚ) :=
  univ.filter (fun i => thresholdQ D ε < ∑ j, D.rows i j ^ 2)

def branchLoop (D : Data I P) (f : (I → Bool) → I → ℚ) :
    List I → (I → Bool) → (I → ℚ) × ℕ
  | [], b => (table (f b),1)
  | i::s, b =>
    let l := branchLoop D f s (Function.update b i false)
    let u := branchLoop D f s (Function.update b i true)
    (table (chooseQ D l.1 u.1),l.2+u.2)

def enumerateQ (D : Data I P) (η : ℚ) (H : Finset I) :=
  branchLoop D (fun b => roundQ D (table (faceSolve D η H b))) (H.sort (· ≤ ·)) (fun _ => false)

def heavySolve (D : Data I P) (ε η : ℚ) := enumerateQ D η (heavyQ D ε)

theorem face_identity (D : Data I P) (H : Finset I) (b : I → Bool) (x : I → ℝ) :
    objective (faceData D H b) x = objective D (pinR H b x) := by
  unfold objective loss
  apply congrArg energy
  funext j
  simp only [biasR,rowsR,liftV,imageVec,of_apply,faceData,table_eq,Rat.cast_add,Rat.cast_sum,
    add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ H <;> cases hb : b i <;> simp [pinR,h,hb]

theorem faceSolve_spec (D : Data I P) (η : ℚ) (hη : 0 < η) (H : Finset I) (b : I → Bool) :
    let z := liftV (faceSolve D η H b)
    Box z ∧ Matches H (fun i => b i.val) z ∧ ∀ w, Box w → Matches H (fun i => b i.val) w →
      objective D z ≤ objective D w + η := by
  have e : liftV (faceSolve D η H b) =
      pinR H b (liftV (boxSolve (faceData D H b) η)) := by
    ext i
    by_cases h : i ∈ H <;> cases hb : b i <;> simp [faceSolve,pinQ,pinR,liftV,h,hb]
  rw [e]
  obtain ⟨hx,hqp⟩ := boxSolve_spec (faceData D H b) η hη
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ H
    · cases hb : b i <;> simp [pinR,h,hb]
    simpa [pinR,h] using hx i
  · intro i
    simp [pinR,i.property]
  · intro w hw hm
    have hw' : pinR H b w = w := by
      ext i
      by_cases h : i ∈ H
      · simpa [pinR,h] using (hm ⟨i,h⟩).symm
      · simp [pinR,h]
    have hp := hqp w hw
    rw [face_identity,face_identity,hw'] at hp
    exact hp

theorem heavyQ_spec (D : Data I P) (ε : ℚ) :
    heavyQ D ε = heavy (rowsR D) (ε * total (rowsR D) / (3*(rowsR D).rank)) := by
  ext i
  rw [heavyQ,heavy,mem_filter,mem_filter]
  simp only [thresholdQ,rankQ_spec,energy,total,rowsR,of_apply]
  exact_mod_cast Iff.rfl

omit [LinearOrder P] in
theorem branchLoop_spec (D : Data I P) (f : (I → Bool) → I → ℚ)
    (hf : ∀ b, Binary (liftV (f b))) (s : List I) (b : I → Bool) :
    let z := branchLoop D f s b
    z.2 = 2^s.length ∧ Binary (liftV z.1) ∧
    ∀ y : I → Bool, objective D (liftV z.1) ≤
      objective D (liftV (f (fun i => if i ∈ s then y i else b i))) := by
  induction s generalizing b with
  | nil => simp [branchLoop,table_eq,hf]
  | cons i s ih =>
    rw [branchLoop]
    simp only [table_eq]
    let C := fun a => (branchLoop D f s (Function.update b i a)).1
    have h (a : Bool) := ih (Function.update b i a)
    have hc := choose_spec D (C false) (C true)
      (binary_box (h false).2.1) (binary_box (h true).2.1)
    refine ⟨?_,?_,?_⟩
    · rw [(h false).1,(h true).1,List.length_cons,pow_succ,mul_two]
    · unfold chooseQ
      split
      · exact (h false).2.1
      · exact (h true).2.1
    · intro y
      have e : (fun k => if k ∈ i::s then y k else b k) =
          (fun k => if k ∈ s then y k else Function.update b i (y i) k) := by
        ext k
        by_cases hki : k = i
        · subst k; simp
        simp [hki]
      rw [e]
      apply le_trans _ ((h (y i)).2.2 y)
      cases y i
      · exact hc.2.1
      · exact hc.2.2

theorem enumerateQ_spec (D : Data I P) (η : ℚ) (hη : 0 < η) (τ : ℝ) (ht : 0 ≤ τ) :
    let H := heavy (rowsR D) τ
    let z := enumerateQ D η H
    z.2 = 2^H.card ∧ Binary (liftV z.1) ∧ ∀ w, Binary w →
      objective D (liftV z.1) ≤ objective D w + ((rowsR D).rank:ℝ)*τ/4 + η := by
  intro H z
  let f := fun b => roundQ D (table (faceSolve D η H b))
  have spec (b : I → Bool) :
      Binary (liftV (f b)) ∧ Matches H (fun i => b i.val) (liftV (f b)) ∧
      ∀ w, Binary w → Matches H (fun i => b i.val) w →
        objective D (liftV (f b)) ≤ objective D w + ((rowsR D).rank:ℝ)*τ/4 + η := by
    obtain ⟨hx,hb,hqp⟩ := faceSolve_spec D η hη H b
    unfold f
    rw [table_eq,roundQ_spec]
    exact ordered_face_round _ _ τ η ht _ _ hx hb hqp
  have hz := branchLoop_spec D f (fun b => (spec b).1) (H.sort (· ≤ ·)) (fun _ => false)
  refine ⟨hz.1.trans (by rw [length_sort]), hz.2.1,?_⟩
  intro w hw
  let y := fun i => decide (w i = 1)
  apply (hz.2.2 y).trans
  apply (spec _).2.2 w hw
  intro i
  rcases hw i.val with h|h <;> simp [mem_sort,i.property,y,h]

theorem heavySolve_spec (D : Data I P) (ε η : ℚ) (he : 0 < ε) (hη : 0 < η)
    (hr : 0 < ((rowsR D).rank:ℝ)) (hv : 0 < total (rowsR D)) :
    let z := heavySolve D ε η
    z.2 ≤ 2^⌈3*((rowsR D).rank:ℝ)/ε⌉₊ ∧ Binary (liftV z.1) ∧
    ∀ w, Binary w → objective D (liftV z.1) ≤ objective D w + ε*(total (rowsR D)/12) + η := by
  have he' : 0 < (ε:ℝ) := by positivity
  let τ := (ε:ℝ) * total (rowsR D) / (3*(rowsR D).rank)
  have ht : 0 ≤ τ := by unfold τ; positivity
  rw [heavySolve,heavyQ_spec]
  obtain ⟨hc,hz,hb⟩ := enumerateQ_spec D η hη τ ht
  refine ⟨?_,hz,fun w hw => ?_⟩
  · rw [hc]
    apply Nat.pow_le_pow_right (by decide)
    have h := (heavy_card (rowsR D) ε _ he' hr hv).le.trans (Nat.le_ceil _)
    exact Nat.cast_le.mp h
  · simpa only [τ,heavy_penalty _ _ _ hr] using hb w hw

end Atlas.Discrepancy.Ellipsoid
