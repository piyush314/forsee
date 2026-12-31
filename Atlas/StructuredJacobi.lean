import Atlas.StructuredHead

/-! Finite rational spectral screening. Each update uses a dyadic bisection
of a two-axis off-diagonal entry. Orthogonality is exact. A step is accepted
only if the exact off-diagonal squared norm decreases. The certificate in
StructuredSpectrum bounds the sorted eigenvalue errors even at fuel zero. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {m n k : ℕ}

def descending {F : Type} [LinearOrder F] (x : Fin m → F) (i : Fin m) :=
  let s := (List.finRange m).mergeSort (fun i j => decide (x j ≤ x i))
  s.get ⟨i.val,by simp [s]⟩

theorem descending_bijective {F : Type} [LinearOrder F] (x : Fin m → F) :
    Function.Bijective (descending x) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j h
  have hn := (List.mergeSort_perm (List.finRange m)
    (fun i j => decide (x j ≤ x i))).symm.nodup (List.nodup_finRange m)
  have hh := congrArg Fin.val (hn.get_inj_iff.mp h)
  exact Fin.ext hh

theorem descending_order {F : Type} [LinearOrder F] (x : Fin m → F) :
    Antitone (fun i => x (descending x i)) := by
  intro i j h
  rcases eq_or_lt_of_le h with rfl|h
  · exact le_rfl
  let le := fun i j => decide (x j ≤ x i)
  have hs := List.sorted_mergeSort (le := le)
    (by simp only [le,decide_eq_true_eq]; exact fun a b c h1 h2 => h2.trans h1)
    (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact fun i j => le_total _ _)
    (List.finRange m)
  exact of_decide_eq_true (List.pairwise_iff_get.mp hs
    ⟨i.val,by simp⟩ ⟨j.val,by simp⟩ h)

def reorderQ (U : Rotation k) (r : Fin (k+1) → Fin (k+1)) (hr : Function.Bijective r) :
    Rotation k :=
  ⟨storeMatrix (U.mat.submatrix id r), by
    rw [storeMatrix_eq,transpose_submatrix,← Matrix.submatrix_mul _ _ _ r _ hr,U.rowsUnit]
    rfl⟩

def compressQ (M : SquareQ k) (U : Rotation k) :=
  storeMatrix (U.matᵀ * M) * U.mat

theorem compress_eq (M : SquareQ k) (U : Rotation k) :
    compressQ M U = U.matᵀ * M * U.mat := by simp [compressQ,storeMatrix_eq]

theorem compress_reorder (M : SquareQ k) (U : Rotation k) (r : Fin (k+1) → Fin (k+1))
    (hr : Function.Bijective r) :
    compressQ M (reorderQ U r hr) = (compressQ M U).submatrix r r := by
  simp only [compress_eq,reorderQ,storeMatrix_eq,transpose_submatrix]
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

def offMass (M : SquareQ k) :=
  ∑ i, ∑ j, if i = j then 0 else M i j ^ 2

theorem off_permutation (M : SquareQ k) (r : Fin (k+1) → Fin (k+1)) (hr : Function.Bijective r) :
    offMass (M.submatrix r r) = offMass M := by
  refine sum_bijective r hr (fun _ => by simp) (fun i _ => ?_)
  refine sum_bijective r hr (fun _ => by simp) (fun j _ => ?_)
  simp only [submatrix_apply,hr.1.eq_iff]

/-- Off-diagonal numerator of a rational Jacobi plane. Its value at 1 is
the negative of its value at 0. -/
def offPolynomial (a b d t : ℚ) :=
  b*((1-t^2)^2-(2*t)^2) + (d-a)*(1-t^2)*(2*t)

def bisectQ (f : ℚ → ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0,lo,hi => (lo+hi)/2
  | n+1,lo,hi =>
    let z := (lo+hi)/2
    if f z = 0 then z else
    if f lo * f z ≤ 0 then bisectQ f n lo z else bisectQ f n z hi

def maxAxis (M : SquareQ k) :=
  let val := fun i j => if i = j then 0 else -|M i j|
  let best := materialize fun i => firstMin (val i)
  let i := firstMin fun i => val i (best i)
  (i,best i)

theorem max_axis (M : SquareQ k) (i j : Fin (k+1)) (hne : i ≠ j) :
    |M i j| ≤ |M (maxAxis M).1 (maxAxis M).2| := by
  let val := fun i j => if i = j then 0 else -|M i j|
  let best := materialize fun i => firstMin (val i)
  let a := firstMin fun i => val i (best i)
  have h1 : val a (best a) ≤ val i (best i) := first_min (fun l => val l (best l)) i
  have h2 : val i (best i) ≤ val i j := by rw [show best = _ from materialize_eq _];exact first_min _ _
  have h := h1.trans h2
  change |M i j| ≤ |M a (best a)|
  simp only [val,if_neg hne] at h
  split at h
  · exact le_trans (by linarith : |M i j| ≤ 0) (abs_nonneg _)
  exact neg_le_neg_iff.mp h

def jacobiPlane (M : SquareQ k) (bits : ℕ) : Rotation k :=
  let (i,j) := maxAxis M
  if M i j = 0 ∨ i = j then Rotation.identity k else
    let f := offPolynomial (M i i) (M i j) (M j j)
    planeQ i j (bisectQ f bits 0 1)

def jacobiLoop (M : SquareQ k) (bits : ℕ) : ℕ → Rotation k → Rotation k
  | 0,U => U
  | fuel+1,U =>
    let D := storeMatrix (compressQ M U)
    if offMass D = 0 then U else
    let V := U.composeQ (jacobiPlane D bits)
    if offMass (compressQ M V) < offMass D then jacobiLoop M bits fuel V else U

theorem jacobi_nonincrease (M : SquareQ k) (bits fuel : ℕ) (U : Rotation k) :
    offMass (compressQ M (jacobiLoop M bits fuel U)) ≤ offMass (compressQ M U) := by
  induction fuel generalizing U with
  | zero => exact le_rfl
  | succ n ih =>
    rw [jacobiLoop]
    simp only [storeMatrix_eq]
    split
    · exact le_rfl
    split
    · next h => exact (ih _).trans h.le
    exact le_rfl

def orderedFrame (M : SquareQ k) (bits fuel : ℕ) : Rotation k :=
  let U := jacobiLoop M bits fuel (Rotation.identity k)
  let D := storeMatrix (compressQ M U)
  let x := materialize D.diag
  reorderQ U (descending x) (descending_bijective x)

theorem ordered_frame (M : SquareQ k) (bits fuel : ℕ) :
    Antitone (compressQ M (orderedFrame M bits fuel)).diag ∧
    offMass (compressQ M (orderedFrame M bits fuel)) ≤ offMass M := by
  unfold orderedFrame
  simp only [materialize_eq,compress_reorder,storeMatrix_eq]
  refine ⟨descending_order (compressQ M (jacobiLoop M bits fuel (Rotation.identity k))).diag,?_⟩
  rw [off_permutation _ _ (descending_bijective _)]
  refine (jacobi_nonincrease _ _ _ _).trans ?_
  simp [compress_eq,Rotation.identity]

def gramWeight (A : Rows m k) (B : Rows n k) := power A / power B

def gramQ (A : Rows m k) (B : Rows n k) : SquareQ k :=
  let X := Matrix.of A
  let Y := Matrix.of B
  Xᵀ * X + gramWeight A B • (Yᵀ * Y)

theorem gram_symmetric (A : Rows m k) (B : Rows n k) : (gramQ A B)ᵀ = gramQ A B := by
  simp [gramQ,storeMatrix_eq,transpose_mul]

theorem gram_trace (A : Rows m k) (B : Rows n k) (hb : power B ≠ 0) :
    trace (gramQ A B) = 2*power A := by
  have h {r : ℕ} (X : Rows r k) : trace ((Matrix.of X)ᵀ * Matrix.of X) = power X := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,of_apply,power,sq]
    exact sum_comm
  simp only [gramQ,storeMatrix_eq,trace_add,trace_smul,smul_eq_mul,h,gramWeight,div_mul_cancel₀ _ hb]
  ring

theorem compress_trace (M : SquareQ k) (U : Rotation k) : trace (compressQ M U) = trace M := by
  rw [compress_eq,trace_mul_cycle,U.rowsUnit,Matrix.one_mul]

structure SpectrumQ (k : ℕ) where
  matrix : SquareQ k
  basis : Rotation k
  diagonal : ColumnQ k
  headEnergy : ℚ
  tailEnergy : ℚ
  residualSq : ℚ

def spectralRun (M : SquareQ k) (t bits fuel : ℕ) : SpectrumQ k :=
  let G := storeMatrix M
  let U := orderedFrame G bits fuel
  let D := storeMatrix (compressQ G U)
  let h := ∑ i, if i.val < t then D i i else 0
  ⟨G,U,materialize D.diag,h,trace D - h,offMass D⟩

def spectralData (A : Rows m k) (B : Rows n k) (t bits fuel : ℕ) : Option (SpectrumQ k) :=
  if power A = 0 ∨ power B = 0 then none else some (spectralRun (gramQ A B) t bits fuel)

theorem spectral_energy (A : Rows m k) (B : Rows n k) (t bits fuel : ℕ) (r : SpectrumQ k)
    (hr : spectralData A B t bits fuel = some r) :
    r.headEnergy + r.tailEnergy = 2*power A ∧ Antitone r.diagonal ∧
    r.residualSq ≤ offMass (gramQ A B) := by
  unfold spectralData at hr
  split at hr
  · contradiction
  · next hp =>
    obtain rfl := Option.some.inj hr
    simp only [spectralRun,storeMatrix_eq,materialize_eq,add_sub_cancel,add_sub_cancel_right,
      add_sub_cancel_left,compress_trace,gram_trace A B (not_or.mp hp).2]
    exact ⟨trivial,ordered_frame _ _ _⟩

end Atlas.Preconditioning.Fold.Structured
