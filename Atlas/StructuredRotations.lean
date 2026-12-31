import Atlas.StructuredProfiles
import Mathlib.Data.Nat.Sqrt

/-! Orthogonal generators over the rationals. The planner receives each
forward matrix with its transpose as inverse. Givens planes are products
of two Householder reflections with a rational half-angle parameter. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {m n k : ℕ}

abbrev SquareQ (k : ℕ) := Matrix (Fin (k+1)) (Fin (k+1)) ℚ
abbrev ColumnQ (k : ℕ) := Fin (k+1) → ℚ

/-- The wrapper forces both dimensions of the matrix before a later product.
The unit argument keeps partial application from tabulating rows on every lookup. -/
@[noinline] def buildTable (M : SquareQ k) : SquareQ k × Unit :=
  let tab := Vector.ofFn fun i => Vector.ofFn (M i)
  (Matrix.of fun i j => tab[i][j],())

scoped notation:max "storeMatrix " M:arg => Prod.fst (buildTable M)

theorem storeMatrix_eq (M : SquareQ k) : storeMatrix M = M := by
  ext i j
  simp [buildTable]

structure Rotation (k : ℕ) where
  mat : SquareQ k
  rowsUnit : mat * matᵀ = 1

theorem Rotation.columnsUnit (U : Rotation k) : U.matᵀ * U.mat = 1 :=
  Matrix.mul_eq_one_comm.mp U.rowsUnit

def Rotation.gaugePair (U : Rotation k) : Gauge k := ⟨U.mat,U.matᵀ⟩

theorem Rotation.inverse_ok (U : Rotation k) : U.gaugePair.OK := by
  intro i j
  simpa only [Matrix.mul_apply,Matrix.one_apply,Rotation.gaugePair] using
    congrFun (congrFun U.rowsUnit i) j

def Rotation.identity (k : ℕ) : Rotation k := ⟨1,by simp⟩

def Rotation.transposeQ (U : Rotation k) : Rotation k :=
  ⟨U.matᵀ,by rw [transpose_transpose,U.columnsUnit]⟩

def Rotation.composeQ (U V : Rotation k) : Rotation k :=
  ⟨storeMatrix (U.mat * V.mat),by
    rw [storeMatrix_eq,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V.mat,V.rowsUnit,
      Matrix.one_mul,U.rowsUnit]⟩

def Rotation.tryMatrix (M : SquareQ k) : Option (Rotation k) :=
  if h : M * Mᵀ = 1 then some ⟨M,h⟩ else none

theorem tryMatrix_complete (M : SquareQ k) (h : M * Mᵀ = 1) :
    Rotation.tryMatrix M = some ⟨M,h⟩ := by simp [Rotation.tryMatrix,h]

def normalSq (x : ColumnQ k) := ∑ i, x i ^ 2

def reflectMatrix (x : ColumnQ k) : SquareQ k :=
  let a := 2 / normalSq x
  Matrix.of fun i j => (if i = j then 1 else 0) - a * x i * x j

theorem reflect_symmetric (x : ColumnQ k) : (reflectMatrix x)ᵀ = reflectMatrix x := by
  ext i j
  simp only [reflectMatrix,transpose_apply,of_apply,eq_comm (a := j) (b := i)]
  ring

theorem reflect_unit (x : ColumnQ k) : reflectMatrix x * (reflectMatrix x)ᵀ = 1 := by
  ext i j
  let a := 2/normalSq x
  have ha : a * a * normalSq x = 2 * a := by
    unfold a
    by_cases e : normalSq x = 0
    · simp [e]
    field_simp;ring
  rw [reflect_symmetric,Matrix.mul_apply,Matrix.one_apply]
  have expand (l : Fin (k+1)) :
      reflectMatrix x i l * reflectMatrix x l j =
        (if i = l then (if l = j then 1 else 0) else 0) -
        (if i = l then a * x l * x j else 0) -
        (if l = j then a * x i * x l else 0) +
        (a*a * x i * x j) * x l ^ 2 := by
    simp only [reflectMatrix,of_apply,a]
    split_ifs <;> ring
  simp_rw [expand]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum]
  simp only [sum_ite_eq,mem_univ,ite_true,sum_ite_eq']
  change _ + a * a * x i * x j * normalSq x = _
  linear_combination x i * x j * ha

def householder (x : ColumnQ k) : Rotation k :=
  ⟨storeMatrix (reflectMatrix x),by rw [storeMatrix_eq];exact reflect_unit x⟩

def basisQ (i : Fin (k+1)) : ColumnQ k := fun l => if l = i then 1 else 0

/-- In distinct axes the 2 by 2 block has cosine (1-t²)/(1+t²) and
sine 2t/(1+t²). Setting t to 1/2 gives the 3-4-5 rotation. -/
def planeQ (i j : Fin (k+1)) (t : ℚ) : Rotation k :=
  (householder (fun l => basisQ i l + t*basisQ j l)).composeQ (householder (basisQ i))

theorem basis_normal (i j : Fin (k+1)) (t : ℚ) (h : i ≠ j) :
    normalSq (fun l => basisQ i l + t*basisQ j l) = 1+t^2 := by
  simp only [normalSq,basisQ,add_sq,Finset.sum_add_distrib,ite_pow,zero_pow,
    OfNat.ofNat_ne_zero,not_false_eq_true,mul_ite,mul_zero,mul_one,one_pow,
    sum_ite_eq',mem_univ,ite_true,h.symm,if_false]
  simp [h.symm]

theorem plane_block (i j : Fin (k+1)) (t : ℚ) (h : i ≠ j) :
    let G := (planeQ i j t).mat
    G i i = (1-t^2)/(1+t^2) ∧ G j j = (1-t^2)/(1+t^2) ∧
    G j i = 2*t/(1+t^2) ∧ G i j = -(2*t/(1+t^2)) := by
  let v := fun l => basisQ i l + t*basisQ j l
  have he (u l : Fin (k+1)) :
      reflectMatrix (basisQ i) u l = if u = l then (if l = i then -1 else 1) else 0 := by
    have p : normalSq (basisQ i) = 1 := by simp [normalSq,basisQ]
    simp only [reflectMatrix,of_apply,p,basisQ]
    by_cases h1 : u = l
    · subst u;by_cases p : l = i <;> norm_num [p]
    by_cases h2 : u = i
    · subst u;simp [h1,Ne.symm h1]
    simp [h1,h2]
  have hu (u l : Fin (k+1)) :
      (planeQ i j t).mat u l = reflectMatrix v u l * (if l = i then -1 else 1) := by
    simp only [planeQ,Rotation.composeQ,storeMatrix_eq,householder,Matrix.mul_apply,he,mul_ite,
      mul_zero,sum_ite_eq',mem_univ,ite_true]
    rfl
  have p : normalSq v = 1+t^2 := basis_normal i j t h
  have ne : 1+t^2 ≠ 0 := by positivity
  dsimp only
  simp only [hu,reflectMatrix,of_apply,p]
  simp [v,basisQ,h,h.symm]
  constructor <;> (field_simp;ring)

def mixLevel (width level : ℕ) (U : Rotation k) :=
  (List.finRange (k+1)).foldl (fun V i =>
    let stride := 2^level
    if !Nat.testBit (i.val % width) level && (i.val % width + stride < width) then
      if h : i.val + stride < k+1 then V.composeQ (planeQ i ⟨_,h⟩ (1/2)) else V
    else V) U

/-- width = K gives global mixing. A divisor of K gives independent
butterflies on equal consecutive slices, including non-power-of-two widths. -/
def butterflyQ (k width : ℕ) : Rotation k :=
  (List.range (width.log2+1)).foldl (fun u l => mixLevel width l u) (Rotation.identity k)

def reverseQ (k : ℕ) : Rotation k :=
  ⟨Matrix.of fun i j => if i = j.rev then 1 else 0, by
    ext i j
    simp [Matrix.mul_apply,Matrix.one_apply,Fin.rev_injective.eq_iff,← Fin.rev_eq_iff,ite_mul]⟩

def walshSigns (k : ℕ) : SquareQ k :=
  storeMatrix (Matrix.of fun i j => (-1:ℚ)^((Nat.digits 2 (i.val &&& j.val)).sum))

def sylvesterOrder (K : ℕ) := 2^K.log2 = K

instance orderDec (K : ℕ) : Decidable (sylvesterOrder K) := by
  unfold sylvesterOrder;infer_instance

/-- The normalized Sylvester matrix is a rational rotation for orders 4^s.
At the other Sylvester orders its unnormalized signs still permit exact scoring. -/
def hadamardQ (k : ℕ) : Option (Rotation k) :=
  let K := k+1
  let h := K.sqrt
  if sylvesterOrder K ∧ h^2 = K then
    Rotation.tryMatrix (storeMatrix (Matrix.of fun i j => walshSigns k i j / h))
  else none

end Atlas.Preconditioning.Fold.Structured
