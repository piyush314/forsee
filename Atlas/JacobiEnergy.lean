import Atlas.JacobiBisection

/-! Exact decrease of the squared off-diagonal Frobenius norm under a
rational two-axis rotation. The proof separates the invariant total norm
from the two changed diagonal terms. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {k : ℕ}

def frobMass (M : SquareQ k) := ∑ i, ∑ j, M i j^2

theorem frob_trace (M : SquareQ k) : frobMass M = trace (M*Mᵀ) := by
  simp only [frobMass,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem compress_frob (M : SquareQ k) (U : Rotation k) :
    frobMass (compressQ M U) = frobMass M := by
  rw [frob_trace,frob_trace,compress_eq,transpose_mul,transpose_mul,transpose_transpose,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ U.mat U.matᵀ,U.rowsUnit,Matrix.mul_one,
    Matrix.mul_assoc _ M,← Matrix.mul_assoc M,← Matrix.mul_assoc,trace_mul_cycle,U.rowsUnit,Matrix.one_mul]

theorem compress_compose (M : SquareQ k) (U V : Rotation k) :
    compressQ M (U.composeQ V) = compressQ (compressQ M U) V := by
  simp only [compress_eq,Rotation.composeQ,storeMatrix_eq,transpose_mul,Matrix.mul_assoc]

theorem compress_symmetric {M : SquareQ k} (h : Mᵀ = M) (U : Rotation k) :
    (compressQ M U)ᵀ = compressQ M U := by
  rw [compress_eq,transpose_mul,transpose_mul,transpose_transpose,h,Matrix.mul_assoc]

theorem off_frob (M : SquareQ k) :
    offMass M + ∑ i, M i i^2 = frobMass M := by
  unfold offMass frobMass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => M i j ^ 2) (mem_univ i)]
  simp only [if_true,zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j hj => if_neg (Ne.symm (mem_erase.mp hj).1)

theorem off_nonnegative (M : SquareQ k) : 0 ≤ offMass M := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split <;> positivity

theorem entry_bound (M : SquareQ k) (i j : Fin (k+1)) : |M i j| ≤ frobMass M + 1 := by
  have h : M i j ^ 2 ≤ frobMass M :=
    (single_le_sum (f := fun p => M i p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun q => ∑ p, M q p ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (M i j - 1),sq_nonneg (M i j + 1)]

theorem plane_formula (i j : Fin (k+1)) (t : ℚ) (u l : Fin (k+1)) :
    (planeQ i j t).mat u l =
      reflectMatrix (fun p => basisQ i p + t*basisQ j p) u l * (if l = i then -1 else 1) := by
  have he (p q : Fin (k+1)) :
      reflectMatrix (basisQ i) p q = if p = q then (if q = i then -1 else 1) else 0 := by
    have h : normalSq (basisQ i) = 1 := by simp [normalSq,basisQ]
    simp only [reflectMatrix,of_apply,h,basisQ]
    by_cases h1 : p = q
    · subst p;by_cases b : q = i <;> norm_num [b]
    by_cases h2 : p = i
    · subst p;simp [h1,Ne.symm h1]
    simp [h1,h2]
  simp only [planeQ,Rotation.composeQ,storeMatrix_eq,householder,Matrix.mul_apply,he,mul_ite,
    mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem plane_else {i j p : Fin (k+1)} (t : ℚ) (hi : p ≠ i) (hj : p ≠ j)
    (q : Fin (k+1)) :
    (planeQ i j t).mat q p = (if q = p then 1 else 0) ∧
    (planeQ i j t).mat p q = (if p = q then 1 else 0) := by
  by_cases h : p = q
  · subst q; simp [plane_formula,reflectMatrix,basisQ,hi,hj]
  simp [plane_formula,reflectMatrix,basisQ,hi,hj,h]

theorem plane_diag_else (M : SquareQ k) {i j p : Fin (k+1)} (t : ℚ)
    (hi : p ≠ i) (hj : p ≠ j) : compressQ M (planeQ i j t) p p = M p p := by
  simp only [compress_eq,Matrix.mul_apply,transpose_apply,(plane_else t hi hj _).1,ite_mul,
    mul_ite,mul_zero,zero_mul,mul_one,one_mul,sum_ite_eq',mem_univ,ite_true]

theorem sum_two_axes (f : Fin (k+1) → ℚ) {i j : Fin (k+1)} (h : i ≠ j)
    (hx : ∀ p, p ≠ i → p ≠ j → f p = 0) : ∑ p, f p = f i + f j := by
  rw [← add_sum_erase _ f (mem_univ i),sum_eq_single_of_mem j
    (mem_erase.mpr ⟨h.symm,mem_univ _⟩) (fun p hp => hx p (mem_erase.mp hp).1)]

theorem plane_entry (M : SquareQ k) {i j p q : Fin (k+1)} (t : ℚ) (h : i ≠ j)
    (hp : p = i ∨ p = j) (hq : q = i ∨ q = j) :
    let V := (planeQ i j t).mat
    compressQ M (planeQ i j t) p q =
      (V i p * M i i + V j p * M j i) * V i q +
      (V i p * M i j + V j p * M j j) * V j q := by
  let V := (planeQ i j t).mat
  have col (l : Fin (k+1)) : (Vᵀ * M) p l = V i p * M i l + V j p * M j l := by
    rw [Matrix.mul_apply,sum_two_axes _ h]
    · rfl
    intro r hi hj
    have e : r ≠ p := by rcases hp with rfl|rfl <;> assumption
    rw [transpose_apply,show V r p = 0 from ((plane_else t hi hj p).2.trans (if_neg e)),zero_mul]
  rw [compress_eq,Matrix.mul_apply,sum_two_axes _ h]
  · change (Vᵀ * M) p i * V i q + (Vᵀ * M) p j * V j q = _
    rw [col,col]
  intro r hi hj
  have e : r ≠ q := by rcases hq with rfl|rfl <;> assumption
  rw [(plane_else t hi hj q).2,if_neg e,mul_zero]

theorem plane_block_mass (a b d c s : ℚ) (h : c^2+s^2 = 1) :
    ((c*a + s*b)*c + (c*b+s*d)*s)^2 +
    ((-s*a + c*b)*(-s) + (-s*b+c*d)*c)^2 +
    2*((c*a + s*b)*(-s)+(c*b+s*d)*c)^2 =
    a^2 + d^2 + 2*b^2 := by
  calc
    _ = (a^2+d^2+2*b^2)*(c^2+s^2)^2 := by ring
    _ = _ := by rw [h,one_pow,mul_one]

theorem pivot_value (M : SquareQ k) (hm : Mᵀ = M)
    {i j : Fin (k+1)} (h : i ≠ j) (t : ℚ) :
    compressQ M (planeQ i j t) i j =
      offPolynomial (M i i) (M i j) (M j j) t / (1+t^2)^2 := by
  have hji : M j i = M i j := congrFun (congrFun hm i) j
  obtain ⟨h1,h2,h3,h4⟩ := plane_block i j t h
  rw [plane_entry M t h (.inl rfl) (.inr rfl),hji,h1,h2,h3,h4]
  have hne : 1+t^2 ≠ 0 := by positivity
  unfold offPolynomial
  field_simp
  ring

theorem pivot_balance (M : SquareQ k) (hm : Mᵀ = M)
    {i j : Fin (k+1)} (h : i ≠ j) (t : ℚ) :
    let D := compressQ M (planeQ i j t)
    D i i^2 + D j j^2 + 2*D i j^2 = M i i^2 + M j j^2 + 2*M i j^2 := by
  have hji : M j i = M i j := congrFun (congrFun hm i) j
  obtain ⟨h1,h2,h3,h4⟩ := plane_block i j t h
  dsimp only
  rw [plane_entry M t h (.inl rfl) (.inl rfl),plane_entry M t h (.inr rfl) (.inr rfl),
    plane_entry M t h (.inl rfl) (.inr rfl),hji,h1,h2,h3,h4]
  apply plane_block_mass
  have hne : 1+t^2 ≠ 0 := by positivity
  field_simp
  ring

theorem pivot_decrease (M : SquareQ k) (hm : Mᵀ = M)
    {i j : Fin (k+1)} (h : i ≠ j) (t : ℚ) :
    let D := compressQ M (planeQ i j t)
    offMass D = offMass M - 2*(M i j^2 - D i j^2) := by
  intro D
  have e := sum_two_axes (fun p => D p p^2 - M p p^2) h
    (fun p hi hj => by dsimp only [D]; rw [plane_diag_else M t hi hj,sub_self])
  rw [sum_sub_distrib] at e
  have hf : frobMass D = frobMass M := compress_frob _ _
  have he : D i i^2 + D j j^2 + 2*D i j^2 = M i i^2 + M j j^2 + 2*M i j^2 :=
    pivot_balance M hm h t
  dsimp only at e
  linear_combination off_frob D - off_frob M + hf - e - he

end Atlas.Preconditioning.Fold.Structured
