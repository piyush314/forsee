import Atlas.JacobiBudget

/-! A counterexample to sending only the plane budget to infinity. For
every fixed precision b, a two-column rational input produces a positive
definite Gram matrix for which even the first rotation is rejected. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {k : ℕ}

theorem bisect_interior (f : ℚ → ℚ) (bits : ℕ) (x y : ℚ) (h : x ≤ y) :
    let d := (y-x)/2^(bits+1)
    x+d ≤ bisectQ f bits x y ∧ bisectQ f bits x y ≤ y-d := by
  induction bits generalizing x y with
  | zero => simp only [bisectQ,pow_one];constructor <;> linarith
  | succ n ih =>
    dsimp only
    rw [bisectQ,pow_succ _ (n+1)]
    have hxy : 0 ≤ (y-x)/2^(n+1) := div_nonneg (sub_nonneg.mpr h) (by positivity)
    have h1 : (y-x)/2^(n+1) ≤ y-x := div_le_self (sub_nonneg.mpr h)
      (one_le_pow₀ (by norm_num))
    split
    · rw [←div_div]
      constructor <;> linarith
    split
    · have h2 := ih x ((x+y)/2) (by linarith)
      rw [show ((x+y)/2-x)/2^(n+1)=(y-x)/(2^(n+1)*2) by ring] at h2
      dsimp only at h2
      constructor <;> linarith
    · have h2 := ih ((x+y)/2) y (by linarith)
      rw [show (y-(x+y)/2)/2^(n+1)=(y-x)/(2^(n+1)*2) by ring] at h2
      dsimp only at h2
      constructor <;> linarith

theorem frozen_pivot (a d : ℚ) (bits : ℕ) (h : |d-a| = 32*(2^(bits+1))^2) :
    let t := bisectQ (offPolynomial a 2 d) bits 0 1
    2 ≤ |offPolynomial a 2 d t / (1+t^2)^2| := by
  intro t
  let R : ℚ := 2^(bits+1)
  have hr : 0 < R := by unfold R;positivity
  have h1 : 1/R ≤ t ∧ t ≤ 1-1/R := by
    simpa only [sub_zero,zero_add] using bisect_interior (offPolynomial a 2 d) bits 0 1 zero_le_one
  have hr' : 0 < 1/R := by positivity
  have ht : 0 ≤ t := by linarith
  have ht' : t ≤ 1 := by linarith
  have ht2 : 1/R ≤ 1-t^2 := by nlinarith
  have hu : 0 ≤ 1-t^2 := hr'.le.trans ht2
  have he : 0 ≤ |d-a| := abs_nonneg _
  have hp : 64 ≤ |(d-a)*(1-t^2)*(2*t)| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℚ)≤2) ht)]
    calc
      _ = |d-a| * (1/R) * (2*(1/R)) := by
        rw [h];change _ = 32*R^2 * _ * _
        field_simp;ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ht2 he)
        (mul_le_mul_of_nonneg_left h1.1 (by norm_num)) (by positivity) (by positivity)
  have hl : |2*((1-t^2)^2-(2*t)^2)| ≤ 8 := by
    have hs : (1-t^2)^2 ≤ 1 := pow_le_one₀ hu (by nlinarith)
    have ht4 : (2*t)^2 ≤ 4 := by nlinarith
    rw [abs_le];constructor <;> nlinarith [sq_nonneg (1-t^2)]
  have hb : 56 ≤ |offPolynomial a 2 d t| := by
    have hx := abs_sub (offPolynomial a 2 d t) (2*((1-t^2)^2-(2*t)^2))
    rw [show offPolynomial a 2 d t - _ = (d-a)*(1-t^2)*(2*t) by
      unfold offPolynomial; ring] at hx
    linarith
  have hd : (1+t^2)^2 ≤ 4 := by nlinarith [sq_le_sq' (a:=1+t^2) (b:=2) (by nlinarith) (by nlinarith)]
  rw [abs_div,show |(1+t^2)^2| = (1+t^2)^2 from abs_of_nonneg (sq_nonneg _),
    le_div_iff₀ (by positivity)]
  linarith

def frozenInput (bits : ℕ) : Rows 2 1 := ![![1,1],![0,4*2^(bits+1)]]
def frozenMatrix (bits : ℕ) : SquareQ 1 := !![2,2;2,2+32*(2^(bits+1))^2]

theorem frozen_gram (bits : ℕ) :
    gramQ (frozenInput bits) (frozenInput bits) = frozenMatrix bits := by
  have h : power (frozenInput bits) ≠ 0 := by
    simp [power,frozenInput,Fin.sum_univ_two];positivity
  have hp : gramWeight (frozenInput bits) (frozenInput bits) = 1 := div_self h
  rw [gramQ,hp,one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frozenInput,frozenMatrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem frozen_mass (bits : ℕ) : offMass (frozenMatrix bits) = 8 := by
  rw [offMass,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  norm_num [frozenMatrix]

theorem frozen_entries (bits : ℕ) (p q : Fin 2) (hne : p ≠ q) :
    frozenMatrix bits p q = 2 ∧ |frozenMatrix bits q q - frozenMatrix bits p p| =
      32*(2^(bits+1))^2 := by
  have aux (r : ℚ) (hr : 0 ≤ r) :
      let M : SquareQ 1 := !![2,2;2,2+r]
      M p q = 2 ∧ |M q q - M p p| = r := by
    fin_cases p <;> fin_cases q
    · exact (hne rfl).elim
    · simp [abs_of_nonneg hr]
    · dsimp only
      rw [abs_sub_comm]
      simp [abs_of_nonneg hr]
    · exact (hne rfl).elim
  exact aux _ (by positivity)

theorem bad_plane (bits : ℕ) (M : SquareQ k) (hm : Mᵀ = M) (h : (maxAxis M).1 ≠ (maxAxis M).2)
    (he : ∀ p q, p ≠ q → M p q = 2 ∧ |M q q - M p p| = 32*(2^(bits+1))^2) :
    offMass M ≤ offMass (compressQ M (jacobiPlane M bits)) := by
  let i := (maxAxis M).1
  let j := (maxAxis M).2
  change i ≠ j at h
  obtain ⟨hb,hd⟩ := he i j h
  let t := bisectQ (offPolynomial (M i i) 2 (M j j)) bits 0 1
  have hp : jacobiPlane M bits = planeQ i j t := by
    unfold jacobiPlane
    change (if M i j = 0 ∨ i = j then Rotation.identity k else planeQ i j (bisectQ (offPolynomial (M i i) (M i j) (M j j)) bits 0 1)) = _
    rw [if_neg (not_or.mpr ⟨by rw [hb];norm_num,h⟩),hb]
  have he' : 2 ≤ |compressQ M (planeQ i j t) i j| := by
    rw [pivot_value M hm h t,hb]
    exact frozen_pivot _ _ _ hd
  rw [hp,pivot_decrease M hm h t,hb]
  have hsq := pow_le_pow_left₀ (by norm_num) he' 2
  rw [sq_abs] at hsq
  linarith

theorem frozen_bad (bits : ℕ) :
    let M := frozenMatrix bits
    offMass M ≤ offMass (compressQ M (jacobiPlane M bits)) := by
  exact bad_plane bits (frozenMatrix bits) (by rw [←frozen_gram];exact gram_symmetric _ _)
    (axis_distinct _ (by rw [frozen_mass];norm_num)) (frozen_entries bits)

theorem fixed_precision_stalls (bits fuel t : ℕ) :
    (spectralRun (gramQ (frozenInput bits) (frozenInput bits)) t bits fuel).residualSq = 8 := by
  let M := frozenMatrix bits
  let U := Rotation.identity 1
  have h : compressQ M U = M := by simp [compress_eq,U,Rotation.identity]
  have hstop : jacobiLoop M bits fuel U = U := by
    cases fuel with
    | zero => rfl
    | succ n =>
      have hx : ¬ offMass (compressQ M (U.composeQ (jacobiPlane M bits))) < offMass M := by
        rw [compress_compose,h]
        exact not_lt.mpr (frozen_bad bits)
      rw [jacobiLoop]
      simp only [storeMatrix_eq,h,if_neg hx,ite_self]
  rw [frozen_gram]
  simp only [spectralRun,orderedFrame,storeMatrix_eq,compress_reorder,
    off_permutation _ _ (descending_bijective _)]
  change offMass (compressQ M (jacobiLoop M bits fuel U)) = 8
  rw [hstop,h];exact frozen_mass bits

end Atlas.Preconditioning.Fold.Structured
