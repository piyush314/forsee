import Atlas.SolverCost

/-! Bit growth for rational arithmetic in one step of the box solver.
A bound A means |numerator| and denominator are at most 2^A. All expressions
below for output widths are polynomials in the input widths and dimensions.
The bounds hold for every partial sum, independently of the summation order. -/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix
open scoped Matrix
variable {I P : Type*} [Fintype I] [Fintype P]
variable {a b : ℕ} {x y : ℚ}

theorem size_nat {m : ℕ} (h : m ≤ 2^a) : sized a (m:ℚ) := by
  simp only [sized,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
  exact ⟨h,Nat.one_le_pow _ _ (by decide)⟩

theorem size_int {m : ℤ} (h : m.natAbs ≤ 2^a) : sized a (m:ℚ) := by
  rw [sized,Rat.num_intCast,Rat.den_intCast]
  exact ⟨h,Nat.one_le_pow _ _ (by decide)⟩

theorem size_neg (h : sized a x) : sized a (-x) := by
  simpa [sized] using h

theorem size_absQ (h : sized a x) : sized a |x| := by
  rcases le_total 0 x with e|e
  · rwa [abs_of_nonneg e]
  rw [abs_of_nonpos e]
  exact size_neg h

theorem size_mul (h : sized a x) (g : sized b y) : sized (a+b) (x*y) := by
  have hd := Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.mul_den_dvd x y)
  have he := congrArg Int.natAbs (Rat.mul_num_den' x y)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  unfold sized
  rw [pow_add]
  refine ⟨?_,hd.trans (Nat.mul_le_mul h.2 g.2)⟩
  apply le_of_mul_le_mul_right _ (Nat.mul_pos x.den_pos y.den_pos)
  rw [← mul_assoc,he]
  exact Nat.mul_le_mul (Nat.mul_le_mul h.1 g.1) hd

theorem size_add (h : sized a x) (g : sized b y) : sized (a+b+1) (x+y) := by
  have hd := Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.add_den_dvd x y)
  have he := congrArg Int.natAbs (Rat.add_num_den' x y)
  have hs := Int.natAbs_add_le (x.num * (y.den:ℤ)) (y.num * (x.den:ℤ))
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he hs
  unfold sized
  rw [pow_succ,pow_add,mul_two]
  refine ⟨?_,(hd.trans (Nat.mul_le_mul h.2 g.2)).trans (Nat.le_add_right _ _)⟩
  apply le_of_mul_le_mul_right _ (Nat.mul_pos x.den_pos y.den_pos)
  rw [← mul_assoc,he]
  apply Nat.mul_le_mul _ hd
  exact hs.trans (Nat.add_le_add (Nat.mul_le_mul h.1 g.2)
    ((Nat.mul_le_mul g.1 h.2).trans_eq (mul_comm _ _)))

theorem size_sub (h : sized a x) (g : sized b y) : sized (a+b+1) (x-y) := by
  rw [sub_eq_add_neg]; exact size_add h (size_neg g)

theorem size_inv (h : sized a x) : sized a x⁻¹ := by
  by_cases hx : x = 0
  · rw [hx,_root_.inv_zero]; exact zero_size _
  have hn := Rat.num_ne_zero.mpr hx
  have hd : (x.den:ℤ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have e : x⁻¹ = Rat.divInt x.den x.num := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,← inv_div, Rat.num_div_den]
  rw [e]
  have hl := Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd x.den hn) hd
  have hu := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd x.den x.num) hn
  rw [Int.natAbs_natCast] at hl hu
  exact ⟨hl.trans h.2,hu.trans h.1⟩

theorem size_div (h : sized a x) (g : sized b y) : sized (a+b) (x/y) := by
  rw [div_eq_mul_inv]; exact size_mul h (size_inv g)

theorem size_sq (h : sized a x) : sized (a+a) (x^2) := by
  rw [sq]; exact size_mul h h

omit [Fintype I] in
theorem size_sum (s : Finset I) (f : I → ℚ) (h : ∀ i, sized a (f i)) :
    sized (s.card * (a+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero_size _
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_not_mem hi,Nat.succ_mul]
    exact sized_mono (by omega) (size_add (h i) ih)

theorem size_sum_all (f : I → ℚ) (h : ∀ i, sized a (f i)) :
    sized (Fintype.card I * (a+1)) (∑ i, f i) := by
  simpa only [card_univ] using size_sum univ f h

theorem size_root (h : sized a x) : sized (a+a+1+a) (approxRoot x) := by
  have hh : Nat.sqrt (x.num.natAbs * x.den) + 1 ≤ 2^(a+a+1) := by
    rw [pow_succ,pow_add,mul_two]
    exact Nat.add_le_add ((Nat.sqrt_le_self _).trans (Nat.mul_le_mul h.1 h.2))
      (Nat.mul_pos (by positivity) (by positivity))
  exact size_div (size_nat hh) (size_nat h.2)

theorem size_floor (h : sized a x) : sized (a+1) (⌊x⌋:ℚ) := by
  apply size_int
  have hh : |(⌊x⌋:ℚ)| ≤ 2^(a+1) := by
    have hx := abs_le.mp (size_abs a x h)
    rw [abs_le,pow_succ]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x,
      one_le_pow₀ (n:=a) (by norm_num : (1:ℚ) ≤ 2)]
  rw [← Int.cast_abs,← Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem size_snap (h : sized a x) (g : sized b y) :
    sized (b+a+1+a) (snap x y) := size_mul (size_floor (size_div g h)) h

theorem size_one : sized 0 1 := by unfold sized; decide
theorem size_two : sized 1 2 := by unfold sized; decide
theorem size_sixteen : sized 4 16 := by unfold sized; decide

def residualBits (n B S : ℕ) := B+n*(S+B+1)+1

def costBits (n p B S : ℕ) := p*(residualBits n B S + residualBits n B S + 1)

def cutBits (n p B S : ℕ) := p*(1+residualBits n B S+B+1)

omit [Fintype P] in
theorem size_residual (D : Data I P) (x : I → ℚ) (B S : ℕ) (hd : encoded B D)
    (hx : ∀ i, sized S (x i)) (j : P) :
    sized (residualBits (Fintype.card I) B S) (residualQ D x j) :=
  size_add (hd.2 j) (size_sum_all _ fun i => size_mul (hx i) (hd.1 i j))

theorem size_loss (D : Data I P) (x : I → ℚ) (B S : ℕ) (hd : encoded B D)
    (hx : ∀ i, sized S (x i)) :
    sized (costBits (Fintype.card I) (Fintype.card P) B S) (costQ D x) :=
  size_sum_all _ fun j => size_sq (size_residual D x B S hd hx j)

theorem size_cut (D : Data I P) (x : I → ℚ) (B S : ℕ) (hd : encoded B D)
    (hx : ∀ i, sized S (x i)) (i : I) :
    sized (cutBits (Fintype.card I) (Fintype.card P) B S) (cutQ D x i) := by
  unfold cutQ
  split
  · exact size_sum_all _ fun j => size_mul
      (size_mul size_two (size_residual D x B S hd hx j)) (hd.1 i j)
  · unfold boundaryQ
    split_ifs
    · exact sized_mono (Nat.zero_le _) (size_neg size_one)
    · exact sized_mono (Nat.zero_le _) size_one
    · exact zero_size _

theorem size_gap (x g : I → ℚ) (S G : ℕ) (hx : ∀ i, sized S (x i))
    (hg : ∀ i, sized G (g i)) :
    sized (Fintype.card I * (G+S+G+1+1)) (gapQ x g) := by
  refine size_sum_all _ fun i => size_sub (size_mul (hg i) (hx i)) ?_
  rcases le_total 0 (g i) with h|h
  · rw [min_eq_left h]; exact zero_size _
  · rw [min_eq_right h]; exact hg _

theorem size_face (D : Data I P) [LinearOrder I] [LinearOrder P]
    (H : Finset I) (b : I → Bool) (B : ℕ) (hd : encoded B D) :
    encoded (B+Fintype.card I*(B+1)+1) (faceData D H b) := by
  simp only [faceData,table_eq,encoded]
  constructor
  · intro i j
    split
    · exact zero_size _
    · exact sized_mono (by omega) (hd.1 i j)
  · intro j
    refine size_add (hd.2 j) (size_sum_all _ fun i => ?_)
    split
    · exact hd.1 _ _
    · exact zero_size _

end Atlas.Discrepancy.Ellipsoid
