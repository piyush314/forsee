import Atlas.SolverCuts

/-!
# Verified box solver

Stop at an exact first-order certificate or return the best feasible point
seen before the determinant budget is exhausted. The comparison argument
uses a real cube around each comparator, so boundary minimizers and singular
least-squares problems require no special treatment.
-/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix Real
open scoped Matrix
variable {I P : Type*} [Fintype I] [Fintype P]

def precisionBits (D : Data I P) (η : ℚ) := (⌈capQ D / η⌉₊).log2 + 1

def iterationBudget (n b : ℕ) := 8192 * n^2 * (n + 2*b + 3)

theorem precision_ok (D : Data I P) (η : ℚ) (hη : 0 < η) :
    (1 / (2:ℝ)^precisionBits D η) * (capQ D:ℝ) ≤ η := by
  have hp : capQ D / η ≤ 2^precisionBits D η :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_log2_self (n := ⌈capQ D / η⌉₊)).le)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast (div_le_iff₀ hη).mp hp

theorem determinant_budget (n b : ℕ) (hn : 0 < n) :
    exp (-((iterationBudget n b:ℕ):ℝ)*(delta n:ℝ)/32) * (n:ℝ)^n <
      (((1/(2:ℝ)^b)^2)/4)^n := by
  have e : -((iterationBudget n b:ℕ):ℝ)*(delta n:ℝ)/32 =
      (n:ℝ) * -(n+2*(b:ℝ)+3) := by
    unfold iterationBudget delta
    push_cast
    field_simp
    ring
  rw [e,exp_nat_mul,← mul_pow]
  apply pow_lt_pow_left₀ _ (by positivity) hn.ne'
  have hx : (2:ℝ)^(2*b+2) ≤ exp (2*(b:ℝ)+3) := by
    have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) h (2*b+2)).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  have ha : (n:ℝ) * (2:ℝ)^(2*b+2) < exp (n+2*(b:ℝ)+3) := by
    rw [add_assoc,exp_add]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (by linarith [add_one_le_exp (n:ℝ)]) hx (by positivity) (exp_pos _)
  rw [exp_neg,inv_mul_eq_div,div_pow,one_pow,div_div,div_lt_div_iff₀ (exp_pos _) (by positivity),
    one_mul]
  rw [pow_add,mul_comm 2 b,pow_mul] at ha
  norm_num at ha
  linarith

variable [LinearOrder I]

def search (D : Data I P) (η : ℚ) : ℕ → ℕ → State I → (I → ℚ) → (I → ℚ)
  | 0, _, _, best => best
  | fuel+1, k, s, best =>
    let g := table (cutQ D s.center)
    let b := table (chooseQ D (candidateQ s.center) best)
    if feasibleQ s.center = true ∧ gapQ s.center g ≤ η then b
    else search D η fuel (k+1) (advanceGrid k s g) b

def boxSolve (D : Data I P) (η : ℚ) : I → ℚ :=
  if Fintype.card I = 0 then 0
  else search D η (iterationBudget (Fintype.card I) (precisionBits D η)) 0 (initial I) 0

theorem search_feasible (D : Data I P) (η : ℚ) (fuel k : ℕ) (s : State I) (best : I → ℚ)
    (hb : Box (liftV best)) :
    let res := search D η fuel k s best
    Box (liftV res) ∧ objective D (liftV res) ≤ objective D (liftV best) := by
  induction fuel generalizing k s best with
  | zero => exact ⟨hb,le_rfl⟩
  | succ fuel ih =>
    have h := choose_spec D _ best (candidate_box s.center) hb
    rw [search]
    simp only [table_eq]
    split
    · exact ⟨h.1,h.2.2⟩
    · exact ⟨(ih _ _ _ h.1).1,(ih _ _ _ h.1).2.trans h.2.2⟩

theorem initial_matrix :
    liftM (initial I).matrix = (Fintype.card I:ℝ) • (1 : Matrix I I ℝ) := by
  ext i j
  simp [initial,liftM,Matrix.one_apply]; split <;> simp

theorem initial_inside (x : I → ℝ) (hx : Box x) :
    inside (liftM (initial I).matrix) (liftV (initial I).center) x := by
  intro z
  have h : (∑ i, x i ^ 2) ≤ (Fintype.card I:ℝ) := by
    have h' : ∀ i, x i ^ 2 ≤ 1 := fun i => by nlinarith [(hx i).1,(hx i).2]
    simpa using sum_le_sum (s := univ) (fun i _ => h' i)
  rw [initial_matrix,show liftV (initial I).center = 0 from by ext i; simp [liftV,initial],
    sub_zero,form_scale,form,one_mulVec,mul_comm,← lengthSq,len_sum,dotProduct]
  exact (sum_mul_sq_le_sq_mul_sq univ z x).trans (mul_le_mul_of_nonneg_left h (by positivity))

variable [Nonempty I]

theorem initial_invariant : invariant (initial I) 0 := by
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  unfold invariant
  rw [initial_matrix]
  refine ⟨?_,?_,?_⟩
  · unfold IsHermitian
    simp
  · intro z
    rw [form_scale,form,one_mulVec,pow_zero,div_one]
    exact mul_le_mul_of_nonneg_right hn (len_nn _)
  · intro z
    rw [form_scale,form,one_mulVec,pow_zero,mul_one]
    exact le_rfl

theorem search_spec (D : Data I P) (η : ℚ) (y : I → ℝ) (hy : Box y)
    (b : ℕ) (he : (1/(2:ℝ)^b)*(capQ D:ℝ) ≤ η)
    (fuel k : ℕ) (s : State I) (best : I → ℚ)
    (hk : fuel+k = iterationBudget (Fintype.card I) b)
    (hs : invariant s k)
    (hd : (liftM s.matrix).det ≤ exp (-(k:ℝ)*(delta (Fintype.card I):ℝ)/32) *
      (Fintype.card I:ℝ)^Fintype.card I)
    (hcube : ∀ u, Box u → inside (liftM s.matrix) (liftV s.center)
      (fun i => (1-1/(2:ℝ)^b)*y i+(1/(2:ℝ)^b)*u i))
    (hb : Box (liftV best)) :
    objective D (liftV (search D η fuel k s best)) ≤ objective D y + η := by
  let ρ := 1/(2:ℝ)^b
  have hr : ρ ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num))
    |>.trans (by norm_num)
  induction fuel generalizing k s best with
  | zero =>
    rw [zero_add] at hk
    rw [hk] at hd
    have hl := det_lower hs.1 (by positivity) (cube_lower _ _ _ _ hcube)
    exact False.elim (not_lt_of_ge (hl.trans hd) (determinant_budget _ b Fintype.card_pos))
  | succ fuel ih =>
    rw [search]
    simp only [table_eq]
    have h := choose_spec D _ best (candidate_box s.center) hb
    split
    · next ok =>
      apply h.2.1.trans
      have hgap := ok.2
      rw [cutQ,if_pos ok.1] at hgap
      rw [candidateQ,if_pos ok.1]
      exact (gap_cert D s.center y hy).trans (add_le_add le_rfl (Rat.cast_le.mpr hgap))
    · by_cases good : objective D (liftV (chooseQ D (candidateQ s.center) best)) ≤
          objective D y + η
      · exact (search_feasible D η _ _ _ _ h.1).2.trans good
      have bad := (lt_of_not_ge good).trans_le h.2.1
      have strict (u : I → ℝ) (hu : Box u) :
          liftV (cutQ D s.center) ⬝ᵥ ((fun i => (1-ρ)*y i+ρ*u i) - liftV s.center) < 0 := by
        have m := mix_bound D y u hy hu ρ (by unfold ρ; positivity) hr
        exact cut_strict D s.center _ m.1 ((m.2.trans (add_le_add le_rfl he)).trans_lt bad)
      have hg : liftV (cutQ D s.center) ≠ 0 := by
        intro hz
        simpa [hz] using strict y hy
      obtain ⟨inv,det,keep,_⟩ := advance_spec k k le_rfl s _ hg hs
      refine ih (k+1) _ _ (by omega) inv ?_ (fun u hu =>
        keep _ (hcube u hu) (strict u hu).le) h.1
      apply det.trans
      apply (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans_eq
      rw [← mul_assoc,← exp_add,Nat.cast_succ]
      congr 2
      ring

omit [Nonempty I] in
theorem boxSolve_spec (D : Data I P) (η : ℚ) (hη : 0 < η) :
    Box (liftV (boxSolve D η)) ∧
    ∀ y, Box y → objective D (liftV (boxSolve D η)) ≤ objective D y + η := by
  have hz : Box (liftV (0 : I → ℚ)) := by intro i; simp [liftV]
  unfold boxSolve
  split
  · next h =>
    haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp h
    refine ⟨hz,fun y _ => ?_⟩
    rw [Subsingleton.elim (liftV (0 : I → ℚ)) y]
    exact le_add_of_nonneg_right (by positivity)
  · next h =>
    haveI : Nonempty I := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
    refine ⟨(search_feasible D η _ _ _ _ hz).1, fun y hy =>
      search_spec D η y hy _ (precision_ok D η hη) _ 0 _ _ (by simp) initial_invariant ?_ ?_ hz⟩
    · simp [initial_matrix,det_smul]
    · intro u hu
      have h : 1/(2:ℝ)^precisionBits D η ≤ 1 := by
        rw [div_le_iff₀ (by positivity),one_mul]
        exact one_le_pow₀ (by norm_num)
      exact initial_inside _ (mix_bound D y u hy hu _ (by positivity) h).1

end Atlas.Discrepancy.Ellipsoid
