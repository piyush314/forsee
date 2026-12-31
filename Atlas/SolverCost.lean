import Atlas.SolverPipeline

/-!
# Precision, iteration and storage bounds

Inputs are encoded by rational coordinates. The precision budget uses the
bit length of an upper bound on the loss range divided by η. A stored
coordinate is bounded by bounding both its reduced numerator and denominator.
-/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix
open scoped Matrix
variable {I P : Type*} [Fintype I] [Fintype P]

def sized (B : ℕ) (x : ℚ) := x.num.natAbs ≤ 2^B ∧ x.den ≤ 2^B

def encoded (B : ℕ) (D : Data I P) :=
  (∀ i j, sized B (D.rows i j)) ∧ ∀ j, sized B (D.bias j)

def precisionLimit (n p B E : ℕ) := p + (n+B)*2 + E + 1

theorem size_abs (B : ℕ) (x : ℚ) (hx : sized B x) : |x| ≤ 2^B := by
  have hd : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have h : |(x.num:ℚ)| ≤ 2^B := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hx.1
  rw [← Rat.num_div_den x,abs_div,abs_of_nonneg (by positivity : 0 ≤ (x.den:ℚ))]
  exact (div_le_self (abs_nonneg _) hd).trans h

theorem precision_polynomial (D : Data I P) (η : ℚ) (B E : ℕ) (hD : encoded B D)
    (he : 0 < η) (he' : 1/η ≤ 2^E) :
    precisionBits D η ≤ precisionLimit (Fintype.card I) (Fintype.card P) B E := by
  let n := Fintype.card I
  let p := Fintype.card P
  have hp : (p:ℚ) ≤ 2^p := by exact_mod_cast (Nat.lt_two_pow_self (n:=p)).le
  have hn : (n:ℚ)+1 ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n))
  have hc : capQ D ≤ 2^(p + (n+B)*2) := by
    have h (j : P) : |D.bias j| + ∑ i, |D.rows i j| ≤ 2^(n+B) := by
      rw [pow_add]
      apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity))
      have hsum : ∑ i, |D.rows i j| ≤ (n:ℚ) * 2^B := by
        simpa [n] using sum_le_sum (s:=univ) fun i _ => size_abs B _ (hD.1 i j)
      linarith [size_abs B _ (hD.2 j)]
    have hs := sum_le_sum (s:=univ) (fun j _ => pow_le_pow_left₀ (by positivity) (h j) 2)
    rw [pow_add,pow_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right hp (by positivity))
    simpa [capQ,p] using hs
  have hceil : ⌈capQ D / η⌉₊ ≤ 2^(p+(n+B)*2+E) := by
    rw [Nat.ceil_le,Nat.cast_pow,Nat.cast_ofNat,pow_add,div_eq_mul_one_div]
    exact mul_le_mul hc he' (by positivity) (by positivity)
  have hl : (⌈capQ D / η⌉₊).log2 < p+(n+B)*2+E+1 := by
    by_cases hz : ⌈capQ D / η⌉₊ = 0
    · rw [hz,Nat.log2_zero]; omega
    exact (Nat.log2_lt hz).mpr (hceil.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  exact hl

theorem iteration_polynomial (D : Data I P) (η : ℚ) (B E : ℕ) (hD : encoded B D)
    (he : 0 < η) (he' : 1/η ≤ 2^E) :
    iterationBudget (Fintype.card I) (precisionBits D η) ≤
    iterationBudget (Fintype.card I) (precisionLimit (Fintype.card I) (Fintype.card P) B E) := by
  have h := precision_polynomial D η B E hD he he'
  unfold iterationBudget
  gcongr

def stateBits (n k : ℕ) := 17 + 4*n + 2*k

def gridDen (n k : ℕ) := (256*n)^2 * n * 2^k

theorem snap_den (n k : ℕ) (y : ℚ) (hn : 0 < n) :
    (snap (grid n k) y).den ≤ 2^(16+3*n+k) := by
  let d := gridDen n k
  have hd : 0 < d := by unfold d gridDen; positivity
  have e : grid n k = 1 / (d:ℚ) := by
    unfold grid delta d gridDen
    push_cast
    field_simp
    ring
  have h : (snap (grid n k) y).den ∣ d := by
    let a : ℤ := ⌊y / grid n k⌋
    have hdvd := Rat.den_dvd a d
    have he : Rat.divInt a d = snap (grid n k) y := by
      unfold snap
      rw [Rat.divInt_eq_div,Int.cast_natCast,show grid n k = 1 / (d:ℚ) from e]
      simp [a,e,div_eq_mul_inv]
    rw [he] at hdvd
    exact_mod_cast hdvd
  apply (Nat.le_of_dvd hd h).trans
  have hb := (Nat.lt_two_pow_self (n := n)).le
  unfold d gridDen
  rw [show 16+3*n+k = (8+n)*2+n+k from by omega,pow_add,pow_add 2 ((8+n)*2),pow_mul,pow_add 2 8]
  norm_num
  gcongr

theorem sized_coord (n k : ℕ) (q : ℚ)
    (hd : q.den ≤ 2^(16+3*n+k)) (hq : |(q:ℝ)| ≤ 2*((n:ℝ)*2^k)) :
    sized (stateBits n k) q := by
  refine ⟨?_,hd.trans (Nat.pow_le_pow_right (by decide) (by unfold stateBits; omega))⟩
  have h : |(q.num:ℝ)| = |(q:ℝ)| * (q.den:ℝ) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den),← abs_mul]
    exact_mod_cast congrArg abs (Rat.mul_den_eq_num q).symm
  have hd' : (q.den:ℝ) ≤ 2^(16+3*n+k) := by exact_mod_cast hd
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have hx : |(q.num:ℝ)| ≤ 2^stateBits n k := by
    rw [h,show stateBits n k = (1+(n+k))+(16+3*n+k) from by unfold stateBits; omega,
      pow_add,pow_add 2 1,pow_one,pow_add 2 n k]
    exact mul_le_mul (hq.trans (by gcongr)) hd' (by positivity) (by positivity)
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at hx
  exact_mod_cast hx

variable [LinearOrder I]

def boundedState (s : State I) (k : ℕ) : Prop :=
  invariant s k ∧
  (∀ i, |liftV s.center i| ≤ 2*((Fintype.card I:ℝ)*2^k)) ∧
  (∀ i, (s.center i).den ≤ 2^(16+3*Fintype.card I+k)) ∧
  ∀ i j, (s.matrix i j).den ≤ 2^(16+3*Fintype.card I+k)

theorem shape_entry_bound (s : State I) (k : ℕ) (hs : invariant s k) (i j : I) :
    |liftM s.matrix i j| ≤ (Fintype.card I:ℝ)*2^k := by
  let e := fun i : I => (Pi.single i 1 : I → ℝ)
  let Q := liftM s.matrix
  let M := (Fintype.card I:ℝ)*2^k
  have h (z : I → ℝ) : 0 ≤ form Q z :=
    (mul_nonneg (by positivity) (len_nn z)).trans (hs.2.1 z)
  have h1 : form Q (e i) ≤ M := by
    simpa [lengthSq,e] using hs.2.2 (e i)
  have h2 : form Q (e j) ≤ M := by
    simpa [lengthSq,e] using hs.2.2 (e j)
  have h3 := h (e i + e j)
  have h4 := h (e i - e j)
  have hc : e i ⬝ᵥ Q *ᵥ e j = Q i j := by simp [e]
  unfold form at h1 h2 h3 h4
  simp only [mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    form_symm hs.1 (e j) (e i),hc] at h3 h4
  change |Q i j| ≤ M
  rw [abs_le]
  have hc' : e j ⬝ᵥ Q *ᵥ e i = Q i j := (form_symm hs.1 (e j) (e i)).trans hc
  constructor <;> linarith

theorem state_size (s : State I) (k : ℕ) (hs : boundedState s k) :
    (∀ i, sized (stateBits (Fintype.card I) k) (s.center i)) ∧
    ∀ i j, sized (stateBits (Fintype.card I) k) (s.matrix i j) := by
  refine ⟨fun i => sized_coord _ _ _ (hs.2.2.1 i) (hs.2.1 i), fun i j =>
    sized_coord _ _ _ (hs.2.2.2 i j) ((shape_entry_bound s k hs.1 i j).trans ?_)⟩
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

variable [Nonempty I]

theorem bounded_initial : boundedState (initial I) 0 := by
  refine ⟨initial_invariant,fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · simp [liftV,initial]
  · simp only [initial,Rat.den_zero]
    exact Nat.one_le_pow _ _ (by decide)
  · by_cases h : i = j
    · subst j
      simp only [initial,smul_apply,smul_eq_mul,one_apply_eq,mul_one,Rat.den_natCast]
      exact Nat.one_le_pow _ _ (by decide)
    simp only [initial,smul_apply,smul_eq_mul,one_apply_ne h,mul_zero,Rat.den_zero]
    exact Nat.one_le_pow _ _ (by decide)

theorem bounded_next (s : State I) (k : ℕ) (hs : boundedState s k)
    (g : I → ℚ) (hg : liftV g ≠ 0) : boundedState (advanceGrid k s g) (k+1) := by
  let n := Fintype.card I
  have hn := Fintype.card_pos (α:=I)
  obtain ⟨inv,_,_,move⟩ := advance_spec k k le_rfl s g hg hs.1
  have hden (y : ℚ) : (snap (grid n k) y).den ≤ 2^(16+3*n+(k+1)) :=
    (snap_den n k y hn).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨inv,fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · let c := liftV s.center i
    let d := liftV (advanceGrid k s g).center i
    let M := (n:ℝ)*2^k
    have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
    have h : (d-c)^2 ≤ 4*M := by
      simpa [lengthSq,d,c,M,n] using move (Pi.single i 1)
    have hc : |c| ≤ 2*M := hs.2.1 i
    have hd : |d-c| ≤ 2*M := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by linarith),sq_abs]
      nlinarith
    rw [pow_succ]
    change |d| ≤ 2*((n:ℝ)*(2^k*2))
    have hb := (abs_add_le (d-c) c).trans (add_le_add hd hc)
    rw [sub_add_cancel] at hb
    unfold M at hb
    linarith
  · simp only [advanceGrid,table_eq]; exact hden _
  · simp only [advanceGrid,tabMatrix_apply]; exact hden _

theorem sized_mono {a b : ℕ} {x : ℚ} (h : a ≤ b) (hx : sized a x) : sized b x :=
  ⟨hx.1.trans (Nat.pow_le_pow_right (by decide) h),
    hx.2.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem zero_size (a : ℕ) : sized a 0 := by
  simp only [sized,Rat.num_zero,Int.natAbs_zero,Nat.zero_le,Rat.den_zero,true_and]
  exact Nat.one_le_pow _ _ (by decide)

omit [LinearOrder I] [Nonempty I] in
theorem cut_nonzero (D : Data I P) (x : I → ℚ) (η : ℚ) (he : 0 < η)
    (h : ¬(feasibleQ x = true ∧ gapQ x (cutQ D x) ≤ η)) : liftV (cutQ D x) ≠ 0 := by
  intro hz
  by_cases hf : feasibleQ x = true
  · have hg : cutQ D x = 0 := by
      ext i
      simpa [liftV] using congrFun hz i
    exact h ⟨hf,by simp [hg, gapQ,he.le]⟩
  · have hz' : Box (0 : I → ℝ) := by intro i; simp
    rw [cutQ,if_neg hf] at hz
    simpa [hz] using boundary_strict x hf 0 hz'

theorem search_size (D : Data I P) (η : ℚ) (he : 0 < η)
    (T fuel k : ℕ) (s : State I) (best : I → ℚ) (ht : fuel + k ≤ T)
    (hs : boundedState s k) (hb : ∀ i, sized (stateBits (Fintype.card I) T) (best i)) :
    ∀ i, sized (stateBits (Fintype.card I) T) (search D η fuel k s best i) := by
  induction fuel generalizing k s best with
  | zero => exact hb
  | succ fuel ih =>
    have ha (i : I) : sized (stateBits (Fintype.card I) T)
        (chooseQ D (candidateQ s.center) best i) := by
      unfold chooseQ
      split
      · unfold candidateQ
        split
        · exact sized_mono (by unfold stateBits; omega) ((state_size s k hs).1 i)
        · exact zero_size _
      · exact hb _
    rw [search]
    simp only [table_eq]
    split
    · exact ha
    · next g =>
      exact ih (k+1) _ _ (by omega) (bounded_next s k hs _ (cut_nonzero D _ η he g)) ha

omit [Nonempty I] in
theorem boxSolve_size (D : Data I P) (η : ℚ) (he : 0 < η) (T : ℕ)
    (ht : iterationBudget (Fintype.card I) (precisionBits D η) ≤ T) :
    ∀ i, sized (stateBits (Fintype.card I) T) (boxSolve D η i) := by
  intro i
  haveI : Nonempty I := ⟨i⟩
  rw [boxSolve,if_neg (Fintype.card_pos (α:=I)).ne']
  exact search_size D η he T _ 0 (initial I) 0 (Nat.add_zero _ ▸ ht) bounded_initial
    (fun _ => zero_size _) i

variable [LinearOrder P]

omit [Nonempty I] in
theorem face_cap (D : Data I P) (H : Finset I) (b : I → Bool) :
    capQ (faceData D H b) ≤ capQ D := by
  simp only [capQ,faceData,table_eq]
  refine sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) ?_ 2
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add (abs_sum_le_sum_abs _ _) le_rfl).trans ?_)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ H <;> cases hb : b i <;> simp [h,hb]

omit [Nonempty I] in
theorem branch_iterations (D : Data I P) (H : Finset I) (b : I → Bool)
    (η : ℚ) (B E : ℕ) (hD : encoded B D) (he : 0 < η) (he' : 1/η ≤ 2^E) :
    iterationBudget (Fintype.card I) (precisionBits (faceData D H b) η) ≤
    iterationBudget (Fintype.card I) (precisionLimit (Fintype.card I) (Fintype.card P) B E) := by
  have h : ⌈capQ (faceData D H b) / η⌉₊ ≤ ⌈capQ D / η⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (face_cap D H b) he.le)
  have h' : precisionBits (faceData D H b) η ≤ precisionBits D η := by
    by_cases hz : ⌈capQ (faceData D H b) / η⌉₊ = 0
    · unfold precisionBits
      rw [hz,Nat.log2_zero]
      omega
    exact (Nat.log2_lt hz).mpr (h.trans_lt Nat.lt_log2_self)
  apply le_trans _ (iteration_polynomial D η B E hD he he')
  unfold iterationBudget
  gcongr

omit [Nonempty I] in
theorem faceSolve_size (D : Data I P) (H : Finset I) (b : I → Bool)
    (η : ℚ) (B E : ℕ) (hD : encoded B D) (he : 0 < η) (he' : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let T := iterationBudget n (precisionLimit n (Fintype.card P) B E)
    ∀ i, sized (stateBits n T) (faceSolve D η H b i) := by
  intro n T i
  unfold faceSolve pinQ
  split
  · split
    · simp only [sized,Rat.num_one,Int.natAbs_one,Rat.den_one,and_self]
      exact Nat.one_le_pow _ _ (by decide)
    · exact zero_size _
  · exact boxSolve_size _ η he T (branch_iterations D H b η B E hD he he') i

end Atlas.Discrepancy.Ellipsoid
