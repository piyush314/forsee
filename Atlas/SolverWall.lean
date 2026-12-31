import Atlas.SolverPivot
import Atlas.SolverComplete

/-!
# Rational width of back substitution and repeated wall steps

Use one signed integer denominator per vector. Back substitution multiplies
the current denominator by one numerator from a pivot column. A wall step
multiplies it by one numerator from the direction. Neither step needs to
multiply all denominators of the current state together again.
-/
namespace Atlas.Discrepancy.Ellipsoid
open Finset
variable {I P : Type*}

def Common (B : ℕ) (x : I → ℚ) : Prop :=
  ∃ (d : ℤ) (z : I → ℤ), (d:ℚ) ≠ 0 ∧ |(d:ℚ)| ≤ 2^B ∧
    ∀ i, (z i:ℚ) = x i * d ∧ |(z i:ℚ)| ≤ 2^B

theorem common_mono {a b : ℕ} {x : I → ℚ} (hle : a ≤ b) (h : Common a x) :
    Common b x := by
  obtain ⟨d,z,hd,hb,hz⟩ := h
  have hpow : (2:ℚ)^a ≤ 2^b := pow_le_pow_right₀ (by norm_num) hle
  exact ⟨d,z,hd,hb.trans hpow,fun i => ⟨(hz i).1,(hz i).2.trans hpow⟩⟩

theorem signed_fraction_size {a : ℕ} {x : ℚ} {d z : ℤ} (hd : (d:ℚ) ≠ 0)
    (hb : |(d:ℚ)| ≤ 2^a) (he : (z:ℚ) = x*d) (hz : |(z:ℚ)| ≤ 2^a) : sized a x := by
  have hf : Rat.divInt z d = x := by
    rw [Rat.divInt_eq_div,he,mul_div_cancel_right₀ _ hd]
  have hdiv := Rat.den_dvd z d
  rw [hf,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hdiv
  have hn : x.den ≤ d.natAbs := Nat.le_of_dvd
    (Int.natAbs_pos.mpr (fun e => hd (by simp [e]))) hdiv
  have hn' : (x.den:ℚ) ≤ |(d:ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hn
  have hm : |(x.num:ℚ)| ≤ 2^a := by
    rw [← Rat.mul_den_eq_num x,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) x.den)]
    rw [he,abs_mul] at hz
    exact (mul_le_mul_of_nonneg_left hn' (abs_nonneg _)).trans hz
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at hm
  exact ⟨by exact_mod_cast hm,by exact_mod_cast hn'.trans hb⟩

theorem common_size {a : ℕ} {x : I → ℚ} (h : Common a x) (i : I) : sized a (x i) := by
  obtain ⟨d,z,hd,hb,hz⟩ := h
  exact signed_fraction_size hd hb (hz i).1 (hz i).2

theorem common_neg {a : ℕ} {x : I → ℚ} (h : Common a x) : Common a (-x) := by
  obtain ⟨d,z,hd,hb,hz⟩ := h
  refine ⟨d,-z,hd,hb,fun i => ?_⟩
  simp only [Pi.neg_apply,Int.cast_neg,abs_neg,neg_mul,(hz i).1]
  exact ⟨trivial,by rw [← (hz i).1];exact (hz i).2⟩

def joinBits (n a : ℕ) := a + a*n

variable [Fintype I]

theorem common_join {a : ℕ} {x : I → ℚ} (hx : ∀ i, sized a (x i)) :
    Common (joinBits (Fintype.card I) a) x := by
  classical
  let d := ∏ i, (x i).den
  let z := fun i => (x i).num * ((∏ j ∈ univ.erase i, (x j).den : ℕ) : ℤ)
  have hd : 0 < d := prod_pos fun i _ => Rat.den_pos _
  have hb : d ≤ 2^(a*Fintype.card I) := by
    unfold d
    apply le_trans (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (hx i).2))
    rw [prod_const,card_univ,pow_mul]
  have hq : (d:ℚ) ≤ 2^(a*Fintype.card I) := by exact_mod_cast hb
  have he (i : I) : (z i:ℚ) = x i * ((d : ℤ):ℚ) := by
    have hh : (x i).den * (∏ j ∈ univ.erase i, (x j).den) = d :=
      mul_prod_erase _ (fun j => (x j).den) (mem_univ _)
    unfold z
    rw [← hh]
    push_cast
    rw [← mul_assoc,Rat.mul_den_eq_num]
  refine ⟨d,z,by exact_mod_cast hd.ne',?_,fun i => ⟨he i,?_⟩⟩
  · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hq.trans (pow_le_pow_right₀ (by norm_num) (by unfold joinBits;omega))
  · rw [he i,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) d),joinBits,pow_add]
    exact mul_le_mul (size_abs _ _ (hx i)) hq (by positivity) (by positivity)

def backBits (n B : ℕ) := joinBits n B + n

variable [LinearOrder I]

theorem common_orient {a : ℕ} {h : I → ℚ} (hh : Common a h) : Common a (orientQ h) := by
  unfold orientQ
  split_ifs <;> first | exact hh | exact common_neg hh

theorem common_back {a b : ℕ} (D : Data I P) (i : I) (j : P) (h : I → ℚ)
    (hp : D.rows i j ≠ 0) (hh : Common a h) (hv : Common b (fun k => D.rows k j)) :
    Common (a+(b+Fintype.card I)) (backQ D i j h) := by
  obtain ⟨d,z,hd,hd',hz⟩ := hh
  obtain ⟨s,v,hs,hs',hv⟩ := hv
  have hi : (v i:ℚ) ≠ 0 := by rw [(hv i).1];exact mul_ne_zero hp hs
  have hm {u : ℤ} (hu : |(u:ℚ)| ≤ 2^a) (k : I) :
      |((u * v k : ℤ):ℚ)| ≤ 2^(a+b) := by
    rw [Int.cast_mul,abs_mul,pow_add]
    exact mul_le_mul hu (hv k).2 (abs_nonneg _) (by positivity)
  have hn : (2:ℚ)^(a+b) ≤ 2^(a+(b+Fintype.card I)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  let t := ∑ k, z k * v k
  have et : (t:ℚ) = (∑ k, h k * D.rows k j)*d*s := by
    unfold t
    rw [Int.cast_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul,(hz k).1,(hv k).1]
    ring
  have ht : |(t:ℚ)| ≤ 2^(a+(b+Fintype.card I)) := by
    unfold t
    rw [Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun k _ => hm (hz k).2 k)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,← add_assoc,pow_add 2 (a+b),mul_comm]
    have hcard : (Fintype.card I:ℚ) ≤ 2^Fintype.card I :=
      by exact_mod_cast (Nat.lt_two_pow_self (n:=Fintype.card I)).le
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  refine ⟨d * v i,Function.update (fun k => z k * v i) i (-t),
    by rw [Int.cast_mul];exact mul_ne_zero hd hi,(hm hd' i).trans hn,fun k => ?_⟩
  by_cases ek : k = i
  · subst k
    rw [backQ,Function.update_self,Function.update_self,Int.cast_neg,abs_neg]
    refine ⟨?_,ht⟩
    rw [et,Int.cast_mul,(hv i).1]
    field_simp
    ring
  · rw [backQ,Function.update_of_ne ek,Function.update_of_ne ek]
    refine ⟨?_,(hm (hz k).2 i).trans hn⟩
    rw [Int.cast_mul,Int.cast_mul,(hz k).1,mul_assoc]

omit [Fintype I] [LinearOrder I] in
theorem common_wall {a b : ℕ} {x h : I → ℚ} (hx : Common a x) (hh : Common b h)
    (i : I) (hi : h i ≠ 0) :
    Common (a+b+2) (fun k => x k + wallQ (x i) (h i) * h k) := by
  obtain ⟨d,z,hd,hd',hz⟩ := hx
  obtain ⟨s,v,hs,hs',hv⟩ := hh
  have hp : (v i:ℚ) ≠ 0 := by rw [(hv i).1];exact mul_ne_zero hi hs
  let w := if 0 < h i then d - z i else -z i
  have hw : |(w:ℚ)| ≤ 2^a + 2^a := by
    unfold w
    split
    · rw [Int.cast_sub]
      exact (abs_sub _ _).trans (add_le_add hd' (hz i).2)
    · rw [Int.cast_neg,abs_neg]
      exact (hz i).2.trans (le_add_of_nonneg_right (by positivity))
  have he : (w:ℚ) = wallQ (x i) (h i) * h i * d := by
    unfold w wallQ
    split_ifs
    · rw [Int.cast_sub,(hz i).1,div_mul_cancel₀ _ hi]
      ring
    · rw [Int.cast_neg,(hz i).1,div_neg,neg_mul,div_mul_cancel₀ _ hi]
      ring
  have hm {u : ℤ} (hu : |(u:ℚ)| ≤ 2^a) :
      |((u * v i : ℤ):ℚ)| ≤ 2^(a+b) := by
    rw [Int.cast_mul,abs_mul,pow_add]
    exact mul_le_mul hu (hv i).2 (abs_nonneg _) (by positivity)
  refine ⟨d * v i,fun k => z k * v i + w * v k,
    by rw [Int.cast_mul];exact mul_ne_zero hd hp,
    (hm hd').trans (pow_le_pow_right₀ (by norm_num) (by omega)),fun k => ⟨?_,?_⟩⟩
  · rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,he,(hz k).1,(hv i).1,(hv k).1]
    ring
  · rw [Int.cast_add]
    have hu : |((w*v k:ℤ):ℚ)| ≤ (2^a+2^a)*2^b := by
      rw [Int.cast_mul,abs_mul]
      exact mul_le_mul hw (hv k).2 (abs_nonneg _) (by positivity)
    apply (abs_add_le _ _).trans
    apply (add_le_add (hm (hz k).2) hu).trans
    rw [pow_add 2 (a+b),pow_add 2 a]
    nlinarith [show (0:ℚ) ≤ 2^a * 2^b by positivity]

omit [LinearOrder I] in
theorem common_step {a b : ℕ} {x h : I → ℚ} (hx : Common a x) (hh : Common b h) :
    Common (a+b+2) (fun k => x k + stepQ x h * h k) := by
  unfold stepQ
  split_ifs with hn
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' hn (fun i => wallQ (x i) (h i))
    rw [he]
    exact common_wall hx hh i (mem_filter.mp hi).2
  · simp only [zero_mul,add_zero]
    exact common_mono (by omega) hx

variable [Fintype P] [LinearOrder P]

/-- A family of elimination states closed under every nonzero pivot. -/
structure PivotWidth (B : ℕ) (reach : Data I P → Prop) : Prop where
  step : ∀ D, reach D → ∀ i j, D.rows i j ≠ 0 → reach (eliminateQ D i j)
  size : ∀ D, reach D → encoded B D

variable {B : ℕ} {reach : Data I P → Prop}

theorem common_gauss (h : PivotWidth B reach) (s : List I) (D : Data I P) (hr : reach D) :
    Common (s.length * backBits (Fintype.card I) B) (gaussQ s D) := by
  induction s generalizing D with
  | nil =>
    refine ⟨1,0,by norm_num,?_,fun i => ?_⟩ <;> simp [gaussQ]
  | cons i s ih =>
    rw [gaussQ]
    split_ifs with hp
    · let j := (pivotsQ D i).min' hp
      have hj : D.rows i j ≠ 0 := (mem_filter.mp (min'_mem _ hp)).2
      dsimp only
      rw [table_eq,List.length_cons,Nat.succ_mul]
      exact common_back D i j _ hj (ih _ (h.step _ hr i j hj))
        (common_join (fun k => (h.size _ hr).1 k j))
    · refine common_mono (Nat.zero_le _) ?_
      refine ⟨1, Function.update 0 i 1,by norm_num,by norm_num,fun k => ?_⟩
      by_cases e : k = i
      · subst k; simp
      · simp [e]


def directionBits (n B : ℕ) := n * backBits n B

def wallBits (n B : ℕ) := directionBits n B + 2

def loopBits (n B S fuel : ℕ) := joinBits n S + fuel * wallBits n B

theorem chosen_direction (h : PivotWidth B reach) (D : Data I P) (hr : reach D)
    (x : I → ℚ) (r : ℕ) :
    let indices := ((fractionalQ x).sort (· ≤ ·)).take (r+1)
    Common (directionBits (Fintype.card I) B) (orientQ (gaussQ indices D)) := by
  intro l
  have hl : l.length ≤ Fintype.card I := by
    unfold l
    rw [List.length_take,length_sort]
    exact (min_le_right _ _).trans (card_le_univ _)
  exact common_orient (common_mono (Nat.mul_le_mul_right _ hl) (common_gauss h l D hr))

theorem common_advance (h : PivotWidth B reach) (D : Data I P) (hr : reach D)
    (r : ℕ) {a : ℕ} {x : I → ℚ} (hx : Common a x) :
    Common (a + wallBits (Fintype.card I) B) (advanceQ D r x) := by
  simpa only [advanceQ,table_eq,wallBits,add_assoc] using
    common_step hx (chosen_direction h D hr x r)

theorem common_reduce (h : PivotWidth B reach) (D : Data I P) (hr : reach D)
    (r n : ℕ) {a : ℕ} {x : I → ℚ} (hx : Common a x) :
    Common (a + n * wallBits (Fintype.card I) B) (reduceQ D r n x) := by
  induction n generalizing a x with
  | zero => simpa only [zero_mul,add_zero,reduceQ] using hx
  | succ n ih =>
    rw [reduceQ,Nat.succ_mul]
    split
    · rw [table_eq,add_comm (n*_ : ℕ),← add_assoc]
      exact ih (common_advance h D hr r hx)
    · exact common_mono (by omega) hx

theorem reduce_width (h : PivotWidth B reach) (D : Data I P) (hr : reach D)
    (r n : ℕ) {S : ℕ} {x : I → ℚ} (hx : ∀ i, sized S (x i)) :
    ∀ i, sized (loopBits (Fintype.card I) B S n) (reduceQ D r n x i) :=
  common_size (common_reduce h D hr r n (common_join hx))

theorem back_partial (h : PivotWidth B reach) (D : Data I P) (hr : reach D)
    (j : P) (s : Finset I) (a : ℕ) (x : I → ℚ) (hx : Common a x) :
    sized (s.card * (a+B+1)) (∑ k ∈ s, x k * D.rows k j) :=
  size_sum _ _ (fun k => size_mul (common_size hx k) ((h.size _ hr).1 k j))

omit [LinearOrder I] in
theorem step_width {a b : ℕ} {x h : I → ℚ} (hx : Common a x) (hh : Common b h) :
    sized (a+1+b) (stepQ x h) := by
  unfold stepQ
  split_ifs with hn
  · obtain ⟨i,_,he⟩ := exists_mem_eq_inf' hn (fun i => wallQ (x i) (h i))
    rw [he,wallQ]
    split
    · simpa only [zero_add] using
        size_div (size_sub size_one (common_size hx i)) (common_size hh i)
    · exact sized_mono (by omega) (size_div (common_size hx i) (size_neg (common_size hh i)))
  · exact zero_size _

/-- The minor bound supplies the required invariant for every reachable state. -/
theorem legal_pivot_width (D : Data I P) (hD : encoded B D) :
    PivotWidth (pivotBits (Fintype.card I) (Fintype.card P) B) (PivotReach D) :=
  ⟨fun _ h i j hp => h.step i j hp, fun _ h => pivot_size hD h⟩

def eliminationBits (n p B : ℕ) := directionBits n (pivotBits n p B)

def reductionBits (n p B S : ℕ) := loopBits n (pivotBits n p B) S n

/-- Each recursive back-substitution call has a suffix of length at most n
and a pivot-reachable matrix. -/
theorem gauss_width {D E : Data I P} (hD : encoded B D) (hr : PivotReach D E)
    (s : List I) (hs : s.length ≤ Fintype.card I) (i : I) :
    sized (eliminationBits (Fintype.card I) (Fintype.card P) B) (gaussQ s E i) :=
  common_size (common_mono (Nat.mul_le_mul_right _ hs)
    (common_gauss (legal_pivot_width _ hD) s E hr)) i

/-- Every partial dot product and its subsequent division are bounded, even
for permutations of the summands. -/
theorem back_arithmetic {D E : Data I P} (hD : encoded B D) (hr : PivotReach D E)
    (s : List I) (hs : s.length ≤ Fintype.card I) (i : I) (j : P)
    (S : Finset I) (F : Data I P) (hf : PivotReach D F) :
    let n := Fintype.card I
    let p := Fintype.card P
    let M := n * (eliminationBits n p B + pivotBits n p B + 1)
    let z := ∑ k ∈ S, gaussQ s F k * E.rows k j
    sized M z ∧ sized (M + pivotBits n p B) (-(z / E.rows i j)) := by
  intro n p M z
  have hE := pivot_size hD hr
  have h : sized M z := sized_mono (Nat.mul_le_mul_right _ (card_le_univ S))
    (size_sum S _ fun k => size_mul (gauss_width hD hf s hs k) (hE.1 k j))
  exact ⟨h,size_neg (size_div h (hE.1 i j))⟩

/-- Any prefix of the null-space loop has a single common denominator.
The bound does not use any assumption on the supplied rank. -/
theorem reduction_common {S : ℕ} {D : Data I P} (hD : encoded B D) {x : I → ℚ}
    (hx : ∀ i, sized S (x i)) (r t : ℕ) (ht : t ≤ Fintype.card I) :
    Common (reductionBits (Fintype.card I) (Fintype.card P) B S) (reduceQ D r t x) := by
  apply common_mono _ (common_reduce (legal_pivot_width D hD) D .start r t (common_join hx))
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _

theorem reduction_width {S : ℕ} {D : Data I P} (hD : encoded B D) {x : I → ℚ}
    (hx : ∀ i, sized S (x i)) (r t : ℕ) (ht : t ≤ Fintype.card I) (i : I) :
    sized (reductionBits (Fintype.card I) (Fintype.card P) B S) (reduceQ D r t x i) :=
  common_size (reduction_common hD hx r t ht) i

/-- Width of all wall candidates, the selected step, and the products and
sums in the move, at any prefix of the actual reduction. -/
theorem wall_arithmetic {S : ℕ} {D : Data I P} (hD : encoded B D) {x : I → ℚ}
    (hx : ∀ i, sized S (x i)) (r t : ℕ) (ht : t ≤ Fintype.card I) :
    let n := Fintype.card I
    let p := Fintype.card P
    let a := reductionBits n p B S
    let b := eliminationBits n p B
    let y := reduceQ D r t x
    let l := ((fractionalQ y).sort (· ≤ ·)).take (r+1)
    let h := orientQ (gaussQ l D)
    let w := stepQ y h
    (∀ k, sized b (h k)) ∧ (∀ k, sized (a+1+b) (wallQ (y k) (h k))) ∧
    sized (a+1+b) w ∧ (∀ k, sized (a+1+b+b) (w*h k)) ∧
    ∀ k, sized (a+(a+1+b+b)+1) (advanceQ D r y k) := by
  intro n p a b y l h w
  have hy : Common a y := reduction_common hD hx r t ht
  have hh : Common b h := chosen_direction (legal_pivot_width D hD) _ .start y r
  have hw : sized (a+1+b) w := step_width hy hh
  have hm (k : I) := size_mul hw (common_size hh k)
  refine ⟨common_size hh,?_,hw,hm,?_⟩
  · intro k
    unfold wallQ
    split
    · simpa only [zero_add] using size_div
        (size_sub size_one (common_size hy k)) (common_size hh k)
    · exact sized_mono (by omega) (size_div (common_size hy k) (size_neg (common_size hh k)))
  · intro k
    simp only [advanceQ,table_eq]
    exact size_add (common_size hy k) (hm k)

omit [Fintype I] in
theorem scan_result_width (D : Data I P) (S G : ℕ) (l : List I)
    (x : I → ℚ) (g : P → ℚ) (hx : safeScan D S G l x g) :
    ∀ i, sized S (scanQ D l x g i) := by
  induction l generalizing x g with
  | nil => exact hx.1
  | cons i l ih =>
    rw [scanQ]
    simp only [table_eq]
    split
    · exact ih _ _ (hx.2.2 0 (Or.inl rfl)).2
    · exact ih _ _ (hx.2.2 1 (Or.inr rfl)).2

/-- Up to n null-space moves, then the cached two-endpoint completion.
The scan invariant controls both alternatives of every comparison. -/
def roundWidths (D : Data I P) (B S : ℕ) (x : I → ℚ) : Prop :=
  let n := Fintype.card I
  let p := Fintype.card P
  let R := reductionBits n p B S
  let y := reduceQ D (rankQ D) n x
  (∀ t ≤ n, Common R (reduceQ D (rankQ D) t x)) ∧
  safeScan D R (scanBits n B R) ((fractionalQ y).sort (· ≤ ·)) y (residualQ D y) ∧
  (∀ i, sized R (roundQ D x i)) ∧ sized (costBits n p B R) (costQ D (roundQ D x))

theorem round_widths {S : ℕ} {D : Data I P} (hD : encoded B D) {x : I → ℚ}
    (hx : ∀ i, sized S (x i)) : roundWidths D B S x := by
  let n := Fintype.card I
  let y := reduceQ D (rankQ D) n x
  have h := completion_width D _ B hD y (reduction_width hD hx _ _ le_rfl)
  have hz : ∀ i, sized (reductionBits n (Fintype.card P) B S) (roundQ D x i) := by
    simp only [roundQ,table_eq]
    exact scan_result_width _ _ _ _ _ _ h
  exact ⟨fun t ht => reduction_common hD hx _ t ht,h,hz,size_loss D _ _ _ hD hz⟩

def startBits (n p B E : ℕ) :=
  stateBits n (iterationBudget n (precisionLimit n p B E))

theorem three_widths (D : Data I P) (η : ℚ) (B E : ℕ) (hD : encoded B D)
    (he : 0 < η) (he' : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    let S := startBits n p B E
    roundWidths D B S (boxSolve D η) ∧
    ∀ i, sized (reductionBits n p B S) (algorithmThree D η i) := by
  have h := round_widths hD (boxSolve_size D η he _ (iteration_polynomial D η B E hD he he'))
  refine ⟨h,?_⟩
  rw [algorithmThree,table_eq]
  exact h.2.2.1

theorem face_round_widths (D : Data I P) (H : Finset I) (b : I → Bool)
    (η : ℚ) (B E : ℕ) (hD : encoded B D) (he : 0 < η) (he' : 1/η ≤ 2^E) :
    roundWidths D B (startBits (Fintype.card I) (Fintype.card P) B E)
      (faceSolve D η H b) :=
  round_widths hD (faceSolve_size D H b η B E hD he he')

omit [LinearOrder P] in
theorem branch_result_width {S : ℕ} (D : Data I P) (f : (I → Bool) → I → ℚ)
    (hf : ∀ b i, sized S (f b i)) (l : List I) (b : I → Bool) :
    ∀ i, sized S ((branchLoop D f l b).1 i) := by
  induction l generalizing b with
  | nil => simpa only [branchLoop,table_eq] using hf b
  | cons i l ih =>
    rw [branchLoop]
    simp only [table_eq,chooseQ]
    split <;> exact ih _

/-- Every subtree, even if exponentially many are visited, returns a vector
of the same bounded width. The cost used to compare siblings is bounded too. -/
theorem subtree_widths (D : Data I P) (H : Finset I) (η : ℚ) (B E : ℕ)
    (hD : encoded B D) (he : 0 < η) (he' : 1/η ≤ 2^E)
    (l : List I) (b : I → Bool) :
    let n := Fintype.card I
    let p := Fintype.card P
    let R := reductionBits n p B (startBits n p B E)
    let y := (branchLoop D (fun t => roundQ D (table (faceSolve D η H t))) l b).1
    (∀ i, sized R (y i)) ∧ sized (costBits n p B R) (costQ D y) := by
  intro n p R y
  have hz : ∀ i, sized R (y i) := by
    apply branch_result_width
    intro t
    rw [table_eq]
    exact (face_round_widths D H t η B E hD he he').2.2.1
  exact ⟨hz,size_loss _ _ _ _ hD hz⟩

theorem threshold_widths (D : Data I P) (ε : ℚ) (B A : ℕ)
    (hD : encoded B D) (hε : sized A ε) :
    let n := Fintype.card I
    let p := Fintype.card P
    let row := p*(B+B+1)
    (∀ i, sized row (∑ j, (D.rows i j)^2)) ∧
    sized (A+n*(row+1)+(2+n)) (thresholdQ D ε) := by
  intro n p row
  have hs (i : I) : sized row (∑ j, (D.rows i j)^2) :=
    size_sum_all _ fun j => size_sq (hD.1 i j)
  have hr : rankQ D ≤ 2^n := by
    rw [rankQ_spec]
    exact (Matrix.rank_le_card_height _).trans (Nat.lt_two_pow_self (n:=n)).le
  have h3 : sized 2 3 := by unfold sized;decide
  exact ⟨hs,size_div (size_mul hε (size_sum_all _ hs)) (size_mul h3 (size_nat hr))⟩

theorem heavy_result_widths (D : Data I P) (ε η : ℚ) (B E : ℕ)
    (hD : encoded B D) (he : 0 < η) (he' : 1/η ≤ 2^E) :
    let n := Fintype.card I
    let p := Fintype.card P
    let R := reductionBits n p B (startBits n p B E)
    let y := (heavySolve D ε η).1
    (∀ i, sized R (y i)) ∧ sized (costBits n p B R) (costQ D y) :=
  subtree_widths D (heavyQ D ε) η B E hD he he' _ _

end Atlas.Discrepancy.Ellipsoid
