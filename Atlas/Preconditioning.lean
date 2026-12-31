import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Product-preserving preconditioning
Results are indexed by PDF label in the guide. The random model is in Moments.
-/
noncomputable section
namespace Atlas.Preconditioning
open Finset Real
variable {I J K : Type*} [Fintype K]

/-- Equation (1) requires only a right inverse. -/
theorem gauge [DecidableEq K] (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (T S : Matrix K K ℝ) (h : T * S = 1) : A * T * (S * B) = A * B := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc A T S, h, Matrix.mul_one]

/-- Sections 3 and 9.4. Use A, B before clipping and C, D for clipping changes. -/
theorem error_expansion (A C : Matrix I K ℝ) (B D : Matrix K J ℝ) :
    (A + C) * (B + D) - A * B = C * B + A * D + C * D := by
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

theorem monotone_variances (a b v w v' w' : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : v ≤ v') (hb : w ≤ w') :
    v * b^2 + w * a^2 + v*w ≤ v' * b^2 + w' * a^2 + v'*w' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))) (mul_le_mul ha hb hw (hv.trans ha))

/-- Theorem 4.1. A sum of monomials after taking logs of the variables.
The exponents are linear functions and each coefficient can absorb a fixed offset. -/
theorem log_gp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : K → ℝ) (hc : ∀ k, 0 ≤ c k) (p : K → V →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x => ∑ k, c k * exp (p k x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [map_add, map_smul, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have h : exp (a * p k x + b * p k y) ≤ a * exp (p k x) + b * exp (p k y) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  exact (mul_le_mul_of_nonneg_left h (hc k)).trans_eq (by ring)

/-- Scalar summand of (6), with sign of x reversed for the other factor. -/
theorem fold_monomial (u x b : ℝ) :
    (exp u)^2 * b * (exp x)⁻¹^2 = b * exp (2*u - 2*x) := by
  rw [exp_sub, two_mul, two_mul, exp_add, exp_add]
  ring

theorem range_constraint (a x u : ℝ) (ha : 0 < a) :
    a * exp x ≤ exp u ↔ log a + x ≤ u := by
  conv_rhs => rw [← exp_le_exp, exp_add, exp_log ha]

theorem compact_minimum {V : Type*} [TopologicalSpace V] {D : Set V}
    (hd : IsCompact D) (hn : D.Nonempty) (f : V → ℝ) (h : ContinuousOn f D) :
    ∃ x ∈ D, ∀ y ∈ D, f x ≤ f y := hd.exists_isMinOn hn h

/-- Proposition 4.2. For a convex restriction to every segment, the one-sided
slope at zero is the infimum of secants with positive parameters up to one.
This test uses that characterization. The active-set calculation is separate. -/
theorem direction_test {V : Type*} (f d : V → ℝ) (z : V) (D : Set V)
    (path : V → ℝ → V) (last : ∀ x ∈ D, path x 1 = x)
    (inside : ∀ x ∈ D, ∀ t : ℝ, 0 < t → t ≤ 1 → path x t ∈ D)
    (slopes : ∀ x ∈ D, IsGLB {s : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      s = (f (path x t) - f z)/t} (d x)) :
    (∀ x ∈ D, f z ≤ f x) ↔ ∀ x ∈ D, 0 ≤ d x := by
  constructor
  · intro h x hx
    apply (slopes x hx).2
    rintro _ ⟨t, ht, h1, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (h _ (inside x hx t ht h1))) ht.le
  · intro h x hx
    have hsec : d x ≤ f x - f z :=
      (slopes x hx).1 ⟨1, zero_lt_one, le_rfl, by rw [last x hx, div_one]⟩
    exact sub_nonneg.mp ((h x hx).trans hsec)

/-- Row-local problem (10) in squared inverse scales. Here a and b already
denote squared magnitudes and squared row norms. The maximum R is attained. -/
def foldValues (a b : K → ℝ) : Set ℝ :=
  {z | ∃ (w : K → ℝ) (R : ℝ), (∀ k, 0 < w k) ∧ (∀ k, a k ≤ R * w k) ∧
    (∃ k, a k = R * w k) ∧ z = ∑ k, (R * w k) * b k}

theorem fold_lower (a b : K → ℝ) (hb : ∀ k, 0 ≤ b k) :
    (∑ k, a k * b k) ∈ lowerBounds (foldValues a b) := by
  rintro _ ⟨w,R,_,hw,_,rfl⟩
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hw k) (hb k)

/-- Theorem 4.3. The value is the infimum, including coordinates with a = 0. -/
theorem fold_infimum [Nonempty K] (a b : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) : IsGLB (foldValues a b) (∑ k, a k * b k) := by
  classical
  refine ⟨fold_lower a b hb, ?_⟩
  intro z hz
  by_cases h : ∃ k, 0 < a k
  · obtain ⟨k₀, hk⟩ := h
    by_contra! hlt
    have hB : 0 ≤ ∑ i, b i := sum_nonneg fun i _ => hb i
    let e := (z - ∑ k, a k * b k) / ((∑ k, b k) + 1)
    have he : 0 < e := div_pos (sub_pos.mpr hlt) (by linarith)
    let w (k : K) := if a k = 0 then e else a k
    have lower : z ≤ ∑ k, 1 * w k * b k := by
      apply hz
      refine ⟨w, 1, ?_, ?_, ⟨k₀, by simp [w, hk.ne']⟩, rfl⟩
      · intro k
        dsimp [w]
        split
        · exact he
        · exact lt_of_le_of_ne (ha k) (Ne.symm ‹_›)
      · intro k
        dsimp [w]
        split <;> simp
        linarith
    have upper : (∑ k, 1 * w k * b k) ≤ ∑ k, (a k + e) * b k := by
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hb k)
      dsimp [w]
      split <;> linarith [ha k]
    simp_rw [add_mul, sum_add_distrib, ← mul_sum] at upper
    have heq : e * ((∑ k, b k) + 1) = z - ∑ k, a k * b k :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  · push_neg at h
    have az : ∀ k, a k = 0 := fun k => le_antisymm (h k) (ha k)
    apply hz
    exact ⟨fun _ => 1, 0, fun _ => by norm_num, fun k => by simp [az],
      ⟨Classical.arbitrary K, by simp [az]⟩, by simp [az]⟩

/-- Theorem 4.3. Characterization of finite attainment for a nonzero row. -/
theorem fold_attained (a b : K → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (k₀ : K) (hk : 0 < a k₀) :
    (∑ k, a k * b k) ∈ foldValues a b ↔ ∀ k, a k = 0 → b k = 0 := by
  classical
  constructor
  · rintro ⟨w,R,hw,hl,_,eq⟩ k hak
    by_contra hn
    have hr : 0 < R := pos_of_mul_pos_left (hk.trans_le (hl k₀)) (hw k₀).le
    have hlt : (∑ i, a i * b i) < ∑ i, R * w i * b i := by
      apply sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hl i) (hb i))
      exact ⟨k, mem_univ _, mul_lt_mul_of_pos_right (hak ▸ mul_pos hr (hw k) : a k < R * w k)
        (lt_of_le_of_ne (hb k) (Ne.symm hn))⟩
    exact hlt.ne eq
  · intro h
    refine ⟨fun k => if a k = 0 then 1 else a k, 1, ?_, ?_, ⟨k₀, by simp [hk.ne']⟩, ?_⟩
    · intro k
      dsimp only
      split
      · norm_num
      · exact lt_of_le_of_ne (ha k) (Ne.symm ‹_›)
    · intro k
      dsimp only
      split <;> simp_all
    · refine sum_congr rfl fun k _ => ?_
      by_cases hx : a k = 0
      · simp [hx, h k hx]
      · simp [hx]

/-- Theorem 5.2. Work with one coordinate of the regularized profile. -/
theorem log_ratio (x y r : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : |log x - log y| ≤ r) : x / y ≤ exp r := by
  rw [← log_le_iff_le_exp (div_pos hx hy), log_div hx.ne' hy.ne']
  exact (le_abs_self _).trans h

theorem spread [Nonempty K] (x : K → ℝ) (hx : ∀ k, 0 < x k)
    (i : K) (r : ℝ) (h : ∀ k, |log (x i) - log (x k)| ≤ r) :
    (Fintype.card K : ℝ) * x i ^ 2 / (∑ k, x k ^ 2) ≤ exp (2*r) := by
  have hp : 0 < ∑ k, x k ^ 2 :=
    sum_pos (fun k _ => pow_pos (hx k) 2) univ_nonempty
  rw [div_le_iff₀ hp, two_mul, exp_add, mul_sum]
  have he (k : K) : x i ^ 2 ≤ exp r * exp r * x k ^ 2 := by
    have hm := (div_le_iff₀ (hx k)).mp (log_ratio _ _ _ (hx i) (hx k) (h k))
    calc
      _ ≤ (exp r * x k)^2 := pow_le_pow_left₀ (hx i).le hm _
      _ = _ := by ring
  simpa using (sum_le_sum (s := univ) (fun k _ => he k))

theorem raw_transfer (a : K → ℝ) (t e : ℝ) (ht : 0 ≤ t) (ha : ∀ k, 0 < a k)
    (h : ∀ k, t ≤ e * a k) (i : K) :
    (Fintype.card K : ℝ) * a i ^ 2 / (∑ k, a k ^ 2) ≤
      (1+e)^2 * ((Fintype.card K : ℝ) * (a i+t)^2 / ∑ k, (a k+t)^2) := by
  have hp : 0 < ∑ k, a k ^ 2 :=
    sum_pos (fun k _ => pow_pos (ha k) 2) ⟨i, mem_univ _⟩
  have hq : 0 < ∑ k, (a k+t) ^ 2 :=
    sum_pos (fun k _ => pow_pos (add_pos_of_pos_of_nonneg (ha k) ht) 2) ⟨i, mem_univ _⟩
  have hs : (∑ k, (a k+t)^2) ≤ (1+e)^2 * ∑ k, a k ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [ha k]) (by linarith [h k]) _
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  calc
    _ ≤ ((Fintype.card K : ℝ) * (a i + t)^2) * ((1+e)^2 * ∑ k, a k ^ 2) := by
      have hi := ha i
      gcongr
      linarith
    _ = _ := by ring

/-- Proposition D.2, in each coordinate. -/
theorem latent_diameter (x y u v e L r : ℝ) (hx : |x-u| ≤ e)
    (hy : |y-v| ≤ e) (hl : |u-v| ≤ L*r) : |x-y| ≤ L*r + 2*e := by
  rw [abs_le] at *
  constructor <;> linarith

/-- Theorem 6.1, deterministic part for a single vector, in squared units. -/
theorem coherence (x : K → ℝ) (i : K) (h : ∀ k, x k ^ 2 ≤ x i ^ 2)
    (hp : 0 < ∑ k, x k ^ 2) :
    1 ≤ (Fintype.card K : ℝ) * x i ^ 2 / (∑ k, x k ^ 2) ∧
    (Fintype.card K : ℝ) * x i ^ 2 / (∑ k, x k ^ 2) ≤ Fintype.card K := by
  rw [le_div_iff₀ hp, div_le_iff₀ hp, one_mul]
  constructor
  · simpa using (sum_le_sum (s := univ) fun k _ => h k)
  · exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (mem_univ i))
      (by positivity)

/-- Combine the head and tail estimates of Section 7 at the maximizing coordinate
of each vector, with weights absorbed into the coordinates. -/
theorem head_tail (u v H T : K → ℝ) (c : ℝ)
    (hu : ∀ k, u k ^ 2 ≤ c * H k) (hv : ∀ k, v k ^ 2 ≤ T k) :
    (∑ k, (u k + v k)^2) ≤ 2 * c * (∑ k, H k) + 2 * (∑ k, T k) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun k _ => by nlinarith [hu k, hv k, sq_nonneg (u k - v k)]

/-- Equation (30), with K = g*s. -/
theorem overlap (a b : K → ℝ) (A B c s g : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) (_hg : g ≠ 0) :
    (c / s * (∑ k, a k * b k)) / (c / (g*s) * A * B) =
      g * ∑ k, (a k / A) * (b k / B) := by
  simp_rw [div_mul_div_comm, div_eq_mul_inv, ← sum_mul]
  field_simp
  ring

/-- Equation (31) and the exact sign test. -/
theorem centered_overlap [Nonempty K] (p q : K → ℝ) (hp : ∑ k, p k = 1)
    (hq : ∑ k, q k = 1) :
    (∑ k, (p k - 1/(Fintype.card K : ℝ)) * (q k - 1/(Fintype.card K : ℝ))) < 0 ↔
       (Fintype.card K : ℝ) * ∑ k, p k * q k < 1 := by
  have hg : (0 : ℝ) < Fintype.card K := by positivity
  have hid : ∀ k, (p k - 1/(Fintype.card K : ℝ)) * (q k - 1/(Fintype.card K : ℝ)) =
      p k * q k - p k * (1/(Fintype.card K : ℝ)) -
      q k * (1/(Fintype.card K : ℝ)) + (1/(Fintype.card K : ℝ))^2 := fun k => by ring
  simp_rw [hid, sum_add_distrib, sum_sub_distrib, ← sum_mul, hp, hq, sum_const, card_univ, nsmul_eq_mul]
  have cancel : (Fintype.card K : ℝ) * (1/(Fintype.card K : ℝ))^2 =
      1/(Fintype.card K : ℝ) := by field_simp; ring
  rw [cancel, one_mul]
  have eqn (z t : ℝ) : z - t - t + t = z - t := by ring
  rw [eqn, sub_lt_zero, lt_div_iff₀ hg, mul_comm]

/-- Arbitrary finite branching represented by a tree and a sibling forest.
The aggregate at a branch is supplied separately, so increments also work with
zero energy or nonuniform arities. -/
inductive Hierarchy where
  | leaf (v : ℝ)
  | branch (v : ℝ) (l r : Hierarchy)
  | siblings (l r : Hierarchy)

namespace Hierarchy
def root : Hierarchy → ℝ
  | leaf v => v
  | branch v _ _ => v
  | siblings l r => l.root + r.root

def leaves : Hierarchy → ℝ
  | leaf v => v
  | branch _ l r | siblings l r => l.leaves + r.leaves

def changes : Hierarchy → ℝ
  | leaf _ => 0
  | branch v l r => (l.root + r.root - v) + l.changes + r.changes
  | siblings l r => l.changes + r.changes

theorem telescope (t : Hierarchy) : t.leaves = t.root + t.changes := by
  induction t <;> simp_all [leaves, root, changes] <;> ring

def optimum : Hierarchy → ℝ
  | leaf v => v
  | branch v l r => min v (l.optimum + r.optimum)
  | siblings l r => l.optimum + r.optimum

inductive Cut : Hierarchy → ℝ → Prop where
  | leaf (v : ℝ) : Cut (.leaf v) v
  | stop (v : ℝ) (l r : Hierarchy) : Cut (.branch v l r) v
  | fork {l r : Hierarchy} {x y : ℝ} (v : ℝ) :
      Cut l x → Cut r y → Cut (.branch v l r) (x+y)
  | join {l r : Hierarchy} {x y : ℝ} :
      Cut l x → Cut r y → Cut (.siblings l r) (x+y)

theorem optimal_cut (t : Hierarchy) : IsLeast {v | Cut t v} t.optimum := by
  constructor
  · change Cut t t.optimum
    induction t with
    | leaf v => exact .leaf v
    | siblings l r hl hr => exact .join hl hr
    | branch v l r hl hr =>
      rw [optimum]
      rcases le_total v (l.optimum + r.optimum) with h|h
      · rw [min_eq_left h]; exact .stop v l r
      · rw [min_eq_right h]; exact .fork v hl hr
  · intro y h
    change Cut t y at h
    induction h with
    | leaf _ => exact le_rfl
    | stop _ _ _ => exact min_le_left _ _
    | fork _ _ _ hl hr => exact (min_le_right _ _).trans (add_le_add hl hr)
    | join _ _ hl hr => exact add_le_add hl hr

end Hierarchy

theorem haar (p q : ℝ) :
    2 * (p*q + (1-p)*(1-q)) - 1 = (2*p-1)*(2*q-1) := by ring

/-- The algebraic decision test in Proposition D.1. -/
theorem equal_partition (y W : ℝ) :
    y^2 + (W-y)^2 ≤ W^2/2 ↔ 2*y = W := by
  constructor
  · intro h
    have : (2*y-W)^2 = 0 := by nlinarith [sq_nonneg (2*y-W)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  · intro h; rw [← h]; nlinarith

theorem sorting_example : (1000+1000:ℕ)*(100+100)+(1+1)*(1+1) = 400004 ∧
    2*(1000+1)*(100+1) = (202202 : ℕ) := by decide

/-- Remark A.2. Rounding to endpoints 0 and Δ, with target pΔ. -/
theorem stochastic_rounding (p Δ : ℝ) :
    (1-p)*(0-p*Δ) + p*(Δ-p*Δ) = 0 ∧
    (1-p)*(0-p*Δ)^2 + p*(Δ-p*Δ)^2 = p*(1-p)*Δ^2 := by
  constructor <;> ring

theorem ranking (c : ℝ) (hc : 0 < c) :
    12*c + 9*c^2 < 16*c + 16*c^2 := by nlinarith [sq_nonneg c]

/-- Theorem 9.1. exp(-2 log(2) x) is the high-rate law 2^(-2x). -/
def rate (x : ℝ) := exp (-2 * log 2 * x)
def bitCost (A B C S x : ℝ) := A*rate x + B*rate (S-x) + C*rate S
def splitA (A B S : ℝ) := S/2 + log (A/B) / (4 * log 2)

theorem balance (A B S : ℝ) (ha : 0 < A) (hb : 0 < B) :
    A * rate (splitA A B S) = B * rate (S - splitA A B S) := by
  have h2 : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have he : -2*log 2*(S - splitA A B S) =
      log (A/B) + -2*log 2*splitA A B S := by
    unfold splitA
    field_simp
    ring
  unfold rate
  rw [he, exp_add, exp_log (div_pos ha hb)]
  field_simp

theorem best_split (A B C S : ℝ) (ha : 0 < A) (hb : 0 < B) (x : ℝ)
    (hx : x ≠ splitA A B S) :
    bitCost A B C S (splitA A B S) < bitCost A B C S x := by
  let z := splitA A B S
  let d := -2 * log 2 * (x-z)
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (log_pos (by norm_num : (1:ℝ) < 2)).ne') (sub_ne_zero.mpr hx)
  have h : 2 < exp d + exp (-d) := by
    linarith [add_one_lt_exp hd, add_one_le_exp (-d)]
  have hl : rate x = rate z * exp d := by
    unfold rate
    rw [← exp_add]; congr 1; dsimp [d]; ring
  have hr : rate (S-x) = rate (S-z) * exp (-d) := by
    unfold rate
    rw [← exp_add]; congr 1; dsimp [d]; ring
  have hc : A * rate z = B * rate (S-z) := balance A B S ha hb
  have hp := mul_lt_mul_of_pos_left h (mul_pos hb (show 0 < rate (S-z) from exp_pos _))
  change bitCost A B C S z < _
  unfold bitCost
  rw [hl, hr, ← mul_assoc A, ← mul_assoc B, hc]
  linarith

/-- Split increment in (32), including the zero-energy case. -/
theorem split_increment (a b : K → ℝ) (A B s g : ℝ) (hs : s ≠ 0) (hg : g ≠ 0) :
    (∑ k, (A*a k)*(B*b k)/s) - A*B/(g*s) =
      (A*B/(g*s)) * (g*(∑ k, a k*b k) - 1) := by
  simp_rw [mul_mul_mul_comm A (a _) B (b _), div_eq_mul_inv, ← sum_mul, ← mul_sum]
  field_simp
  ring

section Program
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A product of two sums of positive monomials is again convex in log
coordinates. The exponents in the expanded sum are indexed by pairs. -/
theorem gp_product [Fintype I] [Fintype J] (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (p : I → V →ₗ[ℝ] ℝ) (q : J → V →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun z =>
      (∑ i, a i * exp (p i z)) * (∑ j, b j * exp (q j z))) := by
  have h := log_gp (fun t : I × J => a t.1 * b t.2)
    (fun t => mul_nonneg (ha t.1) (hb t.2)) (fun t => p t.1 + q t.2)
  have e : (fun z => (∑ i, a i * exp (p i z)) * (∑ j, b j * exp (q j z))) =
      (fun z => ∑ t : I × J, a t.1 * b t.2 * exp ((p t.1 + q t.2) z)) := by
    funext z
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [LinearMap.add_apply, exp_add]
    ring
  rw [e]
  exact h

/-- Equations (6)–(7). u, v and x are the logarithms of the squared
epigraph ranges and squared fold scales. For the full objective take
d = K c². Setting d to zero gives the leading objective. -/
theorem fold_convex [Fintype I] [Fintype J] (a b : K → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (u : I → V →ₗ[ℝ] ℝ) (v : J → V →ₗ[ℝ] ℝ) (x : K → V →ₗ[ℝ] ℝ)
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ConvexOn ℝ Set.univ (fun z =>
      c * ((∑ i, exp (u i z)) * (∑ k, b k * exp (-x k z)) +
           (∑ j, exp (v j z)) * (∑ k, a k * exp (x k z))) +
      d * ((∑ i, exp (u i z)) * (∑ j, exp (v j z)))) := by
  have l := gp_product (fun _ : I => 1) b (fun _ => zero_le_one) hb u (fun k => -x k)
  have r := gp_product (fun _ : J => 1) a (fun _ => zero_le_one) ha v x
  have cross := gp_product (fun _ : I => 1) (fun _ : J => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) u v
  simpa only [Pi.add_apply, LinearMap.neg_apply, one_mul, smul_eq_mul] using
    ((l.add r).smul hc).add (cross.smul hd)

/-- All range and box inequalities in log coordinates are affine halfspaces.
An equality such as zero log-sum is expressed by opposite inequalities. -/
theorem log_feasible (p : I → V →ₗ[ℝ] ℝ) (bound : I → ℝ) :
    Convex ℝ {x | ∀ i, p i x ≤ bound i} := by
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq
      (by rw [← add_mul, hab, one_mul])

end Program
end Atlas.Preconditioning
