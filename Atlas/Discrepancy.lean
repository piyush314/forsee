import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Product-Aware Deterministic Rounding for Quantized Matrix Multiplication

Active coordinates have index type I. The output has index type P. Rows of V
include the grid gaps. We use finite sums of squares on real coordinate tuples,
so no conversion between Pi norms and Euclidean norms is needed. In the
dynamic lemmas the intercept is g_fix - Vᵀθ. Independence of a row family is
expressed by uniqueness of a supported null relation. This avoids a choice of
matrix representation. The complexity of Gaussian elimination, the convex QP
solver and the complexity classes in §5 are outside this development.
-/

noncomputable section
open Finset
namespace Atlas.Discrepancy

variable {I P Ω J : Type*} [Fintype I] [Fintype P] [Fintype Ω] [Fintype J]

/-- Equation (1), with b = 0 or 1 for an endpoint. -/
theorem grid_error (l d θ b : ℝ) : (l + d*b) - (l + d*θ) = d*(b-θ) := by ring

def energy (u : P → ℝ) : ℝ := ∑ j, u j ^ 2

theorem energy_nonneg (u : P → ℝ) : 0 ≤ energy u :=
  Finset.sum_nonneg fun j _ => sq_nonneg (u j)

def imageVec (V : I → P → ℝ) (x : I → ℝ) : P → ℝ :=
  fun j => ∑ i, x i * V i j

def loss (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) : ℝ :=
  energy (fun j => a j + imageVec V x j)

def intercept (V : I → P → ℝ) (g : P → ℝ) (θ : I → ℝ) : P → ℝ :=
  fun j => g j - imageVec V θ j

/-- Equation (5) in coordinates. -/
theorem affine_loss (V : I → P → ℝ) (g : P → ℝ) (θ x : I → ℝ) :
    loss V (intercept V g θ) x =
      energy (fun j => g j + ∑ i, (x i - θ i) * V i j) := by
  unfold loss intercept imageVec
  apply congrArg (energy (P := P))
  funext j
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem target_loss (V : I → P → ℝ) (g : P → ℝ) (θ : I → ℝ) :
    loss V (intercept V g θ) θ = energy g := by
  simp [affine_loss]

def Box (x : I → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def Binary (x : I → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

omit [Fintype I] in
theorem binary_box {x : I → ℝ} (h : Binary x) : Box x := by
  intro i
  rcases h i with hi | hi <;> rw [hi] <;> norm_num

def fractional (x : I → ℝ) : Finset I :=
  univ.filter fun i => 0 < x i ∧ x i < 1

theorem mem_fractional (x : I → ℝ) (i : I) :
    i ∈ fractional x ↔ 0 < x i ∧ x i < 1 := by
  simp [fractional]

theorem outside_binary {x : I → ℝ} (hx : Box x) {i : I} (hi : i ∉ fractional x) :
    x i = 0 ∨ x i = 1 := by
  rw [mem_fractional] at hi
  rcases hx i with ⟨h₀,h₁⟩
  by_cases he : x i = 0
  · exact Or.inl he
  · right
    by_contra hn
    exact hi ⟨lt_of_le_of_ne h₀ (Ne.symm he), lt_of_le_of_ne h₁ hn⟩

/-- A rank bound in terms of independent row subsets. A subset of size
greater than r has a nonzero supported linear dependence. -/
def RankAtMost (V : I → P → ℝ) (r : ℕ) : Prop :=
  ∀ s : Finset I, r < s.card →
    ∃ h : I → ℝ, (∃ i, h i ≠ 0) ∧ (∀ i, i ∉ s → h i = 0) ∧
      imageVec V h = 0

/-- The first positive wall encountered in a nonzero coordinate. -/
def wall (x h : ℝ) : ℝ := if 0 < h then (1-x)/h else x/(-h)

theorem wall_pos {x h : ℝ} (hx : 0 < x ∧ x < 1) (hh : h ≠ 0) :
    0 < wall x h := by
  unfold wall
  split_ifs with hp
  · exact div_pos (sub_pos.mpr hx.2) hp
  · exact div_pos hx.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hh))

theorem wall_hit {x h : ℝ} (hh : h ≠ 0) :
    x + wall x h * h = 0 ∨ x + wall x h * h = 1 := by
  unfold wall
  split_ifs
  · right
    rw [div_mul_cancel₀ _ hh]
    ring
  · left
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hh]
    ring

theorem wall_feasible {x h t : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t)
    (hh : h ≠ 0) (hle : t ≤ wall x h) : 0 ≤ x + t*h ∧ x + t*h ≤ 1 := by
  unfold wall at hle
  split_ifs at hle with hp
  · have hupper := (le_div_iff₀ hp).mp hle
    exact ⟨add_nonneg hx.1 (mul_nonneg ht hp.le), by linarith⟩
  · have hn := lt_of_le_of_ne (le_of_not_gt hp) hh
    have hlower := (le_div_iff₀ (neg_pos.mpr hn)).mp hle
    have hsign := mul_nonpos_of_nonneg_of_nonpos ht hn.le
    constructor <;> linarith [hx.2]

omit [Fintype P] in
theorem null_image (V : I → P → ℝ) (x h : I → ℝ) (t : ℝ)
    (hh : imageVec V h = 0) :
    imageVec V (fun i => x i + t * h i) = imageVec V x := by
  funext j
  have hj : (∑ i, h i * V i j) = 0 := congrFun hh j
  unfold imageVec
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum, hj, mul_zero, add_zero]

omit [Fintype P] in
/-- Algorithm 1, one step. The index minimizing the wall distance certifies
strict progress. No assumption about conditioning of the rows is required. -/
theorem null_step (V : I → P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (x : I → ℝ) (hx : Box x) (hmany : r < (fractional x).card) :
    ∃ y : I → ℝ, Box y ∧ imageVec V y = imageVec V x ∧
      (fractional y).card < (fractional x).card ∧
      ∀ i, i ∉ fractional x → y i = x i := by
  classical
  obtain ⟨h, ⟨k,hk⟩, hs, hv⟩ := hr (fractional x) hmany
  let active := univ.filter fun i => h i ≠ 0
  have hne : active.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image active (fun i => wall (x i) (h i)) hne
  have hm' : h m ≠ 0 := (mem_filter.mp hm).2
  have mf : m ∈ fractional x := by
    by_contra hmf
    exact hm' (hs m hmf)
  let t := wall (x m) (h m)
  have ht : 0 < t := wall_pos ((mem_fractional x m).mp mf) hm'
  let y := fun i => x i + t * h i
  have fixed : ∀ i, i ∉ fractional x → y i = x i := by
    intro i hi
    simp [y, hs i hi]
  have hy : Box y := by
    intro i
    by_cases hi : h i = 0
    · simpa [y, hi] using hx i
    · exact wall_feasible (hx i) ht.le hi
        (hmin i (mem_filter.mpr ⟨mem_univ i, hi⟩))
  have hmend : y m = 0 ∨ y m = 1 := wall_hit hm'
  have hsub : fractional y ⊂ fractional x := by
    constructor
    · intro i hi
      by_contra hn
      have hz := (mem_fractional y i).mp hi
      rw [fixed i hn] at hz
      exact hn ((mem_fractional x i).mpr hz)
    · intro h
      have hz := (mem_fractional y m).mp (h mf)
      rcases hmend with hz' | hz' <;> linarith [hz.1, hz.2]
  exact ⟨y, hy, null_image V x h t hv, card_lt_card hsub, fixed⟩

omit [Fintype P] in
/-- Lemma 3.1. Fuel is the number of fractional coordinates at the start. -/
theorem reduce (V : I → P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (x : I → ℝ) (hx : Box x) :
    ∃ y : I → ℝ, Box y ∧ imageVec V y = imageVec V x ∧
      (fractional y).card ≤ r ∧ ∀ i, i ∉ fractional x → y i = x i := by
  suffices aux : ∀ n : ℕ, ∀ z : I → ℝ, Box z → (fractional z).card ≤ n →
      ∃ y : I → ℝ, Box y ∧ imageVec V y = imageVec V z ∧
        (fractional y).card ≤ r ∧ ∀ i, i ∉ fractional z → y i = z i from
    aux _ x hx le_rfl
  intro n
  induction n with
  | zero =>
    intro z _hz hcount
    exact ⟨z, _hz, rfl, by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro z hz hcount
    by_cases hdone : (fractional z).card ≤ r
    · exact ⟨z, hz, rfl, hdone, fun _ _ => rfl⟩
    obtain ⟨w,hw,hwv,hdec,hfix⟩ := null_step V hr z hz (lt_of_not_ge hdone)
    obtain ⟨y,hy,hyv,hyc,hkeep⟩ := ih w hw (by omega)
    refine ⟨y, hy, hyv.trans hwv, hyc, ?_⟩
    intro i hi
    have he := hfix i hi
    have hiw : i ∉ fractional w := by
      rw [mem_fractional, he, ← mem_fractional]
      exact hi
    exact (hkeep i hiw).trans he

/-! ## Conditional expectations and certificates -/

theorem quarter (x : ℝ) : x*(1-x) ≤ 1/4 := by
  nlinarith [sq_nonneg (x - 1/2)]

/-- Two-point conditional second moment, including an arbitrary offset y. -/
theorem split_square (y v p : ℝ) :
    (1-p)*(y-p*v)^2 + p*(y+(1-p)*v)^2 = y^2 + p*(1-p)*v^2 := by ring

theorem bernoulli_mean (d p : ℝ) : (1-p)*(d*(0-p)) + p*(d*(1-p)) = 0 := by ring

theorem split_energy (y v : P → ℝ) (p : ℝ) :
    (1-p)*energy (fun j => y j-p*v j) + p*energy (fun j => y j+(1-p)*v j)
      = energy y + p*(1-p)*energy v := by
  unfold energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun j _ => split_square (y j) (v j) p

section Updates
variable [DecidableEq I]

omit [Fintype P] in
theorem update_image (V : I → P → ℝ) (x : I → ℝ) (i : I) (b : ℝ) (j : P) :
    imageVec V (Function.update x i b) j = imageVec V x j + (b-x i)*V i j := by
  unfold imageVec
  have he : (∑ k ∈ univ.erase i, Function.update x i b k * V k j) =
      ∑ k ∈ univ.erase i, x k * V k j := by
    apply sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [← Finset.add_sum_erase univ (fun k => Function.update x i b k * V k j) (mem_univ i),
      ← Finset.add_sum_erase univ (fun k => x k * V k j) (mem_univ i),
      Function.update_self, he]
  ring

theorem split_loss (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (i : I) :
    (1-x i) * loss V a (Function.update x i 0) +
      x i * loss V a (Function.update x i 1) =
      loss V a x + x i * (1-x i) * energy (V i) := by
  have hs := split_energy (fun j => a j + imageVec V x j) (V i) (x i)
  simpa only [loss, update_image, zero_sub, zero_add, neg_mul, ← add_assoc, sub_eq_add_neg]
    using hs

/-- Algorithm 2 breaks ties toward the lower endpoint. -/
def choice (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  if loss V a (Function.update x i 0) ≤ loss V a (Function.update x i 1)
  then 0 else 1

theorem choice_endpoint (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (i : I) :
    choice V a x i = 0 ∨ choice V a x i = 1 := by
  unfold choice
  split_ifs <;> simp

theorem choice_bound (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (hx : Box x) (i : I) :
    loss V a (Function.update x i (choice V a x i)) ≤
      loss V a x + x i * (1-x i) * energy (V i) := by
  rw [← split_loss]
  unfold choice
  split_ifs with h
  · linarith [mul_le_mul_of_nonneg_left h (hx i).1]
  · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr (hx i).2)]

/-- Lemma 3.2, first inequality. The induction permits any processing order.
Coordinates outside s are preserved, including forced endpoint choices. -/
theorem complete_on (V : I → P → ℝ) (a : P → ℝ) (s : Finset I)
    (x : I → ℝ) (hx : Box x) :
    ∃ z : I → ℝ, (∀ i ∈ s, z i = 0 ∨ z i = 1) ∧
      (∀ i, i ∉ s → z i = x i) ∧
      loss V a z ≤ loss V a x + ∑ i ∈ s, x i * (1-x i) * energy (V i) := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x, by simp, fun _ _ => rfl, by simp⟩
  | @insert i s hi ih =>
    let w := Function.update x i (choice V a x i)
    have hwi : w i = choice V a x i := Function.update_self ..
    have hwk : ∀ k, k ≠ i → w k = x k := fun _ hk => Function.update_of_ne hk ..
    have hw : Box w := by
      intro k
      by_cases he : k = i
      · subst k
        rw [hwi]
        rcases choice_endpoint V a x i with h | h <;> rw [h] <;> norm_num
      · rw [hwk k he]
        exact hx k
    obtain ⟨z,hz,hfix,hcost⟩ := ih w hw
    refine ⟨z, ?_, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with hki | hks
      · subst k
        rw [hfix i hi, hwi]
        exact choice_endpoint V a x i
      · exact hz k hks
    · intro k hk
      simp only [mem_insert, not_or] at hk
      exact (hfix k hk.2).trans (hwk k hk.1)
    · have he : (∑ k ∈ s, w k * (1-w k) * energy (V k)) =
          ∑ k ∈ s, x k * (1-x k) * energy (V k) := by
        apply sum_congr rfl
        intro k hk
        have hki : k ≠ i := by rintro rfl; exact hi hk
        rw [hwk k hki]
      have hwloss : loss V a w ≤ loss V a x + x i * (1-x i) * energy (V i) :=
        choice_bound V a x hx i
      rw [he] at hcost
      rw [sum_insert hi]
      linarith

end Updates

theorem complete (V : I → P → ℝ) (a : P → ℝ) (x : I → ℝ) (hx : Box x) :
    ∃ z : I → ℝ, Binary z ∧ (∀ i, i ∉ fractional x → z i = x i) ∧
      loss V a z ≤ loss V a x + ∑ i ∈ fractional x, x i * (1-x i) * energy (V i) ∧
      loss V a z ≤ loss V a x + (∑ i ∈ fractional x, energy (V i)) / 4 := by
  classical
  obtain ⟨z,hz,hfix,hcost⟩ := complete_on V a (fractional x) x hx
  refine ⟨z, ?_, hfix, hcost, hcost.trans (add_le_add_left ?_ _)⟩
  · intro i
    by_cases hi : i ∈ fractional x
    · exact hz i hi
    · rw [hfix i hi]
      exact outside_binary hx hi
  · rw [Finset.sum_div]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_right (quarter (x i)) (energy_nonneg (V i))]

omit [Fintype I] in
/-- A cap on the squared row energies bounds the total residual energy. -/
theorem row_cap (V : I → P → ℝ) (s : Finset I) {r : ℕ} {B : ℝ}
    (hb : 0 ≤ B) (hs : s.card ≤ r) (hc : ∀ i ∈ s, energy (V i) ≤ B) :
    (∑ i ∈ s, energy (V i)) ≤ (r : ℝ) * B := by
  calc
    _ ≤ ∑ _i ∈ s, B := sum_le_sum hc
    _ = (s.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb

/-- Theorem 3.3, first inequality. B = R². The sharper hypothesis bounds
only the initially fractional rows, so the result also applies after fixing
an arbitrary branch of the heavy-row enumeration. -/
theorem round_from (V : I → P → ℝ) (a : P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (x : I → ℝ) (hx : Box x) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ i ∈ fractional x, energy (V i) ≤ B) :
    ∃ z : I → ℝ, Binary z ∧ (∀ i, i ∉ fractional x → z i = x i) ∧
      loss V a z ≤ loss V a x + (r : ℝ)*B/4 := by
  obtain ⟨y,hy,himage,hcard,hfix⟩ := reduce V hr x hx
  obtain ⟨z,hz,hkeep,_,hcost⟩ := complete V a y hy
  have hout : ∀ i, i ∉ fractional x → i ∉ fractional y := by
    intro i hi
    rw [mem_fractional, hfix i hi, ← mem_fractional]
    exact hi
  have hyc : ∀ i ∈ fractional y, energy (V i) ≤ B := by
    intro i hi
    exact hc i (by by_contra hn; exact hout i hn hi)
  have hloss : loss V a y = loss V a x := by unfold loss; rw [himage]
  rw [hloss] at hcost
  refine ⟨z,hz,fun i hi => (hkeep i (hout i hi)).trans (hfix i hi),?_⟩
  linarith [row_cap V (fractional y) hb hcard hyc]

/-- Theorem 3.3 and Algorithm 3. This form compares to every binary point
simultaneously. A feasible η-optimal relaxed start is the only solver input. -/
theorem dynamic (V : I → P → ℝ) (a : P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (x : I → ℝ) (hx : Box x) (R η : ℝ)
    (hc : ∀ i, energy (V i) ≤ R^2)
    (hqp : ∀ w, Box w → loss V a x ≤ loss V a w + η) :
    ∃ z, Binary z ∧ loss V a z ≤ loss V a x + (r : ℝ)*R^2/4 ∧
      ∀ w, Binary w → loss V a z ≤ loss V a w + (r : ℝ)*R^2/4 + η := by
  obtain ⟨z,hz,_,hcost⟩ := round_from V a hr x hx (sq_nonneg R) (fun i _ => hc i)
  refine ⟨z,hz,hcost,?_⟩
  intro w hw
  linarith [hqp w (binary_box hw)]

/-- Corollary 3.4. The clipping term is not dropped. -/
theorem target_start (V : I → P → ℝ) (g : P → ℝ) {r : ℕ} (hr : RankAtMost V r)
    (θ : I → ℝ) (hθ : Box θ) (R : ℝ) (hc : ∀ i, energy (V i) ≤ R^2) :
    ∃ z, Binary z ∧ loss V (intercept V g θ) z ≤ energy g + (r : ℝ)*R^2/4 := by
  obtain ⟨z,hz,_,hcost⟩ :=
    round_from V (intercept V g θ) hr θ hθ (sq_nonneg R) (fun i _ => hc i)
  rw [target_loss] at hcost
  exact ⟨z,hz,hcost⟩

theorem effective_ratio (r E B : ℝ) (he : 0 < E) :
    (r*B/4)/(E/12) = 3*r/(E/B) := by
  field_simp
  ring

theorem beats_dither (r E B : ℝ) (hb : 0 < B) (h : 3*r < E/B) :
    r*B/4 < E/12 := by
  linarith [(lt_div_iff₀ hb).mp h]

/-- The combinatorial rank witness used by the reduction is provided by
Mathlib's ordinary matrix rank. No oracle for finding null vectors is assumed. -/
theorem matrix_rank_bound (V : Matrix I P ℝ) : RankAtMost V V.rank := by
  classical
  intro s hs
  let rows : s → P → ℝ := fun i => V i.val
  have sub : Submodule.span ℝ (Set.range rows) ≤
      Submodule.span ℝ (Set.range V.row) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  have hdep : ¬ LinearIndependent ℝ rows := by
    intro hi
    have hle := Submodule.finrank_mono sub
    rw [← Matrix.rank_eq_finrank_span_row] at hle
    have heq := linearIndependent_iff_card_eq_finrank_span.mp hi
    rw [Fintype.card_coe] at heq
    exact (not_le_of_gt hs) (heq.le.trans hle)
  obtain ⟨g,hg,⟨i,hi⟩⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let h : I → ℝ := fun k => if hk : k ∈ s then g ⟨k,hk⟩ else 0
  have hsupp : ∀ k, k ∉ s → h k = 0 := by
    intro k hk
    simp [h,hk]
  refine ⟨h,⟨i.val,by simpa [h,i.property] using hi⟩,hsupp,?_⟩
  funext j
  change (∑ k, h k * V k j) = 0
  rw [← sum_subset (subset_univ s) (fun k _ hk => by rw [hsupp k hk, zero_mul]),
      ← s.sum_attach (fun k => h k * V k j)]
  have hj := congrFun hg j
  simpa [Finset.sum_apply, rows, h] using hj

/-- Theorem 3.3 in matrix notation. For η = 0 this is equation (9). -/
theorem matrix_dynamic (V : Matrix I P ℝ) (a : P → ℝ) (x : I → ℝ)
    (hx : Box x) (R η : ℝ) (hc : ∀ i, energy (V i) ≤ R^2)
    (hqp : ∀ w, Box w → loss V a x ≤ loss V a w + η) :
    ∃ z, Binary z ∧ loss V a z ≤ loss V a x + (V.rank : ℝ)*R^2/4 ∧
      ∀ w, Binary w → loss V a z ≤ loss V a w + (V.rank : ℝ)*R^2/4 + η :=
  dynamic V a (matrix_rank_bound V) x hx R η hc hqp

/-! ## Static loss and the bias convention

Here E is a finite weighted sum over samples. Equations are linear in the
weights, so positivity is not necessary for the equalities. Normalization is
required for the bias terms.
-/

def expect (w Y : Ω → ℝ) : ℝ := ∑ ω, w ω * Y ω

def dot (u v : I → ℝ) : ℝ := ∑ i, u i * v i

def gram (w : Ω → ℝ) (X : Ω → I → ℝ) (i k : I) : ℝ :=
  expect w (fun ω => X ω i * X ω k)

def quad (M : I → I → ℝ) (e : I → ℝ) : ℝ :=
  ∑ i, ∑ k, e i * M i k * e k

def mean (w : Ω → ℝ) (X : Ω → I → ℝ) (i : I) : ℝ :=
  expect w (fun ω => X ω i)

def centered (M : I → I → ℝ) (μ : I → ℝ) (i k : I) : ℝ :=
  M i k - μ i * μ k

theorem expect_dot (w : Ω → ℝ) (X : Ω → I → ℝ) (e : I → ℝ) :
    expect w (fun ω => dot (X ω) e) = dot (mean w X) e := by
  unfold dot mean expect
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro ω _
  ring

theorem expect_square (w : Ω → ℝ) (X : Ω → I → ℝ) (e : I → ℝ) :
    expect w (fun ω => dot (X ω) e ^ 2) = quad (gram w X) e := by
  unfold quad gram expect dot
  simp only [sq, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro ω _
  ring

theorem gram_psd (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (X : Ω → I → ℝ) (e : I → ℝ) :
    0 ≤ quad (gram w X) e := by
  rw [← expect_square]
  exact sum_nonneg fun ω _ => mul_nonneg (hw ω) (sq_nonneg _)

/-- Fixed-bias decomposition over output columns, including singular metrics. -/
theorem static_loss (w : Ω → ℝ) (X : Ω → I → ℝ) (E : J → I → ℝ) :
    expect w (fun ω => energy (fun j => dot (X ω) (E j))) =
      ∑ j, quad (gram w X) (E j) := by
  unfold expect energy
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => expect_square w X (E j)

/-- Theorem 4.1, equation (15). Nonempty finite feasible sets R give
actual minimizing columns, a feasible minimizing matrix, and the sum of
the minimum values. -/
theorem static_minimum (w : Ω → ℝ) (X : Ω → I → ℝ) (R : J → Finset (I → ℝ))
    (hr : ∀ j, (R j).Nonempty) :
    ∃ E : J → I → ℝ,
      (∀ j, E j ∈ R j) ∧
      (∀ j, ∀ e ∈ R j, quad (gram w X) (E j) ≤ quad (gram w X) e) ∧
      expect w (fun ω => energy (fun j => dot (X ω) (E j))) =
        (∑ j, quad (gram w X) (E j)) ∧
      ∀ F : J → I → ℝ, (∀ j, F j ∈ R j) →
        expect w (fun ω => energy (fun j => dot (X ω) (E j))) ≤
        expect w (fun ω => energy (fun j => dot (X ω) (F j))) := by
  classical
  choose E hE hmin using fun j => exists_min_image (R j) (quad (gram w X)) (hr j)
  refine ⟨E,hE,hmin,static_loss w X E,?_⟩
  intro F hF
  rw [static_loss, static_loss]
  exact sum_le_sum fun j _ => hmin j (F j) (hF j)

/-- Equation (14), algebraic form. -/
theorem mean_split (M : I → I → ℝ) (μ e : I → ℝ) :
    quad M e = quad (centered M μ) e + dot μ e ^ 2 := by
  unfold quad centered dot
  simp only [sq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

theorem bias_square (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1)
    (X : Ω → I → ℝ) (e : I → ℝ) (c : ℝ) :
    expect w (fun ω => (dot (X ω) e + c)^2) =
      quad (centered (gram w X) (mean w X)) e + (dot (mean w X) e + c)^2 := by
  have h : expect w (fun ω => (dot (X ω) e+c)^2) =
      expect w (fun ω => dot (X ω) e ^ 2) +
      2*c*expect w (fun ω => dot (X ω) e) + c^2*(∑ ω, w ω) := by
    unfold expect
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro ω _
    ring
  rw [h, expect_square, expect_dot, hw, mean_split (gram w X) (mean w X) e]
  ring

/-- Remark 4.2. Optimal correction and its exact gap to any other bias. -/
theorem optimal_bias (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1)
    (X : Ω → I → ℝ) (e : I → ℝ) :
    expect w (fun ω => (dot (X ω) e + (-dot (mean w X) e))^2) =
      quad (centered (gram w X) (mean w X)) e ∧
    ∀ c : ℝ, quad (centered (gram w X) (mean w X)) e ≤
      expect w (fun ω => (dot (X ω) e + c)^2) := by
  constructor
  · rw [bias_square w hw]
    simp
  · intro c
    rw [bias_square w hw]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-! ## Independent-decision reference identities -/

/-- Lemmas 2.1 and 2.2 at the second-moment interface. The input errors
already include the grid gaps. Pairwise orthogonality suffices. -/
theorem reference_energy (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1)
    (X : Ω → I → ℝ) (V : I → P → ℝ) (g : P → ℝ) (variance : I → ℝ)
    (hzero : ∀ i, mean w X i = 0)
    (hdiag : ∀ i, gram w X i i = variance i)
    (hoff : ∀ i k, k ≠ i → gram w X i k = 0) :
    expect w (fun ω => loss V g (X ω)) =
      energy g + ∑ i, variance i * energy (V i) := by
  classical
  have hcol (j : P) :
      expect w (fun ω => (g j + imageVec V (X ω) j)^2) =
        g j ^ 2 + ∑ i, variance i * (V i j)^2 := by
    let e := fun i => V i j
    have hμ : dot (mean w X) e = 0 := by simp [dot,hzero]
    have he : quad (gram w X) e = ∑ i, variance i * V i j ^ 2 := by
      unfold quad
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · rw [hdiag]
        dsimp [e]
        ring
      · intro k _ hki
        rw [hoff i k hki, mul_zero, zero_mul]
      · simp
    have hsplit := mean_split (gram w X) (mean w X) e
    rw [hμ] at hsplit
    have h := bias_square w hw X e (g j)
    rw [hμ] at h
    change expect w (fun ω => (g j + dot (X ω) e)^2) = _
    simp_rw [add_comm (g j)]
    linarith
  unfold expect loss energy
  simp only [Finset.mul_sum]
  rw [sum_comm, sum_comm (f := fun i j => variance i * V i j ^ 2),
      ← Finset.sum_add_distrib]
  exact sum_congr rfl fun j _ => hcol j

theorem dither_reference (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1)
    (X : Ω → I → ℝ) (V : I → P → ℝ) (Δ : I → ℝ)
    (hzero : ∀ i, mean w X i = 0)
    (hdiag : ∀ i, gram w X i i = (Δ i)^2/12)
    (hoff : ∀ i k, k ≠ i → gram w X i k = 0) :
    expect w (fun ω => loss V 0 (X ω)) =
      (∑ i, Δ i ^ 2 * energy (V i)) / 12 := by
  rw [reference_energy w hw X V 0 (fun i => Δ i ^ 2/12) hzero hdiag hoff,
      Finset.sum_div]
  have he : energy (0 : P → ℝ) = 0 := by simp [energy]
  rw [he,zero_add]
  apply sum_congr rfl
  intro i _
  ring

/-! ## Reductions behind the hardness results -/

/-- Equation (18), binary coordinates represented by a predicate. -/
theorem partition_iff (v : I → ℝ) (b : I → Bool) :
    (∑ i, ((if b i then (1:ℝ) else 0) - 1/2) * v i)^2 = 0 ↔
      (∑ i, if b i then v i else 0) = ∑ i, if b i then 0 else v i := by
  have h : (∑ i, ((if b i then (1:ℝ) else 0) - 1/2) * v i) =
      ((∑ i, if b i then v i else 0) - ∑ i, if b i then 0 else v i) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [h, sq_eq_zero_iff]
  constructor <;> intro he <;> linarith

theorem outer_quad (v e : I → ℝ) :
    quad (fun i k => v i * v k) e = (∑ i, e i * v i)^2 := by
  unfold quad
  simp only [sq, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

/-- Half-integral signed error. -/
def signError (b : Bool) : ℝ := if b then 1/2 else -1/2

theorem edge_cost (b c : Bool) :
    (signError b + signError c)^2 = 1 - (if b ≠ c then (1:ℝ) else 0) := by
  cases b <;> cases c <;> norm_num [signError]

omit [Fintype I] in
/-- Equation (19). Edge indices may repeat, so this also holds for a multigraph. -/
theorem cut_identity (u v : J → I) (b : I → Bool) :
    (∑ j, (signError (b (u j)) + signError (b (v j)))^2) =
      (Fintype.card J : ℝ) - ∑ j, if b (u j) ≠ b (v j) then (1:ℝ) else 0 := by
  simp only [edge_cost, Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]

omit [Fintype I] in
theorem cut_threshold (u v : J → I) (b : I → Bool) (C : ℝ) :
    (∑ j, (signError (b (u j)) + signError (b (v j)))^2) ≤ (Fintype.card J : ℝ) - C ↔
      C ≤ ∑ j, if b (u j) ≠ b (v j) then (1:ℝ) else 0 := by
  rw [cut_identity]
  exact sub_le_sub_iff_left _

/-! ## Heavy-row enumeration (Corollary 3.5) -/

def total (V : I → P → ℝ) := ∑ i, energy (V i)

def heavy (V : I → P → ℝ) (τ : ℝ) := univ.filter (fun i => τ < energy (V i))

theorem heavy_card (V : I → P → ℝ) (ε : ℝ) (r : ℕ)
    (he : 0 < ε) (hr : 0 < (r : ℝ)) (hv : 0 < total V) :
    ((heavy V (ε * total V / (3*r))).card : ℝ) < 3*r/ε := by
  let τ := ε * total V / (3*r)
  let H := heavy V τ
  have ht : 0 < τ := div_pos (mul_pos he hv) (by linarith)
  by_cases hn : H.Nonempty
  · have hlt : (∑ _i ∈ H, τ) < ∑ i ∈ H, energy (V i) :=
      sum_lt_sum_of_nonempty hn fun i hi => (mem_filter.mp hi).2
    have hle : (∑ i ∈ H, energy (V i)) ≤ total V :=
      sum_le_sum_of_subset_of_nonneg (subset_univ H) fun i _ _ => energy_nonneg _
    have hh : (H.card : ℝ) * τ < total V := by
      simpa using (hlt.trans_le hle)
    have hratio : total V / τ = 3*r/ε := by
      unfold τ
      field_simp
      ring
    exact ((lt_div_iff₀ ht).mpr hh).trans_eq hratio
  · change (H.card : ℝ) < _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact div_pos (by linarith) he

/-- Any externally chosen branch represents a partial assignment on H. -/
def Matches (H : Finset I) (b : H → Bool) (x : I → ℝ) : Prop :=
  ∀ i : H, x i.val = (if b i then 1 else 0)

/-- The branch solver may be η-suboptimal. The returned z remains on
the specified face. -/
theorem heavy_branch (V : I → P → ℝ) (a : P → ℝ) {r : ℕ}
    (hr : RankAtMost V r) (τ η : ℝ) (ht : 0 ≤ τ) (b : heavy V τ → Bool)
    (x : I → ℝ) (hx : Box x) (hb : Matches (heavy V τ) b x)
    (hqp : ∀ w, Box w → Matches (heavy V τ) b w → loss V a x ≤ loss V a w + η) :
    ∃ z, Binary z ∧ Matches (heavy V τ) b z ∧
      ∀ w, Binary w → Matches (heavy V τ) b w →
        loss V a z ≤ loss V a w + (r : ℝ)*τ/4 + η := by
  have hi : ∀ i ∈ heavy V τ, i ∉ fractional x := by
    intro i him
    rw [mem_fractional, hb ⟨i,him⟩]
    split_ifs <;> norm_num
  have hc : ∀ i ∈ fractional x, energy (V i) ≤ τ := by
    intro i hif
    by_contra h
    exact hi i (mem_filter.mpr ⟨mem_univ i,lt_of_not_ge h⟩) hif
  obtain ⟨z,hz,hfixed,hcost⟩ := round_from V a hr x hx ht hc
  refine ⟨z,hz,fun i => (hfixed i.val (hi _ i.property)).trans (hb i),?_⟩
  intro w hw hmw
  linarith [hqp w (binary_box hw) hmw]

/-- Minimize across the finite list of completed branches. -/
theorem best_branch (V : I → P → ℝ) (a : P → ℝ) (H : Finset I)
    (z : (H → Bool) → I → ℝ) (δ : ℝ) (hz : ∀ b, Binary (z b))
    (hbranch : ∀ b w, Binary w → Matches H b w → loss V a (z b) ≤ loss V a w + δ) :
    ∃ b, Binary (z b) ∧ ∀ w, Binary w → loss V a (z b) ≤ loss V a w + δ := by
  classical
  obtain ⟨b,_,hmin⟩ := exists_min_image univ (fun b => loss V a (z b)) univ_nonempty
  refine ⟨b,hz b,?_⟩
  intro w hw
  let c := fun i : H => decide (w i.val = 1)
  have hm : Matches H c w := by
    intro i
    rcases hw i.val with hh | hh <;> simp [c,hh]
  exact (hmin c (mem_univ c)).trans (hbranch c w hw hm)

theorem heavy_penalty (E ε r : ℝ) (hr : 0 < r) :
    r*(ε*E/(3*r))/4 = ε*(E/12) := by
  field_simp
  ring

/-! ## Appendix A, directional estimates -/

theorem directional_second_moment (w : Ω → ℝ) (Z : Ω → I → ℝ) (R : ℝ)
    (h : ∀ i, expect w (fun ω => Z ω i ^ 2) ≤ 10*R^2) :
    expect w (fun ω => energy (Z ω)) ≤ 10*R^2*(Fintype.card I : ℝ) := by
  unfold expect energy
  simp only [Finset.mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, 10*R^2 := sum_le_sum fun i _ => h i
    _ = _ := by simp [mul_comm]

/-- Eq. (24) in an eigenbasis. The tail covariance bound is needed only
along the tail eigenvectors. λ holds the nonnegative tail eigenvalues. -/
theorem head_tail (w Y : Ω → ℝ) (T : Ω → I → ℝ) (eigenvalues : I → ℝ) (B variance : ℝ)
    (hh : expect w Y ≤ B) (hl : ∀ i, 0 ≤ eigenvalues i)
    (ht : ∀ i, expect w (fun ω => T ω i ^ 2) ≤ variance) :
    expect w (fun ω => Y ω + ∑ i, eigenvalues i * T ω i ^ 2) ≤ B + variance * ∑ i, eigenvalues i := by
  unfold expect
  simp only [mul_add,Finset.sum_add_distrib, Finset.mul_sum]
  apply add_le_add hh
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have he : (∑ ω, w ω * (eigenvalues i * T ω i ^ 2)) =
      expect w (fun ω => T ω i ^ 2) * eigenvalues i := by
    unfold expect
    rw [Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (ht i) (hl i)

/-! ## Appendix B, one-flip metric descent -/
section Flips
variable [DecidableEq I]

def bilinear (M : I → I → ℝ) (x y : I → ℝ) : ℝ :=
  ∑ k, imageVec M x k * y k

omit [DecidableEq I] in
theorem quad_eq (M : I → I → ℝ) (x : I → ℝ) : quad M x = bilinear M x x := by
  unfold quad bilinear imageVec
  simp only [Finset.sum_mul]
  exact sum_comm

theorem flip_left (M : I → I → ℝ) (x y : I → ℝ) (i : I) (s : ℝ) :
    bilinear M (Function.update x i (x i+s)) y =
      bilinear M x y + s * ∑ k, M i k * y k := by
  unfold bilinear
  simp only [update_image, add_sub_cancel_left, add_mul, Finset.sum_add_distrib, mul_assoc,
    Finset.mul_sum]

theorem flip_right (M : I → I → ℝ) (x y : I → ℝ) (i : I) (s : ℝ) :
    bilinear M x (Function.update y i (y i+s)) =
      bilinear M x y + s * imageVec M x i := by
  let N := fun k : I => fun _j : I => imageVec M x k
  have h := update_image N y i (y i+s) i
  simpa only [N, imageVec, bilinear, add_sub_cancel_left, mul_comm] using h

/-- Algorithm 4, exact symmetric-metric increment. -/
theorem flip_increment (M : I → I → ℝ) (hsym : ∀ i k, M i k = M k i)
    (e : I → ℝ) (i : I) (s : ℝ) :
    quad M (Function.update e i (e i + s)) - quad M e =
      2*s*imageVec M e i + s^2*M i i := by
  have hrow : (∑ k, M i k * e k) = imageVec M e i := by
    apply sum_congr rfl
    intro k _
    rw [hsym i k, mul_comm]
  rw [quad_eq, quad_eq, flip_right, flip_left, update_image, hrow]
  ring

theorem flip_decreases (M : I → I → ℝ) (hsym : ∀ i k, M i k = M k i)
    (e : I → ℝ) (i : I) (s : ℝ) :
    quad M (Function.update e i (e i+s)) < quad M e ↔
      2*s*imageVec M e i + s^2*M i i < 0 := by
  rw [← flip_increment M hsym, sub_neg]

end Flips

/-- No infinite strict descent in a finite feasible set. -/
theorem finite_descent {α : Type*} [Finite α] (f : α → ℝ) (path : ℕ → α) :
    ¬ ∀ n : ℕ, f (path (n+1)) < f (path n) := by
  intro h
  have hanti : StrictAnti (fun n => f (path n)) := strictAnti_nat_of_succ_lt h
  have hinj : Function.Injective path := fun _ _ he => hanti.injective (congrArg f he)
  letI : Finite ℕ := Finite.of_injective path hinj
  exact not_finite ℕ


/-- Equation (25), finite-precision reduction followed by exact completion.
u and δ are the nonnegative norms specified by their squares, so the proof
also covers zero residuals without a separate division case. -/
theorem drift_completion (V : I → P → ℝ) (a : P → ℝ) (x y : I → ℝ) (hy : Box y)
    (u δ : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ δ) (hx : loss V a x = u^2)
    (hdiff : energy (fun j => imageVec V y j - imageVec V x j) = δ^2) :
    ∃ z, Binary z ∧ loss V a z ≤ loss V a x + 2*δ*u + δ^2 +
      (∑ i ∈ fractional y, energy (V i))/4 := by
  let f := fun j => a j + imageVec V x j
  let g := fun j => imageVec V y j - imageVec V x j
  have hcs : dot f g ^ 2 ≤ energy f * energy g :=
    Finset.sum_mul_sq_le_sq_mul_sq univ f g
  change energy f = u^2 at hx
  change energy g = δ^2 at hdiff
  rw [hx,hdiff] at hcs
  have hdot : dot f g ≤ δ*u := by
    by_contra! h
    have hsq := mul_self_lt_mul_self (mul_nonneg hd hu) h
    nlinarith
  have heq : loss V a y = energy f + 2 * dot f g + energy g := by
    unfold loss energy dot
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [f,g]
    ring
  obtain ⟨z,hz,_,_,hzle⟩ := complete V a y hy
  refine ⟨z,hz,hzle.trans (add_le_add_right ?_ _)⟩
  change loss V a y ≤ energy f + 2*δ*u + δ^2
  linarith

/-- Corollary 3.5, numerical guarantee of the combined construction. -/
theorem heavy_enumeration (V : Matrix I P ℝ) (a : P → ℝ) (ε η : ℝ)
    (he : 0 < ε) (hr : 0 < (V.rank : ℝ)) (hv : 0 < total V)
    (τ : ℝ) (ht : τ = ε * total V / (3 * V.rank))
    (start : (heavy V τ → Bool) → I → ℝ)
    (hx : ∀ b, Box (start b)) (hb : ∀ b, Matches (heavy V τ) b (start b))
    (hqp : ∀ b w, Box w → Matches (heavy V τ) b w →
      loss V a (start b) ≤ loss V a w + η) :
    ((heavy V τ).card : ℝ) < 3 * V.rank/ε ∧
    ∃ z, Binary z ∧ ∀ w, Binary w →
      loss V a z ≤ loss V a w + ε*(total V/12) + η := by
  have hpos : 0 ≤ τ := by
    rw [ht]
    exact (div_pos (mul_pos he hv) (by linarith)).le
  have hpen : (V.rank : ℝ)*τ/4 = ε*(total V/12) := by
    rw [ht, heavy_penalty _ _ _ hr]
  constructor
  · rw [ht]
    exact heavy_card V ε V.rank he hr hv
  · choose z hz _hmatch hcost using fun b =>
      heavy_branch V a (matrix_rank_bound V) τ η hpos b (start b) (hx b) (hb b) (hqp b)
    obtain ⟨b,hzb,hbest⟩ := best_branch V a (heavy V τ) z (ε*(total V/12)+η) hz
      (by
        intro b w hw hm
        have h := hcost b w hw hm
        rw [hpen, add_assoc] at h
        exact h)
    refine ⟨z b,hzb,?_⟩
    intro w hw
    rw [add_assoc]
    exact hbest w hw

/-- The signless incidence Gram matrix is positive semidefinite, and its
quadratic form on half-integral sign errors is exactly the number of uncut edges. -/
theorem incidence_gram [DecidableEq I] (u v : J → I) (b : I → Bool) :
    let X := fun (j : J) (i : I) => (if i = u j then (1:ℝ) else 0) +
      (if i = v j then (1:ℝ) else 0)
    let Q := gram (fun _ : J => 1) X
    (∀ e : I → ℝ, 0 ≤ quad Q e) ∧
    quad Q (fun i => signError (b i)) =
      (Fintype.card J : ℝ) - ∑ j, if b (u j) ≠ b (v j) then (1:ℝ) else 0 := by
  intro X Q
  constructor
  · exact gram_psd _ (fun _ => zero_le_one) X
  · unfold Q
    rw [← expect_square, ← cut_identity]
    unfold expect
    apply sum_congr rfl
    intro j _
    simp [X,dot,add_mul,Finset.sum_add_distrib]


/-- Error of a binary adjacent-level decision. -/
def gridNoise (d θ : I → ℝ) (B : Ω → I → ℝ) (ω : Ω) (i : I) : ℝ :=
  d i * (B ω i - θ i)

omit [Fintype I] in
theorem noise_mean (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1)
    (d θ : I → ℝ) (B : Ω → I → ℝ) (hm : ∀ i, mean w B i = θ i) (i : I) :
    mean w (gridNoise d θ B) i = 0 := by
  have he : mean w (gridNoise d θ B) i =
      d i * (mean w B i - θ i * ∑ ω, w ω) := by
    unfold mean expect gridNoise
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro ω _
    ring
  rw [he,hm,hw]
  ring

omit [Fintype I] in
theorem noise_cross (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1) (d θ : I → ℝ)
    (B : Ω → I → ℝ) (hm : ∀ i, mean w B i = θ i) (i k : I) :
    gram w (gridNoise d θ B) i k =
      d i * d k * (gram w B i k - θ i * θ k) := by
  have he : gram w (gridNoise d θ B) i k = d i * d k *
      (gram w B i k - θ i * mean w B k - θ k * mean w B i +
        θ i * θ k * ∑ ω, w ω) := by
    unfold gram mean expect gridNoise
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro ω _
    ring
  rw [he,hm,hm,hw]
  ring

/-- Equation (3) for a finite weighted law. hpair is the factorization of
the joint upper-endpoint probability for two distinct Bernoulli variables.
No mutual independence beyond these pairwise equalities is needed. -/
theorem same_grid (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1)
    (d θ : I → ℝ) (B : Ω → I → ℝ) (V : I → P → ℝ) (g : P → ℝ)
    (hb : ∀ ω, Binary (B ω)) (hm : ∀ i, mean w B i = θ i)
    (hpair : ∀ i k, k ≠ i → gram w B i k = θ i * θ k) :
    expect w (fun ω => loss V g (gridNoise d θ B ω)) =
      energy g + ∑ i, (d i ^ 2 * θ i * (1 - θ i)) * energy (V i) := by
  apply reference_energy w hw _ V g _ (noise_mean w hw d θ B hm)
  · intro i
    have hdiag : gram w B i i = mean w B i := by
      unfold gram mean expect
      apply sum_congr rfl
      intro ω _
      rcases hb ω i with h | h <;> simp [h]
    rw [noise_cross w hw d θ B hm, hdiag, hm]
    ring
  · intro i k hki
    rw [noise_cross w hw d θ B hm, hpair i k hki]
    ring

/-- Equation (11) with B the attained maximum squared row norm. -/
theorem effective_range (V : I → P → ℝ) (B : ℝ) (hb : 0 < B)
    (hc : ∀ i, energy (V i) ≤ B) (ha : ∃ i, energy (V i) = B) :
    1 ≤ total V / B ∧ total V / B ≤ (Fintype.card I : ℝ) := by
  obtain ⟨i,hi⟩ := ha
  constructor
  · rw [le_div_iff₀ hb, one_mul, ← hi]
    exact single_le_sum (fun k _ => energy_nonneg (V k)) (mem_univ i)
  · rw [div_le_iff₀ hb]
    exact row_cap V univ hb.le (le_of_eq card_univ) (fun k _ => hc k)

/-- The obstruction in Open Problem 8.2. Rows of H index the output
blocks. HᵀH = KI suffices for the identity and the pigeonhole argument. -/
theorem shared_obstruction [Nonempty I] (H : I → I → ℝ)
    (hd : ∀ i, gram (fun _ => 1) H i i = (Fintype.card I : ℝ))
    (ho : ∀ i k, k ≠ i → gram (fun _ => 1) H i k = 0)
    (b : I → Bool) :
    let e := fun i => signError (b i)
    (∑ j, dot (H j) e ^ 2) = (Fintype.card I : ℝ)^2 / 4 ∧
    ∃ j, (Fintype.card I : ℝ) / 12 < dot (H j) e ^ 2 := by
  classical
  intro e
  have hz (i : I) : e i ^ 2 = 1/4 := by
    dsimp [e,signError]
    split_ifs <;> norm_num
  have he : (∑ j, dot (H j) e ^ 2) = (Fintype.card I : ℝ)^2 / 4 := by
    calc
      _ = quad (gram (fun _ => 1) H) e := by
        simpa [expect] using expect_square (fun _ => 1) H e
      _ = ∑ _i : I, (Fintype.card I : ℝ) / 4 := by
        unfold quad
        apply sum_congr rfl
        intro i _
        rw [sum_eq_single i]
        · rw [hd]
          have hmul := congrArg (fun t => (Fintype.card I : ℝ) * t) (hz i)
          linarith
        · intro k _ hki
          rw [ho i k hki, mul_zero, zero_mul]
        · simp
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
  refine ⟨he,?_⟩
  by_contra! h
  have hle : (∑ j, dot (H j) e ^ 2) ≤ ∑ _j : I, (Fintype.card I : ℝ) / 12 :=
    sum_le_sum (fun j _ => h j)
  rw [he, sum_const, card_univ, nsmul_eq_mul] at hle
  have hpos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  nlinarith


/-! ## Removing the optimizer as a mathematical premise

Continuity and compactness give an exact minimizer on every closed face
specified by fixed endpoint choices. Computational complexity is separate.
-/

theorem continuous_loss (V : I → P → ℝ) (a : P → ℝ) : Continuous (loss V a) := by
  unfold loss energy imageVec
  exact continuous_finset_sum _ fun j _ =>
    (continuous_const.add (continuous_finset_sum _ fun i _ =>
      (continuous_apply i).mul continuous_const)).pow 2

omit [Fintype I] in
theorem compact_box : IsCompact {x : I → ℝ | Box x} := by
  have heq : {x : I → ℝ | Box x} = Set.Icc (fun _ => 0) (fun _ => 1) := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [heq]
  exact isCompact_Icc

theorem relaxed_minimum (V : I → P → ℝ) (a : P → ℝ) :
    ∃ x, Box x ∧ ∀ w, Box w → loss V a x ≤ loss V a w := by
  have hn : {x : I → ℝ | Box x}.Nonempty :=
    ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  exact compact_box.exists_isMinOn hn (continuous_loss V a).continuousOn

/-- Theorem 3.3 including the existence of the optimizer in (7). -/
theorem dynamic_optimal (V : Matrix I P ℝ) (a : P → ℝ)
    (R : ℝ) (hc : ∀ i, energy (V i) ≤ R^2) :
    ∃ x z, Box x ∧ (∀ w, Box w → loss V a x ≤ loss V a w) ∧ Binary z ∧
      loss V a z ≤ loss V a x + (V.rank : ℝ)*R^2/4 ∧
      ∀ w, Binary w → loss V a z ≤ loss V a w + (V.rank : ℝ)*R^2/4 := by
  obtain ⟨x,hx,h⟩ := relaxed_minimum V a
  obtain ⟨z,hz,hl,hb⟩ := matrix_dynamic V a x hx R 0 hc (by simpa using h)
  exact ⟨x,z,hx,h,hz,hl,by simpa using hb⟩

/-- Minimize on a face even when all coordinates are fixed. -/
theorem face_minimum (V : I → P → ℝ) (a : P → ℝ) (H : Finset I) (b : H → Bool) :
    ∃ x, Box x ∧ Matches H b x ∧ ∀ w, Box w → Matches H b w →
      loss V a x ≤ loss V a w := by
  classical
  let z (i : I) : ℝ := if h : i ∈ H then (if b ⟨i,h⟩ then 1 else 0) else 0
  have hz : Box z := by
    intro i
    dsimp [z]
    split_ifs <;> norm_num
  have hmatch : Matches H b z := by
    intro i
    simp [z,i.property]
  have hc : IsClosed {x : I → ℝ | Matches H b x} := by
    have e : {x : I → ℝ | Matches H b x} =
        ⋂ i : H, {x : I → ℝ | x i.val = (if b i then 1 else 0)} := by
      ext x
      simp [Matches]
    rw [e]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i.val) continuous_const
  obtain ⟨x,hx,hm⟩ := (compact_box.inter_right hc).exists_isMinOn
    ⟨z,hz,hmatch⟩ (continuous_loss V a).continuousOn
  exact ⟨x,hx.1,hx.2,fun w hw hwb => hm ⟨hw,hwb⟩⟩

/-- Corollary 3.5 with branch minimizers obtained by compactness. -/
theorem heavy_exact (V : Matrix I P ℝ) (a : P → ℝ) (ε : ℝ)
    (he : 0 < ε) (hr : 0 < (V.rank : ℝ)) (hv : 0 < total V) :
    let H := heavy V (ε * total V / (3 * V.rank))
    (H.card : ℝ) < 3*V.rank/ε ∧
      ∃ z, Binary z ∧ ∀ w, Binary w → loss V a z ≤ loss V a w + ε*(total V/12) := by
  let τ := ε * total V / (3*V.rank)
  choose start hx hb hmin using face_minimum V a (heavy V τ)
  simpa only [add_zero] using heavy_enumeration V a ε 0 he hr hv τ rfl start hx hb
    (fun b w hw hm => by simpa only [add_zero] using hmin b w hw hm)

end Atlas.Discrepancy
