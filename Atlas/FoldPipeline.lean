import Atlas.FoldOptimal
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Prod.Lex

/-! Algorithm 1. Row-sharing patterns and finite dictionaries of inverse pairs.
Right operands are stored by column. Calibration batches share the same B.
All comparisons in the planner use exact rational arithmetic. -/
namespace Atlas.Preconditioning.Fold
open Finset
variable {m n k d : ℕ}

/-- A rational pair may be supplied without a proof. Check its product before use. -/
structure Gauge (k : ℕ) where
  fwd : Rows (k+1) k
  back : Rows (k+1) k

def unitGauge (k : ℕ) : Gauge k :=
  let e : Rows (k+1) k := fun i j => if i = j then 1 else 0
  ⟨e,e⟩

def Gauge.OK (t : Gauge k) : Prop :=
  ∀ i j : Fin (k+1), (∑ l, t.fwd i l * t.back l j) = if i = j then 1 else 0

instance gaugeDec (t : Gauge k) : Decidable t.OK := by unfold Gauge.OK; infer_instance

theorem unit_ok (k : ℕ) : (unitGauge k).OK := by
  intro i j
  simp [unitGauge,ite_mul]

def left (t : Gauge k) (A : Rows m k) : Rows m k :=
  fun i l => ∑ r, A i r * t.fwd r l

def right (t : Gauge k) (B : Rows n k) : Rows n k :=
  fun j l => ∑ r, t.back l r * B j r

theorem gauge_preserves (t : Gauge k) (ht : t.OK) (A : Rows m k) (B : Rows n k)
    (h : Fin (k+1) → ℚ) (hp : ∀ i, 0 < h i) (i : Fin m) (j : Fin n) :
    (∑ l, scale (left t A) h i l * unscale (right t B) h j l) =
      ∑ l, A i l * B j l := by
  rw [fold_preserves _ _ _ hp]
  unfold left right
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  trans ∑ s, A i s * (∑ l, t.fwd s l * t.back l r) * B j r
  · simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun s _ => sum_congr rfl fun l _ => by ring
  unfold Gauge.OK at ht
  simp [ht]

/-- A total assignment assigns every row to exactly one domain. -/
structure Pattern (m k d : ℕ) where
  domain : Fin m → Fin (d+1)
  basis : Fin (d+1) → Gauge k

def reference (m k d : ℕ) : Pattern m k d := ⟨fun _ => 0, fun _ => unitGauge k⟩

def restrictRows (p : Pattern m k d) (r : Fin (d+1)) (A : Rows m k) : Rows m k :=
  fun i l => if p.domain i = r then A i l else 0

def used (p : Pattern m k d) := (List.finRange m).map p.domain |>.dedup

theorem used_iff (p : Pattern m k d) (r : Fin (d+1)) :
    r ∈ used p ↔ ∃ i, p.domain i = r := by simp [used]

structure Plan (m k d : ℕ) extends Pattern m k d where
  h : Fin (d+1) → Fin (k+1) → ℚ

def fit (g : Grid) (A : Rows m k) (B : Rows n k) (c e : ℚ) (p : Pattern m k d) :
    Plan m k d :=
  ⟨p,fun r => screened g (left (p.basis r) (restrictRows p r A)) (right (p.basis r) B) c e⟩

def bare (p : Pattern m k d) : Plan m k d := ⟨p,fun _ _ => 1⟩

/-- Force each fit once per domain before scoring and calibration. -/
def cachePlan (p : Plan m k d) : Plan m k d :=
  let h := Vector.ofFn fun r => Vector.ofFn (p.h r)
  ⟨p.toPattern,fun r l => h[r][l]⟩

theorem cache_eq (p : Plan m k d) : cachePlan p = p := by
  cases p
  simp [cachePlan]

def candidates (g : Grid) (A : Rows m k) (B : Rows n k) (c e : ℚ)
    (ps : List (Pattern m k d)) : List (Plan m k d) :=
  ((reference m k d::ps).filter (fun p => decide (∀ r, (p.basis r).OK))).flatMap
    fun p => [bare p, cachePlan (fit g A B c e p)]

theorem candidates_preserve (g : Grid) (hg : g.Valid) (A : Rows m k) (B : Rows n k)
    (c e : ℚ) (ps : List (Pattern m k d)) (p : Plan m k d)
    (hp : p ∈ candidates g A B c e ps) (i : Fin m) (j : Fin n) :
    let r := p.domain i
    (∑ l, scale (left (p.basis r) A) (p.h r) i l *
      unscale (right (p.basis r) B) (p.h r) j l) = ∑ l, A i l * B j l := by
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hp
  have ok : ∀ r, (q.basis r).OK := of_decide_eq_true (List.mem_filter.mp hq).2
  simp only [List.mem_cons,List.not_mem_nil,or_false,cache_eq] at h
  rcases h with rfl|rfl
  · exact gauge_preserves _ (ok _) _ _ _ (fun _ => zero_lt_one) i j
  · exact gauge_preserves _ (ok _) A B ((fit g A B c e q).h (q.domain i)) (fun l =>
      hg.1.trans_le (screened_feasible g hg (left (q.basis (q.domain i)) (restrictRows q (q.domain i) A)) (right (q.basis (q.domain i)) B) c e l).1) i j

/-- RTN stores a step and integer vector per column. Half steps go toward +∞. -/
def stepSize (q : ℕ) (x : Fin (k+1) → ℚ) :=
  univ.sup' univ_nonempty (fun l => |x l|) / ((q+1:ℕ):ℚ)

def indexRTN (s z : ℚ) : ℤ := if s = 0 then 0 else ⌊z/s + 1/2⌋

def rtn (q : ℕ) (x : Fin (k+1) → ℚ) (l : Fin (k+1)) : ℚ :=
  let s := stepSize q x
  s * (indexRTN s (x l) : ℚ)

def stored (q : ℕ) (B : Rows n k) :=
  (List.finRange n).map fun j =>
    let s := stepSize q (B j)
    (s,(List.finRange (k+1)).map fun l => indexRTN s (B j l))

def storedCopies (q : ℕ) (B : Rows n k) (p : Plan m k d) :=
  ((used p.toPattern).map fun r =>
    stored q (unscale (right (p.basis r) B) (p.h r))).dedup.length

def predicted (A : Rows m k) (B : Rows n k) (c e : ℚ) (p : Plan m k d) :=
  ((used p.toPattern).map fun r => objective
    (left (p.basis r) (restrictRows p.toPattern r A)) (right (p.basis r) B) c e (p.h r)).sum

def loss (q : ℕ) (A : Rows m k) (B : Rows n k) (p : Plan m k d) :=
  ∑ i, ∑ j,
    let r := p.domain i
    let X := scale (left (p.basis r) A) (p.h r)
    let Y := unscale (right (p.basis r) B) (p.h r)
    ((∑ l, rtn q (X i) l * rtn q (Y j) l) - ∑ l, A i l * B j l)^2

structure Result (m k d : ℕ) where
  plan : Plan m k d
  predict : ℚ
  measure : ℚ
  cost : ℕ

def evaluate (A : Rows m k) (B : Rows n k) (c e : ℚ) (q : ℕ) (batch : List (Rows m k))
    (p : Plan m k d) : Result m k d :=
  let pred := predicted A B c e p
  ⟨p,pred,if batch.isEmpty then pred else (batch.map fun X => loss q X B p).sum,storedCopies q B p⟩

def priority (x : Result m k d) := toLex (x.measure,x.cost)

def chooseBest : List (Result m k d) → Option (Result m k d)
  | [] => none
  | x::xs => some (scan priority x xs)

theorem chooseBest_spec (xs : List (Result m k d)) (z : Result m k d)
    (hz : chooseBest xs = some z) :
    z ∈ xs ∧ ∀ y ∈ xs, z.measure ≤ y.measure ∧ (y.measure ≤ z.measure → z.cost ≤ y.cost) := by
  cases xs with
  | nil => simp [chooseBest] at hz
  | cons x ys =>
    simp only [chooseBest,Option.some.injEq] at hz
    subst z
    obtain ⟨mem,hx,hy⟩ := scan_spec priority x ys
    refine ⟨List.mem_cons.mpr mem,fun y h => ?_⟩
    have le : priority (scan priority x ys) ≤ priority y := by
      rcases List.mem_cons.mp h with rfl|e
      · exact hx
      exact hy y e
    obtain ⟨h1,h2⟩ := Prod.Lex.toLex_le_toLex'.mp le
    exact ⟨h1,fun he => h2 (le_antisymm h1 he)⟩

def selectPlan (xs : List (Result m k d)) (budget : ℕ) (cut : ℚ) :=
  chooseBest (xs.filter fun x => decide (x.cost ≤ budget ∧ x.predict ≤ cut))

theorem no_feasible_plan (xs : List (Result m k d)) (b : ℕ) (cut : ℚ) :
    selectPlan xs b cut = none ↔ ∀ x ∈ xs, ¬(x.cost ≤ b ∧ x.predict ≤ cut) := by
  have h (ys : List (Result m k d)) : chooseBest ys = none ↔ ys = [] := by
    cases ys <;> simp [chooseBest]
  simp [selectPlan,h,List.filter_eq_nil_iff]

theorem select_spec (xs : List (Result m k d)) (b : ℕ) (cut : ℚ) (z : Result m k d)
    (hz : selectPlan xs b cut = some z) :
    z ∈ xs ∧ z.cost ≤ b ∧ z.predict ≤ cut ∧ ∀ y ∈ xs, y.cost ≤ b → y.predict ≤ cut →
      z.measure ≤ y.measure ∧ (y.measure ≤ z.measure → z.cost ≤ y.cost) := by
  unfold selectPlan at hz
  obtain ⟨h,h'⟩ := chooseBest_spec _ _ hz
  simp only [List.mem_filter,decide_eq_true_eq] at h h'
  exact ⟨h.1,h.2.1,h.2.2,fun y hy hc hp => h' y ⟨hy,hc,hp⟩⟩

/-- Return none on an invalid box or empty shortlist. The integer range is
[-(q+1),q+1]. An empty batch selects by predicted score. -/
def planner (g : Grid) (A : Rows m k) (B : Rows n k) (c e : ℚ) (q : ℕ)
    (batch : List (Rows m k)) (ps : List (Pattern m k d)) (budget : ℕ) (cut : ℚ) :=
  if g.Valid then
    selectPlan ((candidates g A B c e ps).map (evaluate A B c e q batch)) budget cut
  else none

theorem planner_spec (g : Grid) (A : Rows m k) (B : Rows n k) (c e : ℚ) (q : ℕ)
    (batch : List (Rows m k)) (ps : List (Pattern m k d)) (b : ℕ) (cut : ℚ) (z : Result m k d)
    (hz : planner g A B c e q batch ps b cut = some z) :
    g.Valid ∧ z.plan ∈ candidates g A B c e ps ∧ z = evaluate A B c e q batch z.plan ∧
    z.cost ≤ b ∧ z.predict ≤ cut ∧ ∀ p ∈ candidates g A B c e ps,
      let y := evaluate A B c e q batch p
      y.cost ≤ b → y.predict ≤ cut →
      z.measure ≤ y.measure ∧ (y.measure ≤ z.measure → z.cost ≤ y.cost) := by
  unfold planner at hz
  split at hz
  · rename_i hg
    obtain ⟨h,hc,hp,hs⟩ := select_spec _ _ _ _ hz
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp h
    exact ⟨hg,hm,rfl,hc,hp,fun r hr => hs _ (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩
  contradiction

end Atlas.Preconditioning.Fold
