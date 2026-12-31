import Atlas.FoldObjective

/-! Exact rational grid search for the bounded fold problem. The search is
exponential in the contraction dimension. The approximation bound is uniform
over the real feasible box, for leading and full scores alike. -/
namespace Atlas.Preconditioning.Fold
open Finset
variable {m n k : ℕ}

/-- Enumerate all index tuples. The length is (n+1)^k. -/
def enumerate (n : ℕ) : (k : ℕ) → List (Fin k → Fin (n+1))
  | 0 => [Fin.elim0]
  | k+1 => (List.finRange (n+1)).flatMap fun i =>
      (enumerate n k).map fun z => Fin.cons (α := fun _ => Fin (n+1)) i z

theorem enumerate_all (z : Fin k → Fin (n+1)) : z ∈ enumerate n k := by
  induction k with
  | zero =>
    have hz : z = Fin.elim0 := by funext i; exact Fin.elim0 i
    exact List.mem_singleton.mpr hz
  | succ k ih =>
    rw [enumerate]
    exact List.mem_flatMap.mpr ⟨z 0,List.mem_finRange _,List.mem_map.mpr
      ⟨Fin.tail z, ih _,Fin.cons_self_tail z⟩⟩

theorem enumerate_count (n k : ℕ) : (enumerate n k).length = (n+1)^k := by
  induction k with
  | zero => simp [enumerate]
  | succ k ih =>
    have count (l : List (Fin (n+1))) :
        (l.flatMap fun i => (enumerate n k).map
          (fun z => Fin.cons (α := fun _ => Fin (n+1)) i z)).length = l.length * (n+1)^k := by
      induction l with
      | nil => simp
      | cons x xs h => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,h,
          List.length_cons];ring
    rw [enumerate,count,List.length_finRange,pow_succ,mul_comm]

/-- Leftmost minimum, retaining the incumbent at equal loss. -/
def scan {T C : Type*} [LinearOrder C] (cost : T → C) (x : T) : List T → T
  | [] => x
  | y::ys => scan cost (if cost y < cost x then y else x) ys

theorem scan_spec {T C : Type*} [LinearOrder C] (cost : T → C) (x : T) (xs : List T) :
    let y := scan cost x xs
    (y = x ∨ y ∈ xs) ∧ cost y ≤ cost x ∧ ∀ z ∈ xs, cost y ≤ cost z := by
  induction xs generalizing x with
  | nil => simp [scan]
  | cons a xs ih =>
    simp only [scan,List.mem_cons]
    split
    · rename_i h
      obtain ⟨e,le,other⟩ := ih a
      refine ⟨by tauto,le.trans h.le,?_⟩
      rintro z (rfl|hz)
      · exact le
      exact other z hz
    · rename_i h
      obtain ⟨e,le,other⟩ := ih x
      refine ⟨by tauto,le,?_⟩
      rintro z (rfl|hz)
      · exact le.trans (le_of_not_gt h)
      exact other z hz

/-- Grid parameters. The endpoint is clipped to hi. The inputs are checked
using rational arithmetic before a certified query is accepted. -/
structure Grid where
  lo : ℚ
  hi : ℚ
  ratio : ℚ
  steps : ℕ
deriving Repr

def Grid.Valid (g : Grid) : Prop :=
  0 < g.lo ∧ g.lo ≤ g.hi ∧ 1 ≤ g.ratio ∧ g.hi ≤ g.lo*g.ratio^g.steps

instance validDecidable (g : Grid) : Decidable g.Valid := by unfold Grid.Valid;infer_instance

def Grid.atIndex (g : Grid) (i : Fin (g.steps+1)) : ℚ :=
  min g.hi (g.lo * g.ratio^i.val)

def Grid.vector (g : Grid) (z : Fin k → Fin (g.steps+1)) := fun i => g.atIndex (z i)

theorem index_feasible (g : Grid) (hv : g.Valid) (i : Fin (g.steps+1)) :
    g.lo ≤ g.atIndex i ∧ g.atIndex i ≤ g.hi := by
  exact ⟨le_min hv.2.1 (le_mul_of_one_le_right hv.1.le (one_le_pow₀ hv.2.2.1)),min_le_left _ _⟩

theorem lower_index (a ρ x : ℝ) (ha : 0 ≤ a) (hρ : 1 ≤ ρ) (lo : a ≤ x) (n : ℕ)
    (hi : x ≤ a*ρ^n) : ∃ i : Fin (n+1), a*ρ^i.val ≤ x ∧ x ≤ ρ*(a*ρ^i.val) := by
  induction n with
    | zero =>
      refine ⟨0,by simpa using lo,?_⟩
      simp only [Fin.val_zero,pow_zero,mul_one] at *
      exact hi.trans (le_mul_of_one_le_left ha hρ)
    | succ n ih =>
      by_cases hx : x ≤ a*ρ^n
      · obtain ⟨i,h1,h2⟩ := ih hx
        exact ⟨i.castSucc,h1,h2⟩
      refine ⟨⟨n,by omega⟩,(not_le.mp hx).le,?_⟩
      exact hi.trans_eq (by rw [pow_succ]; dsimp; ring)

theorem cover (g : Grid) (hv : g.Valid) (x : ℝ) (lo : g.lo ≤ x) (hi : x ≤ g.hi) :
    ∃ i : Fin (g.steps+1), 0 < (g.atIndex i:ℝ) ∧ (g.atIndex i:ℝ) ≤ x ∧
      x ≤ (g.ratio:ℝ)*(g.atIndex i:ℝ) := by
  have hp : 0 < (g.lo:ℝ) := Rat.cast_pos.mpr hv.1
  have hr : 1 ≤ (g.ratio:ℝ) := by exact_mod_cast hv.2.2.1
  have e : (g.hi:ℝ) ≤ (g.lo:ℝ)*g.ratio^g.steps := by exact_mod_cast hv.2.2.2
  obtain ⟨i,hl,hu⟩ := lower_index g.lo g.ratio x hp.le hr lo g.steps (hi.trans e)
  have hf : g.lo * g.ratio ^ i.val ≤ g.hi := by exact_mod_cast hl.trans hi
  refine ⟨i,hp.trans_le (Rat.cast_mono (index_feasible g hv i).1),?_⟩
  rw [Grid.atIndex,min_eq_right hf,Rat.cast_mul,Rat.cast_pow]
  exact ⟨hl,hu⟩

variable {I J : Type*} [Fintype I] [Fintype J]
def solve (g : Grid) (A : I → Fin (k+1) → ℚ) (B : J → Fin (k+1) → ℚ) (c e : ℚ) :=
  let score := fun z => objective A B c e (g.vector z)
  g.vector (scan score (fun _ => 0) (enumerate g.steps (k+1)))

theorem solve_feasible (g : Grid) (hv : g.Valid) (A : I → Fin (k+1) → ℚ)
    (B : J → Fin (k+1) → ℚ) (c e : ℚ) (i : Fin (k+1)) :
    g.lo ≤ solve g A B c e i ∧ solve g A B c e i ≤ g.hi := index_feasible g hv _

theorem solve_optimal (g : Grid) (A : I → Fin (k+1) → ℚ)
    (B : J → Fin (k+1) → ℚ) (c e : ℚ) (z : Fin (k+1) → Fin (g.steps+1)) :
    objective A B c e (solve g A B c e) ≤ objective A B c e (g.vector z) :=
  (scan_spec (fun t => objective A B c e (g.vector t)) (fun _ => 0)
    (enumerate g.steps (k+1))).2.2 z (enumerate_all z)

theorem solve_global (g : Grid) (hv : g.Valid) (A : I → Fin (k+1) → ℚ)
    (B : J → Fin (k+1) → ℚ) (c e : ℚ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (x : Fin (k+1) → ℝ) (hx : ∀ i, g.lo ≤ x i ∧ x i ≤ g.hi) :
    (↑(objective A B c e (solve g A B c e)) : ℝ) ≤
      (g.ratio:ℝ)^2 * objective (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) (c:ℝ) (e:ℝ) x := by
  choose z hz using fun i => cover g hv (x i) (hx i).1 (hx i).2
  apply (Rat.cast_mono (solve_optimal g A B c e z)).trans
  rw [cast_objective]
  exact fold_factor (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) (c:ℝ) (e:ℝ) (g.ratio:ℝ) (Rat.cast_nonneg.mpr hc) (Rat.cast_nonneg.mpr he)
    (by exact_mod_cast hv.2.2.1) _ _ hz

end Atlas.Preconditioning.Fold
