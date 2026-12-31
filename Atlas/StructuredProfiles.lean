import Atlas.FoldPipeline

/-! Profile screening in Algorithm 1. We compare exp(distance) in log-profile
space, so every comparison is rational. A centre owns its index even if it
has an identical profile to an earlier centre. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset
variable {m n k d : ℕ}

def materialize {X : Type} (f : Fin m → X) : Fin m → X :=
  let v := Vector.ofFn f
  fun i => v[i]

theorem materialize_eq {X : Type} (f : Fin m → X) : materialize f = f := by
  funext i
  simp [materialize]

def firstMin {C : Type} [LinearOrder C] (f : Fin (m+1) → C) :=
  scan f 0 (List.finRange (m+1))

theorem first_min {C : Type} [LinearOrder C] (f : Fin (m+1) → C) (i : Fin (m+1)) :
    f (firstMin f) ≤ f i := (scan_spec f 0 (List.finRange (m+1))).2.2 i (List.mem_finRange i)

def profileRatio (A : Rows m k) (τ : ℚ) (i j : Fin m) :=
  univ.sup' univ_nonempty fun l =>
    max ((|A i l|+τ)/(|A j l|+τ)) ((|A j l|+τ)/(|A i l|+τ))

theorem ratio_ge_one (A : Rows m k) (τ : ℚ) (ht : 0 < τ) (i j : Fin m) :
    1 ≤ profileRatio A τ i j := by
  refine le_sup'_of_le _ (mem_univ 0) ?_
  rcases le_total (|A i 0|+τ) (|A j 0|+τ) with h|h
  · exact le_max_of_le_right ((one_le_div (by positivity)).mpr h)
  exact le_max_of_le_left ((one_le_div (by positivity)).mpr h)

theorem ratio_self (A : Rows m k) (τ : ℚ) (ht : 0 < τ) (i : Fin m) :
    profileRatio A τ i i = 1 := by
  apply le_antisymm _ (ratio_ge_one A τ ht _ _)
  refine sup'_le _ _ (fun j _ => ?_)
  rw [div_self (by positivity),max_self]

theorem ratio_triangle (A : Rows m k) (τ : ℚ) (ht : 0 < τ) (i j r : Fin m) :
    profileRatio A τ i r ≤ profileRatio A τ i j * profileRatio A τ j r := by
  let a := fun i l => |A i l|+τ
  have pos (i l) : 0 < a i l := by unfold a; positivity
  have le (u v l) : a u l/a v l ≤ profileRatio A τ u v ∧ a v l/a u l ≤ profileRatio A τ u v :=
    max_le_iff.mp (le_sup' (fun s => max (a u s/a v s) (a v s/a u s)) (mem_univ l))
  refine sup'_le _ _ (fun l _ => max_le ?_ ?_)
  · have h := mul_le_mul (le i j l).1 (le j r l).1 (div_nonneg (pos _ _).le (pos _ _).le)
      (zero_le_one.trans (ratio_ge_one A τ ht _ _))
    rwa [div_mul_div_cancel₀ (pos j l).ne'] at h
  · have h := mul_le_mul (le i j l).2 (le j r l).2 (div_nonneg (pos _ _).le (pos _ _).le)
      (zero_le_one.trans (ratio_ge_one A τ ht _ _))
    rwa [mul_comm (a j l / a i l),div_mul_div_cancel₀ (pos j l).ne'] at h

abbrev Centers (m d : ℕ) := Fin (d+1) → Fin (m+1)

def nearestRatio (A : Rows (m+1) k) (τ : ℚ) (C : Centers m d) (i : Fin (m+1)) :=
  univ.inf' univ_nonempty fun j => profileRatio A τ i (C j)

def farKey (A : Rows (m+1) k) (τ : ℚ) (C : Centers m d) (i : Fin (m+1)) :=
  if ∃ j, C j = i then 0 else -nearestRatio A τ C i

def farthest (A : Rows (m+1) k) (τ : ℚ) (C : Centers m d) :=
  firstMin (farKey A τ C)

theorem farthest_new (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (C : Centers m d)
    (hd : d < m) : ¬∃ j, C j = farthest A τ C := by
  have hn : ¬ Function.Surjective C := by
    intro hs
    have h := Fintype.card_le_of_surjective C hs
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have h : farKey A τ C (farthest A τ C) ≤ farKey A τ C i := first_min _ _
  intro he
  have lo : 1 ≤ nearestRatio A τ C i :=
    le_inf' _ _ fun _ _ => ratio_ge_one A τ ht _ _
  rw [farKey,if_pos he,farKey,if_neg hi] at h
  linarith

theorem farthest_max (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (C : Centers m d)
    (hd : d < m) (i : Fin (m+1)) :
    nearestRatio A τ C i ≤ nearestRatio A τ C (farthest A τ C) := by
  by_cases hi : ∃ j, C j = i
  · obtain ⟨j,rfl⟩ := hi
    refine (inf'_le (fun r => profileRatio A τ (C j) (C r)) (mem_univ j)).trans ?_
    rw [ratio_self A τ ht]
    exact le_inf' _ _ (fun _ _ => ratio_ge_one A τ ht _ _)
  have h : farKey A τ C (farthest A τ C) ≤ farKey A τ C i := first_min _ _
  rw [farKey,if_neg (farthest_new A τ ht C hd),farKey,if_neg hi] at h
  exact neg_le_neg_iff.mp h

def centersOf (A : Rows (m+1) k) (τ : ℚ) : (d : ℕ) → Centers m d
  | 0 => fun _ => 0
  | d+1 =>
    let C := centersOf A τ d
    materialize (Fin.snoc (α := fun _ => Fin (m+1)) C (farthest A τ C))

theorem centers_injective (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (d : ℕ) (hd : d ≤ m) :
    Function.Injective (centersOf A τ d) := by
  induction d with
  | zero => intro i j _; omega
  | succ d ih =>
    have h := farthest_new A τ ht (centersOf A τ d) hd
    rw [centersOf,materialize_eq]
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.snoc_last,Fin.snoc_castSucc]
    · exact fun _ => trivial
    · exact fun he => (h ⟨_,he.symm⟩).elim
    · exact fun he => (h ⟨_,he⟩).elim
    exact fun he => congrArg Fin.castSucc (ih (by omega) he)

def ownKey (A : Rows (m+1) k) (τ : ℚ) (C : Centers m d) (i : Fin (m+1)) (j : Fin (d+1)) :=
  if C j = i then 0 else profileRatio A τ i (C j)

def assign (A : Rows (m+1) k) (τ : ℚ) (C : Centers m d) :=
  materialize fun i => firstMin (ownKey A τ C i)

theorem owns_center (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (C : Centers m d)
    (hc : Function.Injective C) (j : Fin (d+1)) : assign A τ C (C j) = j := by
  simp only [assign,materialize_eq]
  apply hc
  have h := first_min (ownKey A τ C (C j)) j
  by_contra he
  rw [ownKey,if_neg he,ownKey,if_pos rfl] at h
  exact not_lt_of_ge h (zero_lt_one.trans_le (ratio_ge_one A τ ht _ _))

theorem assign_nearest (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (C : Centers m d)
    (i : Fin (m+1)) :
    profileRatio A τ i (C (assign A τ C i)) = nearestRatio A τ C i := by
  refine le_antisymm (le_inf' _ _ fun j _ => ?_)
    (inf'_le (fun r => profileRatio A τ i (C r)) (mem_univ _))
  by_cases he : C (assign A τ C i) = i
  · rw [he,ratio_self A τ ht]
    exact ratio_ge_one A τ ht _ _
  have h : ownKey A τ C i (assign A τ C i) ≤ ownKey A τ C i j := by
    rw [assign,materialize_eq];exact first_min _ _
  rw [ownKey,if_neg he,ownKey] at h
  split at h
  · exact h.trans (zero_le_one.trans (ratio_ge_one A τ ht _ _))
  exact h

def coverFactor (A : Rows (m+1) k) (τ : ℚ) (C : Centers m d) :=
  univ.sup' univ_nonempty (nearestRatio A τ C)

theorem ratio_flip (A : Rows m k) (τ : ℚ) (i j : Fin m) :
    profileRatio A τ i j = profileRatio A τ j i := by
  unfold profileRatio
  congr 1
  funext l
  exact max_comm _ _

theorem assigned_diameter (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (C : Centers m d)
    (i j : Fin (m+1)) (he : assign A τ C i = assign A τ C j) :
    profileRatio A τ i j ≤ coverFactor A τ C ^ 2 := by
  refine (ratio_triangle A τ ht i (C (assign A τ C i)) j).trans ?_
  rw [ratio_flip A τ _ j,assign_nearest A τ ht,he,assign_nearest A τ ht,sq]
  have h (l : Fin (m+1)) : nearestRatio A τ C l ≤ coverFactor A τ C :=
    le_sup' (nearestRatio A τ C) (mem_univ l)
  have lo : 0 ≤ nearestRatio A τ C j :=
    le_inf' _ _ fun _ _ => zero_le_one.trans (ratio_ge_one A τ ht _ _)
  exact mul_le_mul (h _) (h _) lo (lo.trans (h _))

/-- Columnwise raw and regularized factors and exp(log-diameter). -/
structure SpreadStat where
  raw : Option ℚ
  smooth : ℚ
  diameterFactor : ℚ
deriving Repr

def columnSpread (A : Rows m k) (τ : ℚ) (s : Finset (Fin m)) (l : Fin (k+1)) :=
  if h : s.Nonempty then
    let z (i) := |A i l|
    let high := s.sup' h z
    let low := s.inf' h z
    let e := ∑ i ∈ s, z i^2
    let r := ∑ i ∈ s, (z i+τ)^2
    SpreadStat.mk (if e = 0 then none else some (s.card*high^2/e))
      (s.card*(high+τ)^2/r) ((high+τ)/(low+τ))
  else ⟨none,0,0⟩

theorem column_spread_bound (A : Rows m k) (τ : ℚ) (ht : 0 < τ)
    (s : Finset (Fin m)) (l : Fin (k+1)) :
    (columnSpread A τ s l).smooth ≤ (columnSpread A τ s l).diameterFactor^2 := by
  unfold columnSpread
  split
  · next h =>
    let z (i) := |A i l|
    let a := s.inf' h z
    let b := s.sup' h z
    have pa : 0 < a+τ := add_pos_of_nonneg_of_pos (le_inf' h _ fun i _ => abs_nonneg _) ht
    have p : 0 < ∑ i ∈ s, (z i+τ)^2 := sum_pos (fun i _ => by unfold z;positivity) h
    change s.card * (b+τ)^2 / (∑ i ∈ s, (z i+τ)^2) ≤ ((b+τ)/(a+τ))^2
    rw [div_pow,div_le_div_iff₀ p (sq_pos_of_pos pa)]
    have hle : (s.card:ℚ) * (a+τ)^2 ≤ ∑ i ∈ s, (z i+τ)^2 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi =>
        pow_le_pow_left₀ pa.le (add_le_add (inf'_le z hi) (le_refl τ)) 2
    exact (le_of_eq (by ring : (s.card:ℚ)*(b+τ)^2*(a+τ)^2 = (b+τ)^2*(s.card*(a+τ)^2))).trans
      (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  · simp

def rowSet (u : Fin m → Fin (d+1)) (r : Fin (d+1)) := univ.filter fun i => u i = r

def sharedCost (A : Rows m k) (B : Rows n k) (u : Fin m → Fin (d+1)) :=
  ∑ r,
    let s := rowSet u r
    if h : s.Nonempty then
      (s.card:ℚ) * ∑ l, s.sup' h (fun i => A i l ^ 2) * ∑ j, B j l ^ 2
    else 0

structure Cluster (m k d : ℕ) where
  offset : ℚ
  centers : Centers m d
  labels : Fin (m+1) → Fin (d+1)
  radiusFactor : ℚ
  spread : Fin (d+1) → Fin (k+1) → SpreadStat
  priceQ : ℚ

def partitionAt (A : Rows (m+1) k) (B : Rows n k) (d : ℕ) (τ : ℚ) : Cluster m k d :=
  let C := centersOf A τ d
  let u := assign A τ C
  ⟨τ,C,u,coverFactor A τ C,fun r => columnSpread A τ (rowSet u r),sharedCost A B u⟩

theorem all_domains (A : Rows (m+1) k) (B : Rows n k) (d : ℕ) (hd : d ≤ m) (τ : ℚ)
    (ht : 0 < τ) (r : Fin (d+1)) : (rowSet (partitionAt A B d τ).labels r).Nonempty :=
  ⟨_,mem_filter.mpr ⟨mem_univ _,owns_center A τ ht _ (centers_injective A τ ht d hd) r⟩⟩

def bestPartition (A : Rows (m+1) k) (B : Rows n k) (d : ℕ) (τ : ℚ) (xs : List ℚ) :=
  scan Cluster.priceQ (partitionAt A B d τ) (xs.map (partitionAt A B d))

theorem best_partition (A : Rows (m+1) k) (B : Rows n k) (d : ℕ) (τ : ℚ) (xs : List ℚ) :
    let p := bestPartition A B d τ xs
    (∃ t ∈ τ::xs, p = partitionAt A B d t) ∧
    ∀ t ∈ τ::xs, p.priceQ ≤ (partitionAt A B d t).priceQ := by
  obtain ⟨h,hb,hs⟩ := scan_spec Cluster.priceQ (partitionAt A B d τ) (xs.map (partitionAt A B d))
  constructor
  · rcases h with h|h
    · exact ⟨τ,List.mem_cons_self,h⟩
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    exact ⟨t,List.mem_cons_of_mem _ ht,eq.symm⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · exact hb
    exact hs _ (List.mem_map.mpr ⟨_,e,rfl⟩)

end Atlas.Preconditioning.Fold.Structured
