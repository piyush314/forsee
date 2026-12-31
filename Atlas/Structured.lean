import Atlas.StructuredSpectrum
import Atlas.StructuredBound

/-! Structured candidates for Algorithm 1. The entry point is proposals.
Inputs store the right operand by column. The index d means d+1 domains.
The spectral head is aligned exactly to the computed rational frame.
The function runStructured passes the resulting patterns directly to planner. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {m n k d : ℕ}

/-- Appending a center can only improve the covering factor. -/
theorem cover_monotone (A : Rows (m+1) k) (τ : ℚ) (d : ℕ) :
    coverFactor A τ (centersOf A τ (d+1)) ≤ coverFactor A τ (centersOf A τ d) := by
  refine sup'_le _ _ fun i _ => ?_
  refine le_sup'_of_le _ (mem_univ i) ?_
  refine le_inf' _ _ fun j _ => ?_
  have h := inf'_le (fun r => profileRatio A τ i (centersOf A τ (d+1) r))
    (mem_univ j.castSucc)
  simpa only [centersOf,materialize_eq,Fin.snoc_castSucc] using h

theorem insertion_lower (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (C : Centers m d)
    (j : Fin (d+1)) : coverFactor A τ C ≤ profileRatio A τ (farthest A τ C) (C j) := by
  refine sup'_le _ _ fun i _ => ?_
  by_cases he : ∃ r, C r = i
  · obtain ⟨r,rfl⟩ := he
    refine (inf'_le (fun l => profileRatio A τ (C r) (C l)) (mem_univ r)).trans ?_
    rw [ratio_self A τ ht]
    exact ratio_ge_one A τ ht _ _
  have h : farKey A τ C (farthest A τ C) ≤ farKey A τ C i := first_min _ _
  rw [farKey,farKey,if_neg he] at h
  split at h
  · have lo : 1 ≤ nearestRatio A τ C i := le_inf' _ _ fun _ _ => ratio_ge_one A τ ht _ _
    linarith
  exact (neg_le_neg_iff.mp h).trans (inf'_le _ (mem_univ j))

theorem centers_separated (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (d : ℕ) :
    ∀ i j, i ≠ j → coverFactor A τ (centersOf A τ d) ≤
      profileRatio A τ (centersOf A τ (d+1) i) (centersOf A τ (d+1) j) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j he
    rw [centersOf,materialize_eq]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.snoc_last,Fin.snoc_castSucc]
    · contradiction
    · exact insertion_lower A τ ht _ _
    · rw [ratio_flip]; exact insertion_lower A τ ht _ _
    · rename_i i j
      cases d with
      | zero => exact (he (congrArg Fin.castSucc (show i = j by omega))).elim
      | succ d => exact (cover_monotone A τ d).trans (ih d (by omega) i j
          (fun e => he (congrArg Fin.castSucc e)))

/-- Gonzalez's factor two in the log metric, stated without logarithms.
The competitor can be any list of d+1 rows, including repetitions. -/
theorem gonzalez_cover (A : Rows (m+1) k) (τ : ℚ) (ht : 0 < τ) (S : Centers m d) :
    coverFactor A τ (centersOf A τ d) ≤ coverFactor A τ S ^ 2 := by
  let C := centersOf A τ (d+1)
  let f := fun i => assign A τ S (C i)
  obtain ⟨i,j,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact (centers_separated A τ ht d i j hne).trans (assigned_diameter A τ ht S _ _ eq)

structure Settings where
  t : ℕ := 1
  bits : ℕ := 8
  bisectSteps : ℕ := 26
  planeSteps : ℕ := 18
  slices : Option (List ℕ) := none
  firstOffset : ℚ := 1/1000
  otherOffsets : List ℚ := [1/10,1]
deriving Repr

def sliceCounts (k : ℕ) (cfg : Settings) :=
  cfg.slices.getD ((List.range (k+2)).filter fun g => decide (1 < g ∧ g ∣ k+1))

def validSettings (m k d : ℕ) (cfg : Settings) :=
  d ≤ m ∧ 1 ≤ cfg.t ∧ cfg.t ≤ k+1 ∧ 2 ≤ cfg.bits ∧
  (∀ x ∈ cfg.firstOffset :: cfg.otherOffsets, 0 < x) ∧
  (∀ g ∈ sliceCounts k cfg, g ∣ k+1)

instance settingsDec (m k d : ℕ) (cfg : Settings) : Decidable (validSettings m k d cfg) := by
  unfold validSettings; infer_instance

def equalLevels (A : Rows m k) (B : Rows n k) (gs : List ℕ) : List (Σ g, Level g) :=
  gs.filterMap fun g => if h : g ∣ k+1 then some ⟨g,sliceCovariance A B g h⟩ else none

def screenCost (A : Rows m k) (B : Rows n k) (U : Rotation k) :=
  let score := coherenceQ A B U
  score.ra + gramWeight A B * score.rb

def headTarget (k : ℕ) := (hadamardQ k).getD (butterflyQ k (k+1))

structure Alignment (k : ℕ) where
  rotation : Rotation k
  target : Rotation k
  objectiveQ : ℚ
  bound27 : Option ℚ

/-- Report the optional numerical bound only after checking both applicability
conditions and the exact rational inequality on this instance. -/
def alignHead (A : Rows m k) (B : Rows n k) (s : SpectrumQ k) (t : ℕ) : Alignment k :=
  let Q := headTarget k
  let U := headRotation s.basis Q t
  let score := screenCost A B U
  let bound := 2*(t:ℚ)/(k+1)*s.headEnergy + 2*s.tailEnergy
  let cert := if s.residualSq = 0 ∧ (hadamardQ k).isSome ∧ score ≤ bound then some bound else none
  ⟨U,Q,score,cert⟩

theorem alignment_certified (A : Rows m k) (B : Rows n k) (s : SpectrumQ k) (t : ℕ) :
    let z := alignHead A B s t
    (∀ i : Fin (k+1), i.val < t → z.rotation.matᵀ *ᵥ qColumn s.basis.mat i = qColumn z.target.mat i) ∧
    (∀ v, z.bound27 = some v → s.residualSq = 0 ∧ (hadamardQ k).isSome ∧
      v = 2*(t:ℚ)/(k+1)*s.headEnergy + 2*s.tailEnergy ∧ z.objectiveQ ≤ v) := by
  refine ⟨head_alignment _ _ _,?_⟩
  intro v hv
  simp only [alignHead] at hv ⊢
  split at hv
  · next h => obtain rfl := Option.some.inj hv; exact ⟨h.1,h.2.1,rfl,h.2.2⟩
  contradiction

/-- The rational bound is guaranteed for every computed frame sent to
a Hadamard target. The report reserves bound27 for an exact eigenframe. -/
theorem head_score_le (A : Rows m k) (B : Rows n k) (t bits fuel : ℕ)
    (s : SpectrumQ k) (hs : spectralData A B t bits fuel = some s)
    (h : (hadamardQ k).isSome) :
    let z := alignHead A B s t
    let b := 2*(t:ℚ)/(k+1)*s.headEnergy + 2*s.tailEnergy
    z.objectiveQ ≤ b ∧ (z.bound27 = some b ↔ s.residualSq = 0) := by
  obtain ⟨Q,hq⟩ := Option.isSome_iff_exists.mp h
  have he : headTarget k = Q := by simp [headTarget,hq]
  have hb : screenCost A B (headRotation s.basis (headTarget k) t) ≤
      2*(t:ℚ)/(k+1)*s.headEnergy + 2*s.tailEnergy := by
    rw [he]
    unfold spectralData at hs
    split at hs
    · contradiction
    obtain rfl := Option.some.inj hs
    exact eq27_computed A B Q t bits fuel hq
  exact ⟨hb,by simp [alignHead,hb,h]⟩

abbrev NamedRotation (k : ℕ) := String × Rotation k

def dictionary (k : ℕ) (a : Option (Alignment k)) (gs : List ℕ) : List (NamedRotation k) :=
  [("identity",Rotation.identity k),("reverse permutation",reverseQ k),
   ("butterfly",butterflyQ k (k+1))] ++
  ((hadamardQ k).map fun u => ("Hadamard",u)).toList ++
  (a.map fun z => ("spectral head",z.rotation)).toList ++
  ((gs.filter fun g => decide (1 < g ∧ g < k+1 ∧ g ∣ k+1)).map fun g =>
    (s!"{g} slices",butterflyQ k ((k+1)/g)))

def blockLoss (A : Rows m k) (B : Rows n k) (u : Fin m → Fin (d+1)) (bits : ℕ)
    (r : Fin (d+1)) (z : NamedRotation k) :=
  let X : Rows m k := fun i l => if u i = r then A i l else 0
  (coherenceQ X B z.2 bits).leading

def localRotation (A : Rows m k) (B : Rows n k) (u : Fin m → Fin (d+1)) (bits : ℕ)
    (rs : List (NamedRotation k)) (r : Fin (d+1)) :=
  scan (blockLoss A B u bits r) ("identity",Rotation.identity k) rs

theorem local_optimal (A : Rows m k) (B : Rows n k) (u : Fin m → Fin (d+1)) (bits : ℕ)
    (rs : List (NamedRotation k)) (r : Fin (d+1)) (z : NamedRotation k) (hz : z ∈ rs) :
    blockLoss A B u bits r (localRotation A B u bits rs r) ≤ blockLoss A B u bits r z :=
  (scan_spec (blockLoss A B u bits r) ("identity",Rotation.identity k) rs).2.2 _ hz

def makePattern (u : Fin m → Fin (d+1)) (U : Fin (d+1) → Rotation k) : Pattern m k d :=
  ⟨u,fun r => (U r).gaugePair⟩

def patternsFor (A : Rows m k) (B : Rows n k) (u : Fin m → Fin (d+1)) (bits : ℕ)
    (rs : List (NamedRotation k)) : List (Pattern m k d) :=
  let shared := rs.map fun z => makePattern (fun _ => 0) (fun r => if r = 0 then z.2 else Rotation.identity k)
  let grouped := rs.map fun z => makePattern u (fun _ => z.2)
  let best := materialize fun r => (localRotation A B u bits rs r).2
  if d = 0 then shared else shared ++ grouped ++ [makePattern u best]

theorem pattern_count (A : Rows m k) (B : Rows n k) (u : Fin m → Fin (d+1)) (bits : ℕ)
    (rs : List (NamedRotation k)) :
    (patternsFor A B u bits rs).length = if d = 0 then rs.length else 2*rs.length+1 := by
  unfold patternsFor
  split <;> simp [two_mul,add_assoc]

theorem pattern_ok (A : Rows m k) (B : Rows n k) (u : Fin m → Fin (d+1)) (bits : ℕ)
    (rs : List (NamedRotation k)) (p : Pattern m k d)
    (hp : p ∈ patternsFor A B u bits rs) (r : Fin (d+1)) : (p.basis r).OK := by
  unfold patternsFor at hp
  split at hp
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    exact Rotation.inverse_ok _
  simp only [List.mem_append,List.mem_map,List.mem_singleton] at hp
  rcases hp with ((⟨_,_,rfl⟩|⟨_,_,rfl⟩)|rfl) <;> exact Rotation.inverse_ok _

structure Proposals (m k d : ℕ) where
  partitionGrid : List (Cluster m k d)
  partition : Cluster m k d
  spectrum : Option (SpectrumQ k)
  alignment : Option (Alignment k)
  hierarchy : List (Σ g, Level g)
  gauges : List (NamedRotation k)
  scores : List (String × Coherence)
  sylvesterScore : Option Coherence
  patterns : List (Pattern (m+1) k d)
  accepted : ∀ p ∈ patterns, ∀ r, (p.basis r).OK
  covered : ∀ r, (rowSet partition.labels r).Nonempty

def proposals (A : Rows (m+1) k) (B : Rows (n+1) k) (d : ℕ) (cfg : Settings := {}) :
    Option (Proposals m k d) :=
  if h : validSettings m k d cfg then
    let qs := cfg.firstOffset :: cfg.otherOffsets
    let best := bestPartition A B d cfg.firstOffset cfg.otherOffsets
    let s := spectralData A B cfg.t cfg.bisectSteps cfg.planeSteps
    let a := s.map fun r => alignHead A B r cfg.t
    let gs := sliceCounts k cfg
    let rs := dictionary k a gs
    let scores := rs.map fun z => (z.1,coherenceQ A B z.2 cfg.bits)
    some ⟨qs.map (partitionAt A B d),best,s,a,equalLevels A B gs,rs,scores,signScore A B cfg.bits,
      patternsFor A B best.labels cfg.bits rs,pattern_ok _ _ _ _ _, by
        obtain ⟨τ,hτ,e⟩ := (best_partition A B d cfg.firstOffset cfg.otherOffsets).1
        unfold best
        rw [e]
        exact all_domains A B d h.1 τ (h.2.2.2.2.1 _ hτ)⟩
  else none

def runStructured (g : Grid) (A : Rows (m+1) k) (B : Rows (n+1) k) (d : ℕ) (cfg : Settings)
    (c e : ℚ) (q : ℕ) (batch : List (Rows (m+1) k)) (budget : ℕ) (cut : ℚ) :=
  (proposals A B d cfg).bind fun s => planner g A B c e q batch s.patterns budget cut

theorem structured_planner (g : Grid) (A : Rows (m+1) k) (B : Rows (n+1) k) (d : ℕ)
    (cfg : Settings) (c e : ℚ) (q : ℕ) (batch : List (Rows (m+1) k)) (budget : ℕ) (cut : ℚ)
    (z : Result (m+1) k d) (h : runStructured g A B d cfg c e q batch budget cut = some z) :
    ∃ s, proposals A B d cfg = some s ∧ g.Valid ∧ z.plan ∈ candidates g A B c e s.patterns ∧
      z.cost ≤ budget ∧ z.predict ≤ cut ∧
      (∀ i j, let r := z.plan.domain i
              (∑ l, scale (left (z.plan.basis r) A) (z.plan.h r) i l *
                unscale (right (z.plan.basis r) B) (z.plan.h r) j l) = ∑ l, A i l * B j l) ∧
      ∀ p ∈ candidates g A B c e s.patterns,
        let y := evaluate A B c e q batch p
        y.cost ≤ budget → y.predict ≤ cut →
        z.measure ≤ y.measure ∧ (y.measure ≤ z.measure → z.cost ≤ y.cost) := by
  obtain ⟨s,hs,hz⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hg,hp,_,hc,ht,hm⟩ := planner_spec _ _ _ _ _ _ _ _ _ _ _ hz
  exact ⟨s,hs,hg,hp,hc,ht,candidates_preserve g hg _ _ _ _ _ _ hp,hm⟩

end Atlas.Preconditioning.Fold.Structured
