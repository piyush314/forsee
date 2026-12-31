import Atlas.JacobiSolve
import Atlas.Structured

/-! Tolerance-based execution of the existing candidate generator and planner.
Keep the original handling of zero energy, which omits the spectral option. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {k m n d : ℕ}

def tunedSettings (A : Rows m k) (B : Rows n k) (ε : ℚ) (cfg : Settings := {}) : Settings :=
  let M := storeMatrix (gramQ A B)
  {cfg with bisectSteps := precisionBudget M ε, planeSteps := usedPlanes M ε}

theorem tuning_valid (A : Rows m k) (B : Rows n k) (ε : ℚ) (cfg : Settings)
    (d : ℕ) : validSettings m k d (tunedSettings A B ε cfg) ↔ validSettings m k d cfg :=
  Iff.rfl

theorem tuned_spectrum (A : Rows m k) (B : Rows n k) {ε : ℚ} (he : 0 < ε) (cfg : Settings) :
    let C := tunedSettings A B ε cfg
    spectralData A B C.t C.bisectSteps C.planeSteps =
    if power A = 0 ∨ power B = 0 then none else solveTolerance (gramQ A B) cfg.t ε := by
  simp only [spectralData,solveTolerance,tunedSettings,storeMatrix_eq,
    if_pos (And.intro he (gram_symmetric A B))]

def proposalsAt (A : Rows (m+1) k) (B : Rows (n+1) k) (d : ℕ) (ε : ℚ)
    (cfg : Settings := {}) : Option (Proposals m k d) :=
  if 0 < ε then proposals A B d (tunedSettings A B ε cfg) else none

theorem proposals_at_spec (A : Rows (m+1) k) (B : Rows (n+1) k) (d : ℕ) (ε : ℚ)
    (cfg : Settings) (s : Proposals m k d) (hs : proposalsAt A B d ε cfg = some s) :
    0 < ε ∧ validSettings m k d cfg ∧
    (s.spectrum.isSome ↔ power A ≠ 0 ∧ power B ≠ 0) ∧
    ∀ q, s.spectrum = some q → q.accurate (gramQ A B) ε := by
  unfold proposalsAt at hs
  split at hs
  · next he =>
    unfold proposals at hs
    split at hs
    · next h =>
      obtain rfl := Option.some.inj hs
      refine ⟨he,h,?_⟩
      let C := tunedSettings A B ε cfg
      let a := spectralData A B C.t C.bisectSteps C.planeSteps
      change (a.isSome ↔ _) ∧ ∀ q, a = some q → _
      unfold a C
      rw [tuned_spectrum A B he cfg]
      split
      · next hp => simp [show ¬ (power A ≠ 0 ∧ power B ≠ 0)
            from fun z => hp.elim z.1 z.2]
      · next hp =>
        exact ⟨iff_of_true ((solve_domain _ _ _).mpr ⟨he,gram_symmetric _ _⟩) (not_or.mp hp),
          fun _ hq => (solve_tolerance_spec _ _ _ _ hq).2.2⟩
    contradiction
  contradiction

def runStructuredAt (g : Grid) (A : Rows (m+1) k) (B : Rows (n+1) k)
    (d : ℕ) (ε : ℚ) (cfg : Settings)
    (c e : ℚ) (q : ℕ) (batch : List (Rows (m+1) k)) (budget : ℕ) (cut : ℚ) :=
  if 0 < ε then runStructured g A B d (tunedSettings A B ε cfg) c e q batch budget cut
  else none

theorem tuned_planner (g : Grid) (A : Rows (m+1) k) (B : Rows (n+1) k)
    (d : ℕ) (ε : ℚ) (cfg : Settings)
    (c e : ℚ) (q : ℕ) (batch : List (Rows (m+1) k)) (budget : ℕ) (cut : ℚ)
    (z : Result (m+1) k d) (h : runStructuredAt g A B d ε cfg c e q batch budget cut = some z) :
    ∃ s, proposalsAt A B d ε cfg = some s ∧
      (∀ r, s.spectrum = some r → r.accurate (gramQ A B) ε) ∧
      g.Valid ∧ z.plan ∈ candidates g A B c e s.patterns ∧
      z.cost ≤ budget ∧ z.predict ≤ cut ∧
      (∀ i j, let r := z.plan.domain i
              (∑ l, scale (left (z.plan.basis r) A) (z.plan.h r) i l *
                unscale (right (z.plan.basis r) B) (z.plan.h r) j l) = ∑ l, A i l * B j l) ∧
      ∀ p ∈ candidates g A B c e s.patterns,
        let y := evaluate A B c e q batch p
        y.cost ≤ budget → y.predict ≤ cut →
        z.measure ≤ y.measure ∧ (y.measure ≤ z.measure → z.cost ≤ y.cost) := by
  unfold runStructuredAt at h
  split at h
  · next he =>
    obtain ⟨s,hs,hz⟩ := structured_planner _ _ _ _ _ _ _ _ _ _ _ _ h
    have h' : proposalsAt A B d ε cfg = some s := by rwa [proposalsAt,if_pos he]
    exact ⟨s,h',(proposals_at_spec _ _ _ _ _ _ h').2.2.2,hz⟩
  contradiction

end Atlas.Preconditioning.Fold.Structured
