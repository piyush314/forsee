import Atlas.HansonWright

/-! Corollary B.2 with the quadratic-form tails discharged on both sides. -/
noncomputable section
namespace Atlas.Preconditioning.HW
open Real MeasureTheory ProbabilityTheory Matrix Finset Atlas.Nuclear
open scoped Matrix
variable {Ω I K J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable [Fintype K] [Fintype J] [Fintype I]

def threshold (W : I → Matrix K J ℝ) (κ L t : ℝ) :=
  let S := fun i => (W i)ᵀ * W i
  (∑ i, trace (S i)) + constant κ * (√((∑ i, energy (S i))*t) + L*t)

def perturb (d : I → K → ℝ) (g : Ω → I → K → ℝ) (w : Ω) :=
  of fun i k => d i k * g w i k

/-- Each family is independent internally. No coupling condition across
the two factors is needed. σ and τ are standard deviations, a and b are
deterministic absolute bounds, e.g. √3 times the respective dither deviations. -/
theorem corollary_B2 [DecidableEq I] [DecidableEq J] (A a : Matrix I K ℝ) (B b : Matrix K J ℝ)
    (σ : I → K → ℝ) (τ : K → J → ℝ) (g : Ω → I → K → ℝ) (f : Ω → K → J → ℝ)
    (κ L R δ : ℝ) (hk : 0 ≤ κ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hδ : 0 < δ) (h1 : δ < 1)
    (hg : ∀ i k, Standardized μ (fun w => g w i k) κ)
    (hf : ∀ k j, Standardized μ (fun w => f w k j) κ)
    (ig : iIndepFun (fun (p : K × I) w => g w p.2 p.1) μ)
    (ih : iIndepFun (fun (p : K × J) w => f w p.1 p.2) μ)
    (hl : ∀ i, let W := weightedRows σ B i
               rayleighLE (Wᵀ * W) L)
    (hr : ∀ j, let W := weightedRows (fun j k => τ k j) Aᵀ j
               rayleighLE (Wᵀ * W) R)
    (ha : ∀ w i k, |σ i k * g w i k| ≤ a i k)
    (hb : ∀ w k j, |τ k j * f w k j| ≤ b k j) :
    let t := log (4/δ)
    let U := threshold (weightedRows σ B) κ L t
    let V := threshold (weightedRows (fun j k => τ k j) Aᵀ) κ R t
    μ.real {w | (√U + √V + √(energy a)*√(energy b))^2 <
      energy ((A+perturb σ g w)*(B+perturb τ f w) - A*B)} ≤ δ :=
  full_certificate μ A a B b (perturb σ g) (perturb τ f) ha hb
    (threshold (weightedRows σ B) κ L) (threshold (weightedRows (fun j k => τ k j) Aᵀ) κ R)
    δ hδ h1 (fun t ht => theorem_B1 μ g σ B κ L t hk hg ig hl hL ht)
    (fun t ht => column_tail μ f τ A κ R t hk hf ih hr hR ht)

end Atlas.Preconditioning.HW
