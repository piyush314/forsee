import Atlas.Moments

/-! Corollary 3.3 in the preconditioning paper. The weights are rectangular.
We take each weighted row of A and each weighted column of B before multiplying.
The output norm is the sum over the new row and column indices. -/
noncomputable section
open Finset
namespace Atlas.Moments.Mean
variable {I J K L R Ω Ψ : Type*} [Fintype K] [Fintype I] [Fintype J]
  [Fintype L] [Fintype R] {P : Mean Ω} {Q : Mean Ψ}

/-- Equation (4), summing over the weighted output coordinates before k.
X and Y are both indexed by contraction coordinate first. -/
theorem weighted (A : I → K → ℝ) (B : K → J → ℝ) (U : L → I → ℝ) (V : J → R → ℝ)
    (X : K → I → Ω → ℝ) (Y : K → J → Ψ → ℝ)
    (v : K → I → ℝ) (u : K → J → ℝ)
    (h : ∀ k, P.Diagonal (X k) (v k)) (g : ∀ k, Q.Diagonal (Y k) (u k))
    (hx : ∀ k l, k ≠ l → ∀ i j, P.E (fun w => X k i w * X l j w) = 0)
    (hy : ∀ k l, k ≠ l → ∀ i j, Q.E (fun t => Y k i t * Y l j t) = 0) :
    let a := fun l k => ∑ i, U l i * A i k
    let b := fun k r => ∑ j, V j r * B k j
    let va := fun l k => ∑ i, U l i ^ 2 * v k i
    let vb := fun k r => ∑ j, V j r ^ 2 * u k j
    P.E (fun w => Q.E (fun t => ∑ l, ∑ r,
      ((∑ k, (∑ i, U l i * (A i k + X k i w)) *
              (∑ j, V j r * (B k j + Y k j t))) - ∑ k, a l k * b k r)^2)) =
      ∑ l, ∑ r, ∑ k, (va l k * b k r ^ 2 + vb k r * a l k ^ 2 + va l k * vb k r) := by
  intro a b va vb
  have e := unclipped a b
    (fun l k w => ∑ i, U l i * X k i w) (fun k r t => ∑ j, V j r * Y k j t)
    va vb (fun l => project X v h hx (U l))
    (fun r => project Y u g hy (fun j => V j r))
  simp only [mul_add, sum_add_distrib] at *
  exact e

end Atlas.Moments.Mean
