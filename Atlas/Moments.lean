import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-!
# Product error, Sections 3 and 9 of the preconditioning paper

An expectation is a normalized real linear functional. The product expectation
is iterated, so we use independence *between* operands by construction.
Within each operand only diagonal second moments are needed. This model admits
every finite distribution. It does not construct a continuous probability law.
-/
noncomputable section
open Finset
namespace Atlas.Moments
variable {Ω Ψ I J K L R : Type*}

structure Mean (Ω : Type*) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  one : E (fun _ => 1) = 1

namespace Mean
variable (P : Mean Ω)

/-- A concrete finite weighted expectation. Positivity of weights is unnecessary here. -/
def discrete [Fintype Ω] (w : Ω → ℝ) (hw : ∑ t, w t = 1) : Mean Ω where
  E := { toFun := fun X => ∑ t, w t * X t
         map_add' := by intros; simp [mul_add, sum_add_distrib]
         map_smul' := by intros; simp [mul_sum, mul_left_comm] }
  one := by simpa using hw

@[simp] theorem constE (c : ℝ) : P.E (fun _ => c) = c := by
  have h : (fun _ : Ω => c) = c • (fun _ : Ω => (1:ℝ)) := by funext; simp
  rw [h, map_smul, P.one, smul_eq_mul, mul_one]

theorem addE (x y : Ω → ℝ) :
    P.E (fun w => x w + y w) = P.E x + P.E y := P.E.map_add x y

theorem scaleE (a : ℝ) (x : Ω → ℝ) :
    P.E (fun w => a * x w) = a * P.E x := P.E.map_smul a x

theorem sumE [Fintype I] (x : I → Ω → ℝ) :
    P.E (fun w => ∑ i, x i w) = ∑ i, P.E (x i) := by
  rw [← map_sum]
  congr 1
  funext w
  rw [Finset.sum_apply]

/-- A centered array with variance field v and vanishing off-diagonal covariances. -/
structure Diagonal (X : K → Ω → ℝ) (v : K → ℝ) : Prop where
  mean : ∀ k, P.E (X k) = 0
  var : ∀ k, P.E (fun w => X k w * X k w) = v k
  orth : ∀ k l, k ≠ l → P.E (fun w => X k w * X l w) = 0

variable {P} {X : K → Ω → ℝ} {v : K → ℝ}

theorem Diagonal.shift (h : P.Diagonal X v) (k : K) (a : ℝ) :
    P.E (fun w => (a + X k w)^2) = a^2 + v k := by
  simp_rw [add_sq, sq (X k _)]
  rw [addE, addE, scaleE, h.mean, h.var, constE, mul_zero, add_zero]

variable [Fintype K]

/-- Remove off-diagonal terms in a quadratic form. -/
theorem Diagonal.bilinear (h : P.Diagonal X v) (a b : K → ℝ) :
    P.E (fun w => (∑ k, a k * X k w) * (∑ l, b l * X l w)) =
      ∑ k, (a k * b k) * v k := by
  classical
  simp_rw [sum_mul, mul_sum, mul_mul_mul_comm (a _) (X _ _) (b _) (X _ _)]
  rw [sumE]
  refine sum_congr rfl fun k _ => ?_
  rw [sumE, sum_eq_single k]
  · rw [scaleE, h.var]
  · intro l _ hl
    rw [scaleE, h.orth k l (Ne.symm hl), mul_zero]
  · simp

theorem Diagonal.affine (h : P.Diagonal X v) (a : K → ℝ) (d : ℝ) :
    P.E (fun w => (d + ∑ k, a k * X k w)^2) = d^2 + ∑ k, a k ^ 2 * v k := by
  simp_rw [add_sq, pow_two]
  rw [addE, addE, constE, scaleE, sumE, h.bilinear]
  simp_rw [scaleE, h.mean, mul_zero, sum_const_zero, mul_zero, add_zero]

/-- Theorem 3.2 for a dot product, including the deterministic offset of Theorem 9.4. -/
theorem dot_error {Q : Mean Ψ} {Y : K → Ψ → ℝ} {u : K → ℝ}
    (h : P.Diagonal X v) (g : Q.Diagonal Y u) (a b : K → ℝ) (d : ℝ) :
    P.E (fun w => Q.E (fun t => ((∑ k, (a k + X k w) * (b k + Y k t)) - d)^2)) =
      ((∑ k, a k * b k) - d)^2 +
      ∑ k, (v k * b k ^ 2 + u k * a k ^ 2 + v k * u k) := by
  have step (w : Ω) (t : Ψ) :
      (∑ k, (a k + X k w) * (b k + Y k t)) - d =
       ((∑ k, a k * b k) - d + ∑ k, b k * X k w) +
       ∑ k, (a k + X k w) * Y k t := by
    simp_rw [mul_add, sum_add_distrib, add_mul, sum_add_distrib, mul_comm (X _ w) (b _)]
    ring
  simp_rw [step, g.affine]
  rw [addE, h.affine, sumE, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp_rw [mul_comm _ (u k), scaleE, h.shift]
  ring

/-- Arbitrary deterministic target C. Setting C to the unclipped product gives (41). -/
theorem product_error [Fintype I] [Fintype J] {Q : Mean Ψ}
    (A : I → K → ℝ) (B : K → J → ℝ) (C : I → J → ℝ)
    (X : I → K → Ω → ℝ) (Y : K → J → Ψ → ℝ)
    (vA : I → K → ℝ) (vB : K → J → ℝ)
    (h : ∀ i, P.Diagonal (X i) (vA i))
    (g : ∀ j, Q.Diagonal (fun k => Y k j) (fun k => vB k j)) :
    P.E (fun w => Q.E (fun t => ∑ i, ∑ j,
        ((∑ k, (A i k + X i k w) * (B k j + Y k j t)) - C i j)^2)) =
      (∑ i, ∑ j, ((∑ k, A i k * B k j) - C i j)^2) +
      ∑ i, ∑ j, ∑ k, (vA i k * B k j ^ 2 + vB k j * A i k ^ 2 + vA i k * vB k j) := by
  simp_rw [Q.sumE, P.sumE, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact dot_error (h i) (g j) (A i) (fun k => B k j) (C i j)

/-- Equation (3), in entry order. -/
theorem unclipped [Fintype I] [Fintype J] {Q : Mean Ψ}
    (A : I → K → ℝ) (B : K → J → ℝ)
    (X : I → K → Ω → ℝ) (Y : K → J → Ψ → ℝ)
    (vA : I → K → ℝ) (vB : K → J → ℝ)
    (h : ∀ i, P.Diagonal (X i) (vA i))
    (g : ∀ j, Q.Diagonal (fun k => Y k j) (fun k => vB k j)) :
    P.E (fun w => Q.E (fun t => ∑ i, ∑ j,
        ((∑ k, (A i k + X i k w) * (B k j + Y k j t)) - ∑ k, A i k * B k j)^2)) =
      ∑ i, ∑ j, ∑ k, (vA i k * B k j ^ 2 + vB k j * A i k ^ 2 + vA i k * vB k j) := by
  simpa using product_error A B (fun i j => ∑ k, A i k * B k j) X Y vA vB h g

omit [Fintype K] in
/-- Left/right weights mix entries within each fiber. The variance propagates
with the squared coefficients. The other fiber index remains orthogonal. -/
theorem project [Fintype I] (Z : K → I → Ω → ℝ) (vZ : K → I → ℝ)
    (h : ∀ k, P.Diagonal (Z k) (vZ k))
    (cross : ∀ k l, k ≠ l → ∀ i j, P.E (fun w => Z k i w * Z l j w) = 0)
    (c : I → ℝ) :
    P.Diagonal (fun k w => ∑ i, c i * Z k i w) (fun k => ∑ i, c i ^ 2 * vZ k i) where
  mean k := by simp_rw [sumE, scaleE, (h k).mean, mul_zero, sum_const_zero]
  var k := by simpa [pow_two] using (h k).bilinear c c
  orth k l hkl := by
    simp_rw [sum_mul, mul_sum, mul_mul_mul_comm (c _) (Z _ _ _) (c _) (Z _ _ _),
             sumE, scaleE, cross k l hkl, mul_zero, sum_const_zero]

end Mean
end Atlas.Moments
