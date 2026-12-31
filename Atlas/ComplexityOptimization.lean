import Atlas.ComplexityCosts
import Atlas.ComplexityBalanced

/-! From an optimizer that prints one group to a decision procedure.
The hypothesis applies only to valid inputs with an even number of items. -/
namespace Atlas.Preconditioning
open Atlas.Discrepancy.BitModel

theorem solve_score_fast (solve : List ℕ → List ℕ) (hf : Fast solve) :
    Fast (fun xs => sliceScore xs (solve xs)) := by
  have a := hf.sumOf
  have b := (Fast.prim .sum).sub a
  simp only [sliceScore,sq]
  exact (Fast.fixed 2).mul ((a.mul a).add (b.mul b))

theorem balanced_solver_implication (src : Complete partitionLang)
    (solve : List ℕ → List ℕ) (hf : Fast solve)
    (hs : ∀ xs, validItems xs = true → 2 ∣ xs.length →
      (solve xs).Sublist xs ∧ 2*(solve xs).length = xs.length ∧
      ∀ ys : List ℕ, ys.Sublist xs → 2*ys.length = xs.length →
        sliceScore xs (solve xs) ≤ sliceScore xs ys)
    {A : Type} [Wire A] (M : A → Prop) (hm : InNP M) : DecidesInP M := by
  let opt := fun xs => sliceScore xs (solve xs)
  have ho (xs : List ℕ) (h : validItems xs = true) (he : 2 ∣ xs.length) :
      IsLeast {v | ∃ ys : List ℕ, ys.Sublist xs ∧ 2*ys.length = xs.length ∧ sliceScore xs ys = v}
        (opt xs) := by
    obtain ⟨h₁,h₂,h₃⟩ := hs xs h he
    exact ⟨⟨solve xs,h₁,h₂,rfl⟩,fun _ ⟨ys,hy,hl,heq⟩ => (h₃ ys hy hl).trans_eq heq⟩
  have hd : DecidesInP (fun xs => validItems xs = true ∧ opt xs ≤ xs.sum^2) := by
    have s : Fast (fun xs : List ℕ => xs.sum) := .prim .sum
    exact ⟨_,validItems_fast.both ((solve_score_fast solve hf).compare (s.mul s)),
      fun xs => by simp [opt,sq]⟩
  exact Hard.collapse (exact_slice_hard src opt ho) hd M hm

end Atlas.Preconditioning
