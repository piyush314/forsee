import Atlas.JacobiBudget

/-! Joint convergence along the directed set of precision and rotation
budgets. This is stronger than convergence along any prescribed schedule
with both budgets tending to infinity. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix Filter Topology
open scoped Matrix
variable {k : ℕ}

theorem spectral_converges (M : SquareQ k) (hm : Mᵀ = M) (t : ℕ) :
    Tendsto (fun p : ℕ × ℕ => (spectralRun M t p.1 p.2).residualSq) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨q,hq,he⟩ := exists_rat_btwn (lt_min hε zero_lt_one)
  obtain ⟨he,hq'⟩ := lt_min_iff.mp he
  have h : 0 < q := Rat.cast_pos.mp hq
  refine ⟨(precisionBudget M q,rotationBudget M q), fun p hp => ?_⟩
  have hu := spectral_accuracy M hm t h hp.1 hp.2
  have hl : 0 ≤ (spectralRun M t p.1 p.2).residualSq := off_nonnegative _
  have ha : (q^2:ℚ) < q := by exact_mod_cast (show (q:ℝ)^2 < q by nlinarith)
  rw [Rat.dist_eq,Rat.cast_zero,sub_zero,abs_of_nonneg (Rat.cast_nonneg.mpr hl)]
  exact lt_trans (Rat.cast_lt.mpr (hu.trans_lt ha)) he

theorem ordered_converges (M : SquareQ k) (hm : Mᵀ = M) (t : ℕ) (i : Fin (k+1)) :
    Tendsto (fun p : ℕ × ℕ => ((spectralRun M t p.1 p.2).diagonal i : ℝ))
      atTop (𝓝 (ranked (cast_hermitian M hm) i)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨q,hq,he⟩ := exists_rat_btwn hε
  have h : 0 < q := Rat.cast_pos.mp hq
  refine ⟨(precisionBudget M q,rotationBudget M q), fun p hp => ?_⟩
  rw [dist_comm,Real.dist_eq]
  exact (eigenvalue_accuracy M hm t h hp.1 hp.2 i).trans_lt he

theorem pair_schedule {T : Type} [TopologicalSpace T] {u : ℕ × ℕ → T} {x : T}
    (h : Tendsto u atTop (𝓝 x))
    (b f : ℕ → ℕ) (hb : Tendsto b atTop atTop) (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ => u (b n,f n)) atTop (𝓝 x) := by
  have hp : Tendsto (fun n => (b n,f n)) atTop atTop := by
    rw [tendsto_atTop]
    intro p
    exact (tendsto_atTop.mp hb p.1).and (tendsto_atTop.mp hf p.2)
  exact h.comp hp

theorem spectral_schedule (M : SquareQ k) (hm : Mᵀ = M) (t : ℕ)
    (b f : ℕ → ℕ) (hb : Tendsto b atTop atTop) (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ => (spectralRun M t (b n) (f n)).residualSq) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n : ℕ => ((spectralRun M t (b n) (f n)).diagonal i : ℝ))
      atTop (𝓝 (ranked (cast_hermitian M hm) i)) := by
  exact ⟨pair_schedule (spectral_converges M hm t) b f hb hf,
    fun i => pair_schedule (ordered_converges M hm t i) b f hb hf⟩

end Atlas.Preconditioning.Fold.Structured
