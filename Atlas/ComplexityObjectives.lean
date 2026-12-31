import Atlas.ComplexityReduction

/-! Exact minimum statements, the PSD input domain, and common denominators.

On explicit matrix inputs the verifier checks a threshold witness for all
signed matrices. The restriction to a PSD input assumes that domain. On Gram
factor inputs the matrix is PSD by construction and there is no promise. -/
namespace Atlas.Discrepancy.BitModel
open Finset

theorem witness_minimum {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (t : ℝ) :
    (∃ i, f i ≤ t) ↔ ∃ v, IsLeast (Set.range f) v ∧ v ≤ t := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,hj⟩ := exists_min_image univ f univ_nonempty
    exact ⟨_,⟨⟨j,rfl⟩,fun _ ⟨k,hk⟩ => hk ▸ hj k (mem_univ k)⟩,(hj i (mem_univ i)).trans hi⟩
  · rintro ⟨_,⟨⟨i,rfl⟩,_⟩,h⟩
    exact ⟨i,h⟩

theorem rank_minimum (static : Bool) (xs : List ℕ) :
    rankYes static xs ↔ validItems xs = true ∧ IsLeast (Set.range (rankTest static xs)) 0 := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨h,?_⟩
    rintro _ ⟨b,rfl⟩
    let v := fun i => (xs.get i : ℝ)
    let e := fun i => (if b i then (1:ℝ) else 0) - 1/2
    have hs : rankTest static xs b = (∑ i, e i * v i)^2 := by
      cases static
      · exact (column_objective v e).1
      · exact (column_objective v e).2
    rw [hs]
    exact sq_nonneg _
  · exact fun h => h.1

theorem graph_minimum (g : GraphData) :
    graphRounding true g ↔ ∃ h : SimpleCode g, ∃ t, IsLeast
      (Set.range (fun b : Fin (graphDim g) → Bool =>
        quad (signless (fromV h) (toV h)) (fun i => signError (b i)))) t ∧ t ≤ graphTarget g :=
  exists_congr fun _ => witness_minimum _ _

/-- The threshold and matrix are scaled by the same positive denominator. -/
theorem static_scale_iff {n : ℕ} (w : Fin n → Fin n → ZPair) (e : Fin n → ℝ)
    (t : ZPair) {d : ℝ} (hd : 0 < d) :
    quad (fun i j => readMatrix w i j / d) e ≤ evalZ t / d ↔
    quad (readMatrix w) e ≤ evalZ t := by
  rw [← div_le_div_iff_of_pos_right hd (a := quad (readMatrix w) e) (b := evalZ t)]
  simp only [quad,sum_div,← mul_div_assoc,div_mul_eq_mul_div]

/-- Scaling the block by 1/d scales the squared loss by 1/d². -/
theorem dynamic_scale_iff {n m : ℕ} (w : Fin m → Fin n → ZPair) (e : Fin n → ℝ)
    (t : ZPair) {d : ℝ} (hd : 0 < d) :
    loss (fun i j => readMatrix w j i / d) 0 e ≤ evalZ t / d^2 ↔
    loss (readMatrix w).transpose 0 e ≤ evalZ t := by
  rw [← div_le_div_iff_of_pos_right (pow_pos hd 2)
    (a := loss (readMatrix w).transpose 0 e) (b := evalZ t)]
  simp only [loss,imageVec,energy,Pi.zero_apply,zero_add,Matrix.transpose_apply]
  simp_rw [← mul_div_assoc,← sum_div,div_pow]
  rw [sum_div]

/-- The decision language on the domain of explicitly supplied PSD matrices. -/
def PSDInput (a : MatrixData) :=
  ∃ w : Fin (matrixDim a) → Fin (matrixDim a) → ZPair,
    matrixRows a = packed w ∧ (readMatrix w).PosSemidef

def PSDYes (a : MatrixData) := PSDInput a ∧ StaticYes a

/-- A polynomial verifier must be sound and complete on the stated domain. -/
def PromiseNP {A : Type} [Wire A] (domain language : A → Prop) :=
  ∃ extension : A → Prop, InNP extension ∧ ∀ x, domain x → (extension x ↔ language x)

theorem psd_promise_np : PromiseNP PSDInput PSDYes :=
  ⟨StaticYes,static_membership,fun _ h => ⟨fun e => ⟨h,e⟩,fun e => e.2⟩⟩

theorem boundedPSD_input {a : MatrixData} {m : ℕ} (h : boundedPSD a m) : PSDInput a := by
  obtain ⟨_,w,hw,hp,_⟩ := h
  exact ⟨w,hw,hp⟩

theorem psd_reduction (g : GraphData) :
    cutLang g ↔ PSDYes (printQ (graphMap g)) :=
  (static_reduction_bits g).trans
    ⟨fun h => ⟨boundedPSD_input (printQ_bound g),h⟩,fun h => h.2⟩

theorem psd_strong_complete (src : Complete cutLang) :
    PromiseNP PSDInput PSDYes ∧ StrongHard PSDYes matrixDim boundedPSD :=
  ⟨psd_promise_np,strong_from src.2 graphPoly_poly (graphMap_fast.thenDo printQ_fast)
    psd_reduction printQ_bound⟩

/-- Gram input semantics. This representation needs no PSD domain test. -/
def GramYes (a : MatrixData) :=
  ∃ w : Fin (matrixRows a).length → Fin (matrixDim a) → ZPair, matrixRows a = packed w ∧
    ∃ b : Fin (matrixDim a) → Bool,
      quad ((readMatrix w).transpose * readMatrix w) (fun i => signError (b i)) ≤ evalZ (matrixLevel a)

theorem gram_input_psd {n m : ℕ} (w : Fin m → Fin n → ZPair) :
    ((readMatrix w).transpose * readMatrix w).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self (readMatrix w)

theorem gram_loss_eq {n m : ℕ} (w : Fin m → Fin n → ZPair) (e : Fin n → ℝ) :
    loss (readMatrix w).transpose 0 e = quad ((readMatrix w).transpose * readMatrix w) e := by
  have he : ((readMatrix w).transpose * readMatrix w) = Matrix.of (gramRows (readMatrix w)) := by
    ext i k
    simp [Matrix.mul_apply,gramRows]
  rw [he]
  change loss _ _ e = quad (gramRows (readMatrix w)) e
  rw [gramRows_quad]
  simp [loss,energy,imageVec,dot]

theorem gram_language (a : MatrixData) : DynamicYes a ↔ GramYes a := by
  simp only [DynamicYes,GramYes,gram_loss_eq]

theorem gram_strong_complete (src : Complete cutLang) :
    InNP GramYes ∧ StrongHard GramYes matrixDim boundedBinary :=
  ⟨dynamic_membership.sameLanguage gram_language,
    strong_from src.2 graphPoly_poly (graphMap_fast.thenDo printH_fast)
      (fun g => (dynamic_reduction_bits g).trans (gram_language _)) printH_bound⟩

/-- Both textbook assumptions can be restricted to hardness. -/
theorem source_cut_membership : InNP cutLang := by
  obtain ⟨p,v,hp,hv,h⟩ := cut_in_np
  refine ⟨p,_,hp,((Fast.prim .fst).thenDo smallGraph_fast).both hv,fun g => ?_⟩
  simp only [cutLang,h,Bool.and_eq_true]
  exact ⟨fun ⟨hs,b,hb,he⟩ => ⟨b,hb,hs,he⟩,fun ⟨b,hb,hs,he⟩ => ⟨hs,b,hb,he⟩⟩

theorem both_sources (partitionHard : Hard partitionLang) (cutHard : Hard cutLang) :
    Complete partitionLang ∧ Complete cutLang :=
  ⟨⟨split_membership false,partitionHard⟩,⟨source_cut_membership,cutHard⟩⟩

end Atlas.Discrepancy.BitModel
