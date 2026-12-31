import Atlas.SolverWork

/-!
# Polynomial bounds on rational operands of the ellipsoid loop

The formulas bound numerators and denominators in reduced form. Scalar
primitives and their arguments have separate bounds. The spectral invariant
plus rounding keeps one iteration's growth from compounding across passes.
-/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix
open scoped Matrix
variable {I P : Type*} [Fintype I] [Fintype P]

def capBits (n p B : ℕ) := costBits n p B 0

theorem size_cap (D : Data I P) (B : ℕ) (hd : encoded B D) :
    sized (capBits (Fintype.card I) (Fintype.card P) B) (capQ D) := by
  have h (j : P) : sized (residualBits (Fintype.card I) B 0)
      (|D.bias j| + ∑ i, |D.rows i j|) := by
    simp only [residualBits,Nat.zero_add]
    exact size_add (size_absQ (hd.2 j)) (size_sum_all _ fun i => size_absQ (hd.1 i j))
  exact size_sum_all _ fun j => size_sq (h j)

theorem size_setup (D : Data I P) (η : ℚ) (B A : ℕ)
    (hd : encoded B D) (ha : sized A η) :
    sized (capBits (Fintype.card I) (Fintype.card P) B + A) (capQ D / η) ∧
    ⌈capQ D / η⌉₊ ≤ 2^(capBits (Fintype.card I) (Fintype.card P) B + A) := by
  have h := size_div (size_cap D B hd) ha
  refine ⟨h,Nat.ceil_le.mpr ?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (le_abs_self _).trans (size_abs _ _ h)

def deltaBits (n : ℕ) := 8+n

def gridBits (n k : ℕ) := deltaBits n + deltaBits n + (n+k)

theorem size_delta (n : ℕ) : sized (deltaBits n) (delta n) := by
  have h : sized 8 256 := by unfold sized; decide
  simpa only [Nat.zero_add,deltaBits] using
    size_div size_one (size_mul h (size_nat (Nat.lt_two_pow_self (n:=n)).le))

theorem size_grid (n k : ℕ) : sized (gridBits n k) (grid n k) := by
  have h : sized k ((2:ℚ)^k) := by
    simpa using size_nat (a:=k) (m:=2^k) le_rfl
  exact size_div (size_sq (size_delta n))
    (size_mul (size_nat (Nat.lt_two_pow_self (n:=n)).le) h)

def actionBits (n S G : ℕ) := n*(S+G+1)
def formBits (n S G : ℕ) := n*(G+actionBits n S G+1)
def rootBits (n S G : ℕ) :=
  let q := formBits n S G
  q+q+1+q
def scaledStepBits (n S G : ℕ) := rootBits n S G + actionBits n S G
def centerBits (n S G : ℕ) := S+(deltaBits n+scaledStepBits n S G)+1
def shapeBits (n S G : ℕ) :=
  let d := deltaBits n
  let v := scaledStepBits n S G
  (0+(4+(d+d))+1+S) + (d+(v+v)) + 1

/-- Intermediate formulas before recentering and rounding. -/
def updateWidths (s : State I) (k S G : ℕ) (g : I → ℚ) : Prop :=
  let n := Fintype.card I
  let w := s.matrix *ᵥ g
  let q := g ⬝ᵥ w
  let r := approxRoot q
  let v := r⁻¹ • w
  let t := delta n
  let h := grid n k
  let A := 1+16*t^2
  let c := fun i => s.center i - t * v i
  let Q := fun i j => A*s.matrix i j - t*(v i * v j)
  (∀ i, sized (actionBits n S G) (w i)) ∧
  sized (formBits n S G) q ∧
  q.num.natAbs * q.den ≤ 2^(formBits n S G + formBits n S G) ∧
  sized (rootBits n S G) r ∧
  (∀ i, sized (scaledStepBits n S G) (v i)) ∧
  sized (deltaBits n) t ∧ sized (gridBits n k) h ∧
  sized (0+(4+(deltaBits n+deltaBits n))+1) A ∧
  (∀ i, sized (centerBits n S G) (c i)) ∧
  (∀ i j, sized (shapeBits n S G) (Q i j)) ∧
  (∀ i, sized (centerBits n S G+gridBits n k+1) (⌊c i / h⌋:ℚ)) ∧
  ∀ i j, sized (shapeBits n S G+gridBits n k+1) (⌊Q i j / h⌋:ℚ)

theorem update_widths (s : State I) (k S G : ℕ) (g : I → ℚ)
    (hc : ∀ i, sized S (s.center i)) (hQ : ∀ i j, sized S (s.matrix i j))
    (hg : ∀ i, sized G (g i)) : updateWidths s k S G g := by
  unfold updateWidths
  intro n w q r v t h A c Q
  have hw (i : I) : sized (actionBits n S G) (w i) :=
    size_sum_all _ fun j => size_mul (hQ i j) (hg j)
  have hq : sized (formBits n S G) q :=
    size_sum_all _ fun i => size_mul (hg i) (hw i)
  have hr : sized (rootBits n S G) r := size_root hq
  have hv (i : I) : sized (scaledStepBits n S G) (v i) := size_mul (size_inv hr) (hw i)
  have ht := size_delta n
  have hh := size_grid n k
  have ha := size_add size_one (size_mul size_sixteen (size_sq ht))
  have hc' (i : I) : sized (centerBits n S G) (c i) :=
    size_sub (hc i) (size_mul ht (hv i))
  have hQ' (i j : I) : sized (shapeBits n S G) (Q i j) :=
    size_sub (size_mul ha (hQ i j)) (size_mul ht (size_mul (hv i) (hv j)))
  refine ⟨hw,hq,?_,hr,hv,ht,hh,ha,hc',hQ',
    fun i => size_floor (size_div (hc' i) hh),
    fun i j => size_floor (size_div (hQ' i j) hh)⟩
  rw [pow_add]
  exact Nat.mul_le_mul hq.1 hq.2

/-- Widths at the beginning of a pass. The state is bounded in terms of
the pass index k, while the temporary widths also involve input width B. -/
def passWidths (D : Data I P) (B k : ℕ) (s : State I) (best : I → ℚ) : Prop :=
  let n := Fintype.card I
  let p := Fintype.card P
  let S := stateBits n k
  let G := cutBits n p B S
  let x := s.center
  let g := cutQ D x
  (∀ i, sized S (x i)) ∧ (∀ i j, sized S (s.matrix i j)) ∧ (∀ i, sized S (best i)) ∧
  (∀ i, sized G (g i)) ∧ sized (n*(G+S+G+1+1)) (gapQ x g) ∧
  sized (costBits n p B S) (costQ D (candidateQ x)) ∧
  sized (costBits n p B S) (costQ D best) ∧
  (∀ i, sized S (chooseQ D (candidateQ x) best i)) ∧ updateWidths s k S G g

variable [LinearOrder I]

theorem pass_widths (D : Data I P) (B k : ℕ) (s : State I) (best : I → ℚ)
    (hd : encoded B D) (hs : boundedState s k)
    (hb : ∀ i, sized (stateBits (Fintype.card I) k) (best i)) :
    passWidths D B k s best := by
  unfold passWidths
  intro n p S G x g
  obtain ⟨hc,hQ⟩ := state_size s k hs
  have ha (i : I) : sized S (candidateQ x i) := by
    unfold candidateQ
    split
    · exact hc _
    · exact zero_size _
  have hg := size_cut D x B S hd hc
  refine ⟨hc,hQ,hb,hg,size_gap x g S G hc hg,size_loss D _ B S hd ha,size_loss D _ B S hd hb,
    ?_,update_widths s k S G g hc hQ hg⟩
  intro i
  unfold chooseQ
  split
  · exact ha _
  · exact hb _

/-- Recursion follows exactly the nonterminal branch of search. -/
def widthsAlong (D : Data I P) (η : ℚ) (B : ℕ) : ℕ → ℕ → State I → (I → ℚ) → Prop
  | 0, _, _, _ => True
  | fuel+1, k, s, best =>
    passWidths D B k s best ∧
    (¬(feasibleQ s.center = true ∧ gapQ s.center (cutQ D s.center) ≤ η) →
      widthsAlong D η B fuel (k+1) (advanceGrid k s (cutQ D s.center))
        (chooseQ D (candidateQ s.center) best))

theorem widths_along [Nonempty I] (D : Data I P) (η : ℚ) (B fuel k : ℕ)
    (s : State I) (best : I → ℚ) (he : 0 < η) (hd : encoded B D) (hs : boundedState s k)
    (hb : ∀ i, sized (stateBits (Fintype.card I) k) (best i)) :
    widthsAlong D η B fuel k s best := by
  induction fuel generalizing k s best with
  | zero => trivial
  | succ fuel ih =>
    have hp := pass_widths D B k s best hd hs hb
    rw [widthsAlong]
    refine ⟨hp,fun h => ih (k+1) _ _ (bounded_next s k hs _ (cut_nonzero D _ η he h)) ?_⟩
    intro i
    exact sized_mono (by unfold stateBits; omega) (hp.2.2.2.2.2.2.2.1 i)

theorem box_widths [Nonempty I] (D : Data I P) (η : ℚ) (B E : ℕ)
    (he : 0 < η) (he' : 1/η ≤ 2^E) (hd : encoded B D) :
    let T := iterationBudget (Fintype.card I) (precisionBits D η)
    T ≤ iterationBudget (Fintype.card I) (precisionLimit (Fintype.card I) (Fintype.card P) B E) ∧
    widthsAlong D η B T 0 (initial I) 0 :=
  ⟨iteration_polynomial D η B E hd he he',
    widths_along D η B _ _ _ _ he hd bounded_initial (fun _ => zero_size _)⟩

variable [LinearOrder P]

theorem face_widths [Nonempty I] (D : Data I P) (H : Finset I) (b : I → Bool)
    (η : ℚ) (B E : ℕ) (he : 0 < η) (he' : 1/η ≤ 2^E) (hd : encoded B D) :
    let D' := faceData D H b
    let T := iterationBudget (Fintype.card I) (precisionBits D' η)
    T ≤ iterationBudget (Fintype.card I) (precisionLimit (Fintype.card I) (Fintype.card P) B E) ∧
    widthsAlong D' η (B+Fintype.card I*(B+1)+1) T 0 (initial I) 0 :=
  ⟨branch_iterations D H b η B E hd he he',
    widths_along _ η _ _ _ _ _ he (size_face D H b B hd) bounded_initial (fun _ => zero_size _)⟩

end Atlas.Discrepancy.Ellipsoid
