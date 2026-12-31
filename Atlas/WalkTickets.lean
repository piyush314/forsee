import Atlas.WalkRational

/-!
# Exact draws with adaptive integer randomness

Each node asks for one uniform integer below a positive denominator. The
continuation constructs just the selected branch. The semantic expectation
averages over the integers themselves. Its equality to the continuous model
holds for every scalar test on the output. A uniform finite seed supplied
to `qDraw` would in general give a different law.
-/
namespace Atlas.Discrepancy.Walk
open Finset MeasureTheory
variable {α : Type} {n m : ℕ}

inductive Tickets (α : Type) where
  | result (value : α)
  | coin (p : ℚ) (next : Bool → Tickets α)

def ticketPlus (p : ℚ) (i : Fin p.den) := decide (i.val < p.num.toNat)

/-- A caller supplies the source of fresh integers. Only the chosen
continuation is evaluated. -/
def runTickets {M : Type → Type} [Monad M] (pick : ∀ N, 0 < N → M (Fin N)) :
    Tickets α → M α
  | .result x => pure x
  | .coin p next => do
    let i ← pick p.den p.den_pos
    runTickets pick (next (ticketPlus p i))

def ticketDepth : Tickets α → ℕ
  | .result _ => 0
  | .coin _ next => max (ticketDepth (next true)) (ticketDepth (next false)) + 1

noncomputable section

/-- Semantics under conditionally uniform tickets. -/
def ticketMean (f : α → ℝ) : Tickets α → ℝ
  | .result x => f x
  | .coin p next => (∑ i : Fin p.den, ticketMean f (next (ticketPlus p i))) / p.den

theorem split_count (k N : ℕ) (h : k ≤ N) (a b : ℝ) :
    (∑ i : Fin N, if i.val < k then a else b) = k*a + ((N:ℝ)-k)*b := by
  let f := fun i : ℕ => if i < k then a else b
  rw [Fin.sum_univ_eq_sum_range f]
  have hs : (∑ i ∈ range N, f i) =
      (∑ i ∈ range k, f i) + ∑ i ∈ range (N-k), f (k+i) := by
    rw [← sum_range_add,Nat.add_sub_of_le h]
  have ha : (∑ i ∈ range k, f i) = ∑ _i ∈ range k, a :=
    sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have hb : (∑ i ∈ range (N-k), f (k+i)) = ∑ _i ∈ range (N-k), b :=
    sum_congr rfl fun i _ => if_neg (by omega)
  rw [hs,ha,hb,sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub h]

theorem coin_mean (f : α → ℝ) (p : ℚ) (hp : 0 < (p:ℝ)) (hq : (p:ℝ) < 1)
    (next : Bool → Tickets α) :
    ticketMean f (.coin p next) =
      p * ticketMean f (next true) + (1-(p:ℝ))*ticketMean f (next false) := by
  have hd : (0:ℝ) < p.den := by exact_mod_cast p.den_pos
  have hn : 0 ≤ p.num := Rat.num_nonneg.mpr (by exact_mod_cast hp.le)
  have hq' : (p.num:ℝ) < p.den := by
    rwa [Rat.cast_def,div_lt_one hd] at hq
  have hk : p.num.toNat ≤ p.den := by
    have ht : p.num < (p.den : ℤ) := by exact_mod_cast hq'
    omega
  have he : (p.num.toNat:ℝ) = (p.num:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hn)
  have hc (i : Fin p.den) : ticketMean f (next (ticketPlus p i)) =
      if i.val < p.num.toNat then ticketMean f (next true) else ticketMean f (next false) := by
    by_cases h : i.val < p.num.toNat <;> simp [ticketPlus,h]
  rw [ticketMean]
  simp_rw [hc]
  rw [split_count _ _ hk,he,Rat.cast_def]
  field_simp

end

def qPlan (W : Fin n → Fin m → ℚ) : ℕ → (Fin n → ℚ) → Tickets (Fin n → ℚ)
  | 0,x => .result x
  | j+1,x =>
    if ha : (qActive x).Nonempty then
      let c := qChoices W x ha
      .coin c.weight fun b => qPlan W j (if b then c.plus else c.minus)
    else .result x

theorem qPlan_depth (W : Fin n → Fin m → ℚ) (j : ℕ) (x : Fin n → ℚ) :
    ticketDepth (qPlan W j x) ≤ j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [qPlan]
    split_ifs
    · exact Nat.succ_le_succ (max_le (ih _) (ih _))
    · exact Nat.zero_le _

theorem qPlan_mean (W : Fin n → Fin m → ℚ) (j : ℕ) (x : Fin n → ℚ)
    (hx : Box (liftQ x)) (f : (Fin n → ℝ) → ℝ) :
    ticketMean (fun y => f (liftQ y)) (qPlan W j x) =
      ∫ u in (0:ℝ)..1, f (sample (fun k => liftVec (W k)) j (liftQ x) u).1 := by
  let V := fun k => liftVec (W k)
  induction j generalizing x with
  | zero => simp [ticketMean,qPlan,sample]
  | succ j ih =>
    by_cases ha : (qActive x).Nonempty
    · have hr : (fractional (liftQ x)).Nonempty := by rwa [qActive_cast]
      obtain ⟨hp,hq,hy,hz,_⟩ := choice_properties V (liftQ x) hx hr
      obtain ⟨hw,he,hg⟩ := qChoices_cast W x ha
      rw [qPlan,dif_pos ha,sample_split V j _ hr f,
        (mix_rule _ hp hq _ _ (sample_integrable V f j _ hy.1)
          (sample_integrable V f j _ hz.1)).2]
      have hy' := hy.1
      have hz' := hz.1
      unfold V at hp hq hy' hz' ⊢
      rw [hw] at hp hq
      rw [he] at hy'
      rw [hg] at hz'
      dsimp only
      rw [coin_mean _ _ hp hq,hw,he,hg]
      simp only [if_true,Bool.false_eq_true,if_false,ih _ hy',ih _ hz']
    · have hr : ¬(fractional (liftQ x)).Nonempty := by rwa [qActive_cast]
      simp [qPlan,ha,ticketMean,sample,hr]

/-- A randomized binary walk for rational inputs, to be interpreted by
`runTickets` with a uniform integer source. -/
def qTickets (V : Matrix (Fin n) (Fin m) ℚ) (θ : Fin n → ℚ) (R : ℚ) :=
  qPlan (qScale V R) n θ

theorem qTickets_depth (V : Matrix (Fin n) (Fin m) ℚ) (θ : Fin n → ℚ) (R : ℚ) :
    ticketDepth (qTickets V θ R) ≤ n :=
  qPlan_depth _ _ _

theorem qTickets_law (V : Matrix (Fin n) (Fin m) ℚ) (θ : Fin n → ℚ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (R : ℚ) (f : (Fin n → ℝ) → ℝ) :
    ticketMean (fun y => f (liftQ y)) (qTickets V θ R) =
      ∫ u, f (draw (V.map (Rat.cast : ℚ → ℝ)) (liftQ θ) R u).1 ∂uniformSeed := by
  have hb : Box (liftQ θ) := by
    intro k
    unfold liftQ
    exact_mod_cast hθ k
  rw [qTickets,qPlan_mean _ _ _ hb,uniformSeed,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  simp only [draw,Fintype.card_fin,liftVec,qScale_cast]

/-- All leaves of the program, allowing even the unused side of a
deterministic split. -/
def ticketLeaves : Tickets α → Set α
  | .result x => {x}
  | .coin _ next => ticketLeaves (next true) ∪ ticketLeaves (next false)

theorem qPlan_binary (W : Fin n → Fin m → ℚ) (j : ℕ) (x : Fin n → ℚ)
    (hx : Box (liftQ x)) (hs : (fractional (liftQ x)).card ≤ j)
    (y : Fin n → ℚ) (hy : y ∈ ticketLeaves (qPlan W j x)) : Binary (liftQ y) := by
  induction j generalizing x with
  | zero =>
    have he : fractional (liftQ x) = ∅ := card_eq_zero.mp (by omega)
    obtain rfl : y = x := hy
    exact fun i => outside_binary hx (by simp [he])
  | succ j ih =>
    by_cases ha : (qActive x).Nonempty
    · have hr : (fractional (liftQ x)).Nonempty := by rwa [qActive_cast]
      obtain ⟨_,_,he,hg,_⟩ := choice_properties (fun k => liftVec (W k)) _ hx hr
      obtain ⟨_,hp,hm⟩ := qChoices_cast W x ha
      rw [hp] at he
      rw [hm] at hg
      rw [qPlan,dif_pos ha] at hy
      rcases hy with hy|hy
      · exact ih _ he.1 (Nat.le_of_lt_succ (he.2.1.trans_le hs)) hy
      · exact ih _ hg.1 (Nat.le_of_lt_succ (hg.2.1.trans_le hs)) hy
    · have hr : ¬(fractional (liftQ x)).Nonempty := by rwa [qActive_cast]
      rw [qPlan,dif_neg ha] at hy
      obtain rfl : y = x := hy
      exact fun i => outside_binary hx (fun h => hr ⟨i,h⟩)

theorem sample_test_measurable (W : Fin n → EuclideanSpace ℝ (Fin m)) (j : ℕ)
    (x : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    Measurable (fun u => f (sample W j x u).1) := by
  induction j generalizing x with
  | zero => simp only [sample]; exact measurable_const
  | succ j ih =>
    by_cases ha : (fractional x).Nonempty
    · rw [sample_split W j x ha f]
      let c := choices W x ha
      have hm : Measurable (fun u : ℝ => u / c.weight) :=
        measurable_id'.div_const _
      have hn : Measurable (fun u : ℝ => (u-c.weight)/(1-c.weight)) :=
        (measurable_id'.sub_const _).div_const _
      exact Measurable.ite (measurableSet_le measurable_id' measurable_const)
        ((ih c.plus).comp hm) ((ih c.minus).comp hn)
    · simp only [sample,dif_neg ha]
      exact measurable_const

theorem qTickets_event (V : Matrix (Fin n) (Fin m) ℚ) (θ : Fin n → ℚ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (R : ℚ) (A : Set (Fin n → ℝ)) :
    ticketMean (fun y => A.indicator (1 : (Fin n → ℝ) → ℝ) (liftQ y)) (qTickets V θ R) =
      uniformSeed.real {u | (draw (V.map (Rat.cast : ℚ → ℝ)) (liftQ θ) R u).1 ∈ A} := by
  let χ := fun u => (draw (V.map (Rat.cast : ℚ → ℝ)) (liftQ θ) R u).1
  have hm : Measurable (fun u => A.indicator (1 : (Fin n → ℝ) → ℝ) (χ u)) :=
    sample_test_measurable _ _ _ _
  have he : MeasurableSet (χ ⁻¹' A) := by
    convert (measurableSet_singleton (1:ℝ)).preimage hm using 1
    ext u
    by_cases h : χ u ∈ A <;> simp [h]
  rw [qTickets_law V θ hθ R (A.indicator 1)]
  refine Eq.trans ?_ (integral_indicator_one (μ := uniformSeed) he)
  exact congrArg (fun f : ℝ → ℝ => ∫ u, f u ∂uniformSeed)
    (funext fun u => (Set.indicator_comp_right χ (s:=A) (g:=1) (x:=u)).symm)

/-- Equations (20) and (21) for the finite integer program, with at most n
fresh draws and arbitrary box-valued rational input. -/
theorem qTickets_bounds (V : Matrix (Fin n) (Fin m) ℚ) (θ : Fin n → ℚ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (R : ℚ) (δ : ℝ) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hu : δ < 1) (hV : ∀ k, energy (liftQ (V k)) ≤ (R : ℝ)^2) :
    let W := V.map (Rat.cast : ℚ → ℝ)
    let T := qTickets V θ R
    let Z := fun x => imageVec W (fun k => x k - liftQ θ k)
    let A := {x | Real.sqrt (energy (Z x)) ≤ 2 * Real.sqrt 20 * R *
      Real.sqrt ((W.rank : ℝ)*Real.log 5 + Real.log (2/δ))}
    ticketDepth T ≤ n ∧
    (∀ y ∈ ticketLeaves T, Binary (liftQ y)) ∧
    (1 - δ ≤ ticketMean (fun y => A.indicator (1 : (Fin n → ℝ) → ℝ) (liftQ y)) T) ∧
    ticketMean (fun y => energy (Z (liftQ y))) T ≤ 10*(R:ℝ)^2*(W.rank : ℝ) := by
  intro W T Z A
  have hb : Box (liftQ θ) := by
    intro k
    unfold liftQ
    exact_mod_cast hθ k
  have hs : (fractional (liftQ θ)).card ≤ n := by simpa using card_le_univ (fractional (liftQ θ))
  obtain ⟨_,ht,hm,_⟩ := draw_bounds W _ hb (R:ℝ) δ (by exact_mod_cast hR) hδ hu hV
  refine ⟨qTickets_depth _ _ _,qPlan_binary _ _ _ hb hs,?_,?_⟩
  · exact ht.trans_eq (qTickets_event V θ hθ R A).symm
  · exact (qTickets_law V θ hθ R (fun x => energy (Z x))).le.trans hm

end Atlas.Discrepancy.Walk
