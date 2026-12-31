import Atlas.WalkCorollary

/-!
# Executable Gram–Schmidt walk over rational inputs

This is a deterministic evaluator for a supplied seed, with explicit
vectors to prevent repeated evaluation of fields in the elimination table.
The equality to the real walk is pointwise, including interval boundaries.
A rational seed chosen from a finite grid does not have the continuous
uniform law used for the probability theorem.
-/
namespace Atlas.Discrepancy.Walk
open Finset
open scoped RealInnerProductSpace
variable {n m : ℕ}

/-- Eagerly materialize entries and retain the lookup function. -/
def qTable {α : Type} (f : Fin n → α) : Fin n → α :=
  let v := Vector.ofFn f
  fun i => v[i]

theorem qTable_eq {α : Type} (f : Fin n → α) : qTable f = f := by
  funext i
  simp [qTable]

noncomputable section
def liftQ (x : Fin n → ℚ) : Fin n → ℝ := fun i => (x i : ℝ)

def liftVec (x : Fin n → ℚ) := embed (liftQ x)

end

def qDot (x y : Fin m → ℚ) := ∑ i, x i * y i

def qRatio (v u : Fin m → ℚ) : ℚ :=
  let s := qDot u u
  if s = 0 then 0 else qDot v u / s

theorem qDot_cast (v u : Fin m → ℚ) :
    (qDot v u : ℝ) = ⟪liftVec v,liftVec u⟫ := by
  rw [liftVec,liftVec,embed_dot]
  simp [dot,liftQ,qDot,mul_comm]

theorem qRatio_cast (v u : Fin m → ℚ) :
    (qRatio v u : ℝ) = gsRatio (liftVec v) (liftVec u) := by
  rw [gsRatio,← qDot_cast,← qDot_cast]
  by_cases h : qDot u u = 0 <;> simp [qRatio,h]

structure QRow (n m : ℕ) where
  vec : Fin m → ℚ
  coeff : Fin n → ℚ

noncomputable section
def liftRow (r : QRow n m) : WorkRow (Fin n) (EuclideanSpace ℝ (Fin m)) :=
  ⟨liftVec r.vec,liftQ r.coeff⟩

end

def qReduce (r t : QRow n m) : QRow n m :=
  let a := qRatio r.vec t.vec
  ⟨qTable fun i => r.vec i - a * t.vec i,qTable fun j => r.coeff j - a * t.coeff j⟩

theorem qReduce_cast (r t : QRow n m) :
    liftRow (qReduce r t) = gsReduce (liftRow r) (liftRow t) := by
  simp only [liftRow,qReduce,qTable_eq,gsReduce,← qRatio_cast]
  congr 1
  · ext i
    rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    change (↑(r.vec i - qRatio r.vec t.vec * t.vec i) : ℝ) =
      (r.vec i : ℝ) - qRatio r.vec t.vec * t.vec i
    push_cast
    rfl
  · funext j
    simp [liftQ]

def qSweep (W : Fin n → Fin m → ℚ) : List (Fin n) → Fin n → QRow n m
  | [] => qTable fun j => ⟨W j, qTable fun k => if k = j then 1 else 0⟩
  | i::l =>
    let t := qSweep W l
    qTable fun j => qReduce (t j) (t i)

theorem qSweep_cast (W : Fin n → Fin m → ℚ) (l : List (Fin n)) (j : Fin n) :
    liftRow (qSweep W l j) = (sweep (fun k => liftVec (W k)) l).1 j := by
  induction l generalizing j with
  | nil =>
    simp only [sweep,qSweep,qTable_eq,liftRow]
    congr 1
    funext i
    simp [liftQ,apply_ite]
  | cons i l ih =>
    simp only [sweep,qSweep,qTable_eq,qReduce_cast,ih]

def qActive (x : Fin n → ℚ) := univ.filter fun i => 0 < x i ∧ x i < 1

def qLive (h : Fin n → ℚ) := univ.filter fun i => h i ≠ 0

def qWall (x h : ℚ) := if 0 < h then (1-x)/h else x/(-h)

def qLength (x h : Fin n → ℚ) :=
  let s := qLive h
  if hn : s.Nonempty then s.inf' hn (fun i => qWall (x i) (h i)) else 0

theorem qActive_cast (x : Fin n → ℚ) : fractional (liftQ x) = qActive x := by
  ext i
  simp [liftQ,fractional,qActive]
  intro
  norm_cast

theorem qLive_cast (h : Fin n → ℚ) : live (liftQ h) = qLive h := by
  ext i
  simp [liftQ,live,qLive]

theorem qWall_cast (x h : ℚ) : (qWall x h : ℝ) = wall x h := by
  by_cases hq : 0 < h <;> simp [qWall,wall,hq]

theorem qLength_cast (x h : Fin n → ℚ) :
    (qLength x h : ℝ) = stepLength (liftQ x) (liftQ h) := by
  simp only [qLength,stepLength,qLive_cast]
  split_ifs with hn
  · simp only [liftQ,← qWall_cast]
    obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' hn (fun j => qWall (x j) (h j))
    apply le_antisymm
    · exact le_inf' hn _ fun j hj => Rat.cast_mono (inf'_le _ hj)
    · rw [he]
      exact inf'_le _ hi
  · simp


structure QBranch (n : ℕ) where
  weight : ℚ
  plus : Fin n → ℚ
  minus : Fin n → ℚ

def qOrder {K : Type} [LinearOrder K] (s : Finset K) (p : K) := (s.erase p).sort (· ≤ ·)

def qChoices (W : Fin n → Fin m → ℚ) (x : Fin n → ℚ) (ha : (qActive x).Nonempty) : QBranch n :=
  let p := (qActive x).max' ha
  let h := (qSweep W (qOrder (qActive x) p) p).coeff
  let a := qLength x h
  let b := qLength x (-h)
  ⟨b/(a+b),qTable fun i => x i + a*h i,qTable fun i => x i + b*(-h i)⟩

theorem liftQ_neg (x : Fin n → ℚ) : liftQ (-x) = -liftQ x := by
  funext i
  simp [liftQ]

theorem liftQ_add_mul (x h : Fin n → ℚ) (a : ℚ) :
    liftQ (fun i => x i + a * h i) = (fun i => liftQ x i + (a : ℝ) * liftQ h i) := by
  funext i
  simp [liftQ]

theorem qChoices_cast (W : Fin n → Fin m → ℚ) (x : Fin n → ℚ) (ha : (qActive x).Nonempty) :
    let c := qChoices W x ha
    let d := choices (fun k => liftVec (W k)) (liftQ x) (by rw [qActive_cast];exact ha)
    d.weight = (c.weight : ℝ) ∧ d.plus = liftQ c.plus ∧ d.minus = liftQ c.minus := by
  have e (l : List (Fin n)) (j : Fin n) :
      ((sweep (fun k => liftVec (W k)) l).1 j).coeff = liftQ (qSweep W l j).coeff :=
    congrArg WorkRow.coeff (qSweep_cast W l j).symm
  have neg (x h : Fin n → ℚ) (a : ℚ) :
      liftQ (fun i => x i + a * (-h i)) = (fun i => liftQ x i + (a : ℝ) * (-liftQ h i)) := by
    funext i
    simp [liftQ]
  simp only [choices,qChoices,qOrder,qTable_eq,qActive_cast,e,liftQ_add_mul,neg,Rat.cast_div,
    Rat.cast_add,qLength_cast,liftQ_neg,true_and]

def qSample (W : Fin n → Fin m → ℚ) : ℕ → (Fin n → ℚ) → ℚ → Fin n → ℚ
  | 0,x,_ => x
  | j+1,x,u =>
    if ha : (qActive x).Nonempty then
      let c := qChoices W x ha
      if u ≤ c.weight then qSample W j c.plus (u/c.weight)
      else qSample W j c.minus ((u-c.weight)/(1-c.weight))
    else x

theorem qSample_cast (W : Fin n → Fin m → ℚ) (j : ℕ) (x : Fin n → ℚ) (u : ℚ) :
    liftQ (qSample W j x u) =
      (sample (fun k => liftVec (W k)) j (liftQ x) u).1 := by
  induction j generalizing x u with
  | zero => rfl
  | succ j ih =>
    rw [qSample,sample]
    by_cases ha : (qActive x).Nonempty
    · have hr : (fractional (liftQ x)).Nonempty := by rwa [qActive_cast]
      obtain ⟨hw,hp,hm⟩ := qChoices_cast W x ha
      rw [dif_pos ha,dif_pos hr]
      dsimp only
      simp only [hw,hp,hm,Rat.cast_le]
      split_ifs <;> simp only [ih,Rat.cast_div,Rat.cast_sub,Rat.cast_one]
    · have hr : ¬(fractional (liftQ x)).Nonempty := by rwa [qActive_cast]
      rw [dif_neg ha,dif_neg hr]

def qScale (V : Matrix (Fin n) (Fin m) ℚ) (R : ℚ) : Fin n → Fin m → ℚ :=
  if R = 0 then fun _ _ => 0 else qTable fun k => qTable fun i => V k i / R

/-- Evaluate the binary draw for a chosen seed. A useful test vector is
`qDraw !![1, 0; 1, 0; 0, 1] ![1/2, 1/2, 1/3] 1 (1/4)`. -/
def qDraw (V : Matrix (Fin n) (Fin m) ℚ) (θ : Fin n → ℚ) (R u : ℚ) :=
  qSample (qScale V R) n θ u

theorem qScale_cast (V : Matrix (Fin n) (Fin m) ℚ) (R : ℚ) (k : Fin n) :
    liftQ (qScale V R k) = scaledRows (V.map (Rat.cast : ℚ → ℝ)) R k := by
  funext i
  by_cases e : R = 0 <;> simp [qScale,scaledRows,liftQ,qTable_eq,e]

/-- Pointwise refinement of the randomized algorithm at a rational seed. -/
theorem qDraw_cast (V : Matrix (Fin n) (Fin m) ℚ) (θ : Fin n → ℚ) (R u : ℚ) :
    liftQ (qDraw V θ R u) =
      (draw (V.map (Rat.cast : ℚ → ℝ)) (liftQ θ) R u).1 := by
  simp only [qDraw,qSample_cast,draw,Fintype.card_fin,liftVec,qScale_cast]

theorem qDraw_binary (V : Matrix (Fin n) (Fin m) ℚ) (θ : Fin n → ℚ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (R u : ℚ) (i : Fin n) :
    qDraw V θ R u i = 0 ∨ qDraw V θ R u i = 1 := by
  have hb : Box (liftQ θ) := by
    intro k
    unfold liftQ
    exact_mod_cast hθ k
  have h := draw_binary (V.map (Rat.cast : ℚ → ℝ)) (liftQ θ) hb R u
  rw [← qDraw_cast] at h
  have hi := h i
  unfold liftQ at hi
  exact_mod_cast hi

end Atlas.Discrepancy.Walk
