import Atlas.SolverRank

/-! Rational implementations of the two ordered rounding loops.
All branch decisions and the returned point agree with their real versions. -/
namespace Atlas.Discrepancy.Ellipsoid
open Finset Matrix
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]

def backQ (D : Data I P) (i : I) (j : P) (h : I → ℚ) :=
  Function.update h i (-((∑ k, h k * D.rows k j) / D.rows i j))

def gaussQ : List I → Data I P → I → ℚ
  | [], _ => 0
  | i::s, D =>
    if h : (pivotsQ D i).Nonempty then
      let j := (pivotsQ D i).min' h
      backQ D i j (table (gaussQ s (eliminateQ D i j)))
    else Function.update 0 i 1

def liveQ (h : I → ℚ) := univ.filter (fun i => h i ≠ 0)

def orientQ (h : I → ℚ) :=
  if hn : (liveQ h).Nonempty then
    if 0 < h ((liveQ h).min' hn) then h else -h
  else h

def fractionalQ (x : I → ℚ) := univ.filter fun i => 0 < x i ∧ x i < 1

def wallQ (x h : ℚ) : ℚ := if 0 < h then (1-x)/h else x/(-h)

def stepQ (x h : I → ℚ) : ℚ :=
  if hn : (liveQ h).Nonempty then (liveQ h).inf' hn (fun i => wallQ (x i) (h i)) else 0

def advanceQ (D : Data I P) (r : ℕ) (x : I → ℚ) : I → ℚ :=
  let indices := ((fractionalQ x).sort (· ≤ ·)).take (r+1)
  let h := table (orientQ (gaussQ indices D))
  let t := stepQ x h
  table (fun i => x i + t * h i)

def reduceQ (D : Data I P) (r : ℕ) : ℕ → (I → ℚ) → (I → ℚ)
  | 0,x => x
  | n+1,x => if r < (fractionalQ x).card then reduceQ D r n (table (advanceQ D r x)) else x

def trialQ (g v : P → ℚ) (t b : ℚ) := table (fun j => g j + (b-t) * v j)

def scanQ (D : Data I P) : List I → (I → ℚ) → (P → ℚ) → (I → ℚ)
  | [], x, _ => x
  | i::s, x, g =>
    let l := table (trialQ g (D.rows i) (x i) 0)
    let u := table (trialQ g (D.rows i) (x i) 1)
    if (∑ j, (l j)^2) ≤ ∑ j, (u j)^2 then scanQ D s (Function.update x i 0) l
    else scanQ D s (Function.update x i 1) u

def roundQ (D : Data I P) (x : I → ℚ) :=
  let y := table (reduceQ D (rankQ D) (Fintype.card I) x)
  scanQ D ((fractionalQ y).sort (· ≤ ·)) y (table (residualQ D y))

def algorithmThree (D : Data I P) (η : ℚ) := roundQ D (table (boxSolve D η))

omit [Fintype I] in
theorem lift_update (x : I → ℚ) (i : I) (t : ℚ) :
    liftV (Function.update x i t) = Function.update (liftV x) i (t:ℝ) := by
  ext k
  by_cases e : k = i
  · subst k; simp [liftV]
  · simp [e,liftV]

theorem lift_gauss (s : List I) (D : Data I P) :
    liftV (gaussQ s D) = (gaussDirection s (rowsR D)).1 := by
  induction s generalizing D with
  | nil => ext; simp [liftV,gaussQ,gaussDirection]
  | cons i s ih =>
    have e : (univ.filter fun j => rowsR D i j ≠ 0) = pivotsQ D i := by
      ext; simp [rowsR,pivotsQ]
    rw [gaussQ,gaussDirection]
    simp only [e,table_eq]
    split
    · next h =>
      let j := (pivotsQ D i).min' h
      have ih' := ih (eliminateQ D i j)
      rw [lift_eliminate] at ih'
      simp only [backQ,lift_update,backSub]
      rw [← ih']
      simp only [imageVec,Rat.cast_neg,Rat.cast_div,
        Rat.cast_sum,Rat.cast_mul,liftV,rowsR,of_apply]
      rfl
    · simp only [lift_update,Rat.cast_one]
      have hz : liftV (0 : I → ℚ) = 0 := by ext; simp [liftV]
      rw [hz]

omit [LinearOrder I] in
theorem lift_live (h : I → ℚ) : live (liftV h) = liveQ h := by
  ext; simp [live,liveQ,liftV]

theorem lift_orient (h : I → ℚ) : liftV (orientQ h) = orient (liftV h) := by
  simp only [orientQ,orient,lift_live]
  split
  · next hn =>
    have e : 0 < liftV h ((liveQ h).min' hn) ↔ 0 < h ((liveQ h).min' hn) := by
      simp [liftV]
    simp only [e]
    split
    · rfl
    · ext; simp [liftV]
  · rfl

omit [LinearOrder I] in
theorem lift_fractional (x : I → ℚ) : fractional (liftV x) = fractionalQ x := by
  ext i
  simp [fractional,fractionalQ,liftV]
  intro
  exact_mod_cast Iff.rfl

theorem lift_wall (x h : ℚ) : (wallQ x h:ℝ) = wall x h := by
  simp only [wallQ,wall,Rat.cast_pos]
  split <;> push_cast <;> rfl

omit [LinearOrder I] in
theorem lift_step (x h : I → ℚ) : (stepQ x h:ℝ) = stepLength (liftV x) (liftV h) := by
  simp only [stepQ,stepLength,lift_live]
  split
  · next hn =>
    apply le_antisymm
    · refine le_inf' hn _ fun i hi => ?_
      rw [show wall (liftV x i) (liftV h i) = _ from (lift_wall _ _).symm]
      exact Rat.cast_le.mpr (inf'_le _ hi)
    · obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' hn (fun i => wallQ (x i) (h i))
      rw [he,lift_wall]
      exact inf'_le _ hi
  · simp

theorem lift_advance (D : Data I P) (r : ℕ) (x : I → ℚ) :
    liftV (advanceQ D r x) = advance (rowsR D) r (liftV x) := by
  simp only [advanceQ,table_eq,advance,direction,firstIndices,lift_fractional,← lift_gauss,
    ← lift_orient,← lift_step]
  ext; simp [liftV]

theorem lift_reduce (D : Data I P) (r n : ℕ) (x : I → ℚ) :
    liftV (reduceQ D r n x) = (reduceOrdered (rowsR D) r n (liftV x)).1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [reduceOrdered,reduceQ,lift_fractional,table_eq]
    split
    · rw [ih,lift_advance]
    · rfl

theorem lift_trial (g v : P → ℚ) (t b : ℚ) :
    liftV (trialQ g v t b) = trial (liftV g) (liftV v) (t:ℝ) (b:ℝ) := by
  ext; simp [trial,trialQ,table_eq,liftV]

omit [Fintype I] in
theorem lift_scan (D : Data I P) (s : List I) (x : I → ℚ) (g : P → ℚ) :
    liftV (scanQ D s x g) = (cachedScan (rowsR D) s (liftV x) (liftV g)).1 := by
  induction s generalizing g x with
  | nil => rfl
  | cons i s ih =>
    let l := table (trialQ g (D.rows i) (x i) 0)
    let u := table (trialQ g (D.rows i) (x i) 1)
    have hu : trial (liftV g) (rowsR D i) (liftV x i) 1 = liftV u := by
      unfold u; rw [table_eq,lift_trial,Rat.cast_one]; rfl
    have hl : trial (liftV g) (rowsR D i) (liftV x i) 0 = liftV l := by
      unfold l; rw [table_eq,lift_trial,Rat.cast_zero]; rfl
    have e : energy (liftV l) ≤ energy (liftV u) ↔
        (∑ j, (l j)^2) ≤ ∑ j, (u j)^2 := by
      unfold energy liftV
      exact_mod_cast Iff.rfl
    rw [scanQ,cachedScan]
    simp only [cachedStep,hl,hu,e]
    split <;> simp only [ih,lift_update,Rat.cast_one,Rat.cast_zero] <;> rfl

theorem roundQ_spec (D : Data I P) (x : I → ℚ) :
    liftV (roundQ D x) = affineRound (rowsR D) (biasR D) (liftV x) := by
  have h (y : I → ℚ) : liftV (residualQ D y) = residual (rowsR D) (biasR D) (liftV y) := by
    ext; simp [residualQ,residual,imageVec,rowsR,biasR,liftV]
  simp only [roundQ,table_eq,lift_scan,h,← lift_fractional,lift_reduce,rankQ_spec,affineRound,
    cachedComplete]

theorem algorithmThree_spec (D : Data I P) (η : ℚ) (hη : 0 < η) (R : ℝ)
    (hc : ∀ i, energy (rowsR D i) ≤ R^2) :
    let z := liftV (algorithmThree D η)
    Binary z ∧ ∀ w, Binary w → objective D z ≤ objective D w + ((rowsR D).rank : ℝ)*R^2/4 + η := by
  obtain ⟨hx,hqp⟩ := boxSolve_spec D η hη
  rw [algorithmThree,table_eq,roundQ_spec]
  exact affine_round_bound _ _ _ hx R η hc hqp

end Atlas.Discrepancy.Ellipsoid
