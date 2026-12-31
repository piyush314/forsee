import Atlas.StructuredJacobi

/-! Exact coherence, leading objective and equal-width slice covariance.
Zero energies return none in exactly the undefined normalized fields. -/
namespace Atlas.Preconditioning.Fold.Structured
open Finset Matrix
open scoped Matrix
variable {m n k g : ℕ}

theorem rotate_power (A : Rows m k) (U : Rotation k) :
    power (left U.gaugePair A) = power A := by
  have ht (X : Rows m k) : power X = trace (Matrix.of X * (Matrix.of X)ᵀ) := by
    simp only [power,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,of_apply,sq]
  rw [ht,ht,show Matrix.of (left U.gaugePair A) = Matrix.of A * U.mat from rfl,
    transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (Matrix.of A) U.mat,
    U.rowsUnit,Matrix.mul_one]

theorem rotate_other (B : Rows n k) (U : Rotation k) :
    right U.gaugePair B = left U.gaugePair B := by
  funext i j
  exact sum_congr rfl fun _ _ => mul_comm _ _

def normalized (x a : ℚ) := if a = 0 then none else some (x/a)

structure Coherence where
  ra : ℚ
  rb : ℚ
  etaA : Option ℚ
  etaB : Option ℚ
  leading : ℚ
deriving Repr

def quantFactor (bits : ℕ) : ℚ := 1/(12*(2^(bits-1) - 1)^2)

def blockScore (K bits : ℕ) (ra rb a b : ℚ) : Coherence :=
  ⟨ra,rb,normalized (K*ra) a,normalized (K*rb) b,quantFactor bits * (ra*b+rb*a)⟩

def coherenceQ (A : Rows m k) (B : Rows n k) (U : Rotation k) (bits : ℕ := 8) : Coherence :=
  blockScore (k+1) bits (ranges (left U.gaugePair A)) (ranges (right U.gaugePair B))
    (power A) (power B)

theorem coherence_leading (A : Rows m k) (B : Rows n k) (U : Rotation k) (bits : ℕ) :
    (coherenceQ A B U bits).leading = objective (left U.gaugePair A) (right U.gaugePair B)
      (quantFactor bits) 0 (fun _ => 1) := by
  have hs (X : Rows m k) : scale X (fun _ => 1) = X := by funext i j; simp [scale]
  have hu (X : Rows n k) : unscale X (fun _ => 1) = X := by funext i j; simp [unscale]
  simp [coherenceQ,blockScore,objective,hs,hu,rotate_other,rotate_power]

/-- Score a normalized Sylvester matrix via its signs. This uses only
rationals even when sqrt(K) is irrational. The Gram check verifies the
normalization before an entry is added to the screening report. -/
def signScore (A : Rows m k) (B : Rows n k) (bits : ℕ := 8) : Option Coherence :=
  let S := storeMatrix (walshSigns k)
  let K : ℚ := k+1
  if sylvesterOrder (k+1) ∧ S*Sᵀ = K • (1 : SquareQ k) then
    let T : Gauge k := ⟨S,Sᵀ⟩
    some (blockScore (k+1) bits (ranges (left T A)/K) (ranges (right T B)/K) (power A) (power B))
  else none

def sliceIndex (g : ℕ) (hg : g ∣ k+1) (i : Fin (k+1)) : Fin g :=
  let width := (k+1)/g
  have hw : 0 < width := Nat.div_pos (Nat.le_of_dvd (by omega) hg)
    (Nat.pos_of_dvd_of_pos hg (by omega))
  ⟨i.val/width,(Nat.div_lt_iff_lt_mul hw).mpr (by
    rw [show g * width = k+1 from Nat.mul_div_cancel' hg]; exact i.isLt)⟩

def sliceEnergy (A : Rows m k) (g : ℕ) (hg : g ∣ k+1) (r : Fin g) :=
  ∑ l, if sliceIndex g hg l = r then ∑ i, A i l ^ 2 else 0

theorem slice_total (A : Rows m k) (g : ℕ) (hg : g ∣ k+1) :
    ∑ r, sliceEnergy A g hg r = power A := by
  unfold sliceEnergy power
  rw [sum_comm]
  simp
  exact sum_comm

def fractions (x : Fin g → ℚ) (a : ℚ) := fun r => x r / a

def centeredDot (p q : Fin g → ℚ) := ∑ r, (p r - 1/g)*(q r - 1/g)

theorem centered_dot_eq (p q : Fin g → ℚ) (hg : 0 < g) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    centeredDot p q = (∑ i, p i*q i) - 1/g := by
  have hn : (g:ℚ) ≠ 0 := by positivity
  simp only [centeredDot,sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,hp,hq,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

structure Level (g : ℕ) where
  a : Fin g → ℚ
  b : Fin g → ℚ
  p : Option (Fin g → ℚ)
  q : Option (Fin g → ℚ)
  flat : ℚ
  hierarchy : ℚ
  ratio : Option ℚ
  centered : Option ℚ
  covariance : Option ℚ

def sliceCovariance (A : Rows m k) (B : Rows n k) (g : ℕ) (hg : g ∣ k+1) : Level g :=
  let a := materialize (sliceEnergy A g hg)
  let b := materialize (sliceEnergy B g hg)
  let x := power A
  let y := power B
  let p := fractions a x
  let q := fractions b y
  let flat := x*y/↑(k+1:ℕ)
  let hier := (∑ r, a r * b r)/↑((k+1)/g:ℕ)
  let dot := if x = 0 ∨ y = 0 then none else some (centeredDot p q)
  ⟨a,b,if x = 0 then none else some p,if y = 0 then none else some q,
   flat,hier,normalized hier flat,dot,dot.map (· / g)⟩

theorem slice_identity (A : Rows m k) (B : Rows n k) (g : ℕ) (hg : g ∣ k+1) :
    let L := sliceCovariance A B g hg
    L.ratio = L.covariance.map fun c => 1 + (g:ℚ)^2*c := by
  have hgp := Nat.pos_of_dvd_of_pos hg (show 0 < k+1 by omega)
  have hwp := Nat.div_pos (Nat.le_of_dvd (show 0 < k+1 by omega) hg) hgp
  have hp : (g:ℚ) ≠ 0 := by positivity
  have hw : (((k+1)/g:ℕ):ℚ) ≠ 0 := by positivity
  simp only [sliceCovariance,materialize_eq,normalized]
  by_cases hx : power A = 0
  · simp [hx]
  by_cases hy : power B = 0
  · simp [hy]
  have hpx {r : ℕ} (X : Rows r k) (he : power X ≠ 0) :
      ∑ i, fractions (sliceEnergy X g hg) (power X) i = 1 := by
    simp only [fractions,←sum_div,slice_total,div_self he]
  have hn : power A * power B / ↑(k+1:ℕ) ≠ 0 := by positivity
  rw [if_neg hn,if_neg (not_or.mpr ⟨hx,hy⟩),centered_dot_eq _ _ hgp (hpx A hx) (hpx B hy)]
  simp only [Option.map_some,Option.some.injEq,fractions,div_mul_div_comm,←sum_div]
  have hh : ((k+1:ℕ):ℚ) = (g:ℚ) * ↑((k+1)/g:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hg).symm
  rw [hh]
  field_simp
  ring

end Atlas.Preconditioning.Fold.Structured
