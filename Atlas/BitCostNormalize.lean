import Atlas.BitCostSigned

/-! Canonical reduced sign-magnitude fractions. A zero denominator maps to
zero, agreeing with Lean's totalized field division. The network constructs
the actual reduced numerator, canonical sign and positive denominator. -/
namespace Atlas.Discrepancy.BitCost

abbrev Fraction := SWord × ℕ
def qEncode (x : ℚ) : Fraction := (sEncode x.num,x.den)
def rawValue (s : SWord) (d : ℕ) : ℚ := (s.val:ℚ)/(d:ℚ)

theorem read_encoded (r : ℚ) : rawValue (qEncode r).1 (qEncode r).2 = r := by
  simp only [qEncode,rawValue,encode_val,Rat.num_div_den]

theorem signed_exact_quot (s : SWord) (k : ℕ) (hk : k ∣ s.mag) :
    SWord.val ⟨s.neg,s.mag/k⟩ = s.val/(k:ℤ) := by
  have h : (k:ℤ) ∣ (s.mag:ℤ) := by exact_mod_cast hk
  unfold SWord.val
  split
  · rw [Int.neg_ediv,if_pos h,Int.ofNat_ediv,sub_zero]
  exact Int.ofNat_ediv _ _

theorem normalization_formula (s : SWord) (d : ℕ) (hd : 0 < d) :
    let g := s.mag.gcd d
    qEncode (rawValue s d) = (⟨s.neg && decide (0<s.mag/g),s.mag/g⟩,d/g) := by
  have h : rawValue s d = Rat.normalize s.val d hd.ne' := by
    rw [Rat.normalize_eq_mkRat,← Rat.divInt_ofNat,Rat.divInt_eq_div,Int.cast_natCast]
    rfl
  rw [h,Rat.normalize_eq]
  simp only [qEncode,val_abs,← signed_exact_quot s _ (Nat.gcd_dvd_left s.mag d),encode_after_sign]

def normPositive (n : ℕ) (s : SWord) (d : ℕ) : Net Fraction :=
  let g := gcdWord n s.mag d
  let num := divWord n s.mag g.out
  let den := divWord n d g.out
  let nz := positiveWord n num.out.1
  let sign := ba s.neg nz.out
  ⟨(⟨sign.out,num.out.1⟩,den.out.1),g.gates+num.gates+den.gates+nz.gates+sign.gates⟩

def positivePrice (n : ℕ) := gcdPrice n + divPrice n n + divPrice n n + 7*n + 1

theorem norm_positive_spec (n : ℕ) (s : SWord) (d : ℕ)
    (hs : s.mag < 2^n) (hd : d < 2^n) (hp : 0 < d) :
    (normPositive n s d).out = qEncode (rawValue s d) ∧
    (normPositive n s d).gates = positivePrice n := by
  have hg := gcd_spec n hs hd
  have gp := Nat.gcd_pos_of_pos_right s.mag hp
  have gl := (Nat.le_of_dvd hp (Nat.gcd_dvd_right s.mag d)).trans_lt hd
  have h1 := div_spec n hs gl gp
  have h2 := div_spec n hd gl gp
  have h3 := positive_spec n ((Nat.div_le_self s.mag (s.mag.gcd d)).trans_lt hs)
  simp only [normPositive,hg.1,hg.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,ba,positivePrice,
    normalization_formula s d hp,and_self]

def normalizeWord (n : ℕ) (s : SWord) (d : ℕ) : Net Fraction :=
  let nz := positiveWord n d
  let a := selectWord n nz.out s.mag 0
  let b := selectWord n nz.out d 1
  let q := normPositive n ⟨s.neg,a.out⟩ b.out
  ⟨q.out,nz.gates+a.gates+b.gates+q.gates⟩

def normalizePrice (n : ℕ) := 7*n + 4*n + 4*n + positivePrice n

theorem normalize_spec (n : ℕ) (hn : 0<n) (s : SWord) (d : ℕ)
    (hs : s.mag < 2^n) (hd : d < 2^n) :
    (normalizeWord n s d).out=qEncode (rawValue s d) ∧
    (normalizeWord n s d).gates=normalizePrice n := by
  have one : 1 < 2^n := one_lt_pow₀ (by decide) hn.ne'
  have h := positive_spec n hd
  have h1 := select_spec n (positiveWord n d).out hs (by positivity : 0 < 2^n)
  have h2 := select_spec n (positiveWord n d).out hd one
  unfold normalizeWord
  dsimp only
  rw [h1.1,h2.1,h1.2,h2.2,h.1,h.2]
  by_cases hp : 0 < d
  · have g := norm_positive_spec n s d hs hd hp
    simp [hp,g.1,g.2,normalizePrice]
  · have g := norm_positive_spec n ⟨s.neg,0⟩ 1 (by change 0 < _;positivity) one (by decide)
    simp only [show decide (0<d) = false by simp [hp],Bool.false_eq_true,if_false,
      g.1,g.2,normalizePrice,and_true]
    simp [show d=0 by omega,rawValue,SWord.val]

end Atlas.Discrepancy.BitCost
