import Atlas.BitCostNormalize

/-! Networks on sign-magnitude fractions. All outputs are canonical
encodings of Lean rational values. The input wire width n includes one
guard bit beyond the exponent used by Ellipsoid.sized. -/
namespace Atlas.Discrepancy.BitCost

def fits (n : ℕ) (x : ℚ) := x.num.natAbs < 2^n ∧ x.den < 2^n

theorem guard_bit {n : ℕ} {x : ℚ} (h : Ellipsoid.sized n x) : fits (n+1) x :=
  ⟨mag_fits h.1,mag_fits h.2⟩

theorem fits_pos {n : ℕ} {x : ℚ} (hx : fits n x) : 0 < n := by
  have h := hx.2
  have h' := x.den_pos
  by_contra! hz
  rw [show n=0 by omega,pow_zero] at h
  omega

theorem raw_normal {s : SWord} {d : ℕ} (hd : d ≠ 0) :
    rawValue s d = Rat.normalize s.val d hd := by
  rw [Rat.normalize_eq_mkRat,← Rat.divInt_ofNat,Rat.divInt_eq_div,Int.cast_natCast]
  rfl

def qAdd (n : ℕ) (x y : Fraction) : Net Fraction :=
  let a := sMul n x.1 (positiveSign y.2)
  let b := sMul n y.1 (positiveSign x.2)
  let c := sAdd (n+n) a.out b.out
  let d := mulWord n x.2 y.2
  let q := normalizeWord (n+n+1) c.out d.out
  ⟨q.out,a.gates+b.gates+c.gates+d.gates+q.gates⟩

def plusPrice (n : ℕ) :=
  (mulPrice n n+1)+(mulPrice n n+1)+sAddPrice (n+n)+mulPrice n n+normalizePrice (n+n+1)

theorem q_add_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let r := qAdd n (qEncode x) (qEncode y)
    r.out=qEncode (x+y) ∧ r.gates=plusPrice n := by
  have a := s_mul_spec n (sEncode x.num) (positiveSign y.den) hx.1 hy.2
  have b := s_mul_spec n (sEncode y.num) (positiveSign x.den) hy.1 hx.2
  have c := s_add_spec _ _ _ a.2.1 b.2.1
  have d := mul_spec n hx.2 hy.2
  have hd : (mulWord n x.den y.den).out < 2^(n+n+1) := by
    rw [d.1,pow_succ,pow_add]
    have := Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2
    omega
  have q := normalize_spec _ (Nat.succ_pos _) _ _ c.2.1 hd
  simp only [qAdd,qEncode]
  rw [q.1,q.2,c.2.2,a.2.2,b.2.2,d.2,d.1,raw_normal (Nat.mul_ne_zero x.den_nz y.den_nz)]
  simp only [c.1,a.1,b.1,encode_val,positive_val,Rat.add_def,qEncode,plusPrice,and_self]

def qMul (n : ℕ) (x y : Fraction) : Net Fraction :=
  let p := sMul n x.1 y.1
  let d := mulWord n x.2 y.2
  let q := normalizeWord (n+n) p.out d.out
  ⟨q.out,p.gates+d.gates+q.gates⟩

def timesPrice (n : ℕ) := mulPrice n n+1+mulPrice n n+normalizePrice (n+n)

theorem q_mul_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let r := qMul n (qEncode x) (qEncode y)
    r.out=qEncode (x*y) ∧ r.gates=timesPrice n := by
  have h := fits_pos hx
  have p := s_mul_spec n (sEncode x.num) (sEncode y.num) hx.1 hy.1
  have d := mul_spec n hx.2 hy.2
  have hd : (mulWord n x.den y.den).out < 2^(n+n) := by
    rw [d.1,pow_add];exact Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2
  have q := normalize_spec _ (by omega : 0 < n+n) _ _ p.2.1 hd
  simp only [qMul,qEncode]
  rw [q.1,q.2,p.2.2,d.2,d.1,raw_normal (Nat.mul_ne_zero x.den_nz y.den_nz)]
  simp only [p.1,encode_val,Rat.mul_def,qEncode,timesPrice,and_self]

def swapFraction (y : Fraction) : Fraction := (⟨y.1.neg,y.2⟩,y.1.mag)

theorem swap_value (y : Fraction) : rawValue (swapFraction y).1 (swapFraction y).2 =
    (rawValue y.1 y.2)⁻¹ := by
  simp only [rawValue,swapFraction,SWord.val]
  cases y.1.neg <;> simp [inv_div,div_neg,neg_div]

def qDiv (n : ℕ) (x y : Fraction) := qMul n x (swapFraction y)

theorem q_div_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let r := qDiv n (qEncode x) (qEncode y)
    r.out=qEncode (x/y) ∧ r.gates=timesPrice n := by
  let v := swapFraction (qEncode y)
  have h := fits_pos hx
  have p := s_mul_spec n (qEncode x).1 v.1 hx.1 hy.2
  have d := mul_spec (x:=(qEncode x).2) (y:=v.2) n hx.2 hy.1
  have hd : (mulWord n (qEncode x).2 v.2).out < 2^(n+n) := by
    rw [d.1,pow_add];exact Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.1
  have q := normalize_spec _ (by omega : 0 < n+n) _ _ p.2.1 hd
  simp only [qDiv,qMul]
  rw [q.1,q.2,p.2.2,d.2,d.1]
  refine ⟨congrArg qEncode ?_,rfl⟩
  have e := swap_value (qEncode y)
  rw [read_encoded] at e
  rw [div_eq_mul_inv,← e]
  conv => rhs; lhs; rw [← read_encoded x]
  rw [rawValue,rawValue,rawValue,p.1,Nat.cast_mul,Int.cast_mul,div_mul_div_comm]

def negateWord (n : ℕ) (s : SWord) : Net SWord :=
  let f := bn s.neg
  let nz := positiveWord n s.mag
  let z := ba f.out nz.out
  ⟨⟨z.out,s.mag⟩,f.gates+nz.gates+z.gates⟩

def negPrice (n : ℕ) := 1+7*n+1

theorem negate_word_spec (n : ℕ) (s : SWord) (h : s.mag < 2^n) :
    (negateWord n s).out = sEncode (-s.val) ∧ (negateWord n s).gates=negPrice n := by
  obtain ⟨he,hg⟩ := positive_spec n h
  rw [← flip_sign]
  simp only [negateWord,ba,bn,he,hg,flipSign,encode_after_sign,negPrice,and_self]

def qNeg (n : ℕ) (x : Fraction) : Net Fraction :=
  let z := negateWord n x.1
  ⟨(z.out,x.2),z.gates⟩

theorem q_neg_spec (n : ℕ) {x : ℚ} (hx : fits n x) :
    (qNeg n (qEncode x)).out = qEncode (-x) ∧ (qNeg n (qEncode x)).gates=negPrice n := by
  obtain ⟨he,hg⟩ := negate_word_spec n (sEncode x.num) hx.1
  simp only [qNeg,qEncode,he,hg,encode_val]
  simp

theorem fits_neg {n : ℕ} {x : ℚ} (hx : fits n x) : fits n (-x) := by
  simpa [fits] using hx

def qSub (n : ℕ) (x y : Fraction) : Net Fraction :=
  let z := qNeg n y
  let r := qAdd n x z.out
  ⟨r.out,z.gates+r.gates⟩

def minusPrice (n : ℕ) := negPrice n + plusPrice n

theorem q_sub_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let r := qSub n (qEncode x) (qEncode y)
    r.out = qEncode (x-y) ∧ r.gates = minusPrice n := by
  obtain ⟨he,hg⟩ := q_neg_spec n hy
  obtain ⟨hf,hk⟩ := q_add_spec n hx (fits_neg hy)
  simp only [qSub,he,hg,hf,hk,minusPrice,sub_eq_add_neg,and_self]

def qAbsolute (x : Fraction) : Net Fraction := ⟨(positiveSign x.1.mag,x.2),0⟩

theorem q_abs_spec (x : ℚ) : (qAbsolute (qEncode x)).out = qEncode |x| := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h]
    simp [qAbsolute,qEncode,sEncode,positiveSign,Rat.num_neg,not_lt_of_ge h]
  rw [abs_of_neg h]
  simp [qAbsolute,qEncode,sEncode,positiveSign,Rat.num_neg,h.le]

end Atlas.Discrepancy.BitCost
