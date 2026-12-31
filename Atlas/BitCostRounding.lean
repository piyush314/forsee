import Atlas.BitCostRational

/-! Comparisons, signed quotient rounding and the fractional reciprocal.
The floor network increments the unsigned quotient exactly for a negative
dividend with nonzero remainder. -/
namespace Atlas.Discrepancy.BitCost

def qLess (n : ℕ) (x y : Fraction) : Net Bool :=
  let t := qSub n x y
  ⟨t.out.1.neg,t.gates⟩

theorem q_less_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let r := qLess n (qEncode x) (qEncode y)
    r.out=decide (x<y) ∧ r.gates=minusPrice n := by
  obtain ⟨h,g⟩ := q_sub_spec n hx hy
  simp only [qLess,h,g,and_true]
  change decide ((x-y).num < 0) = _
  simp [Rat.num_neg,sub_neg]

def qLe (n : ℕ) (x y : Fraction) : Net Bool :=
  let t := qLess n y x
  let z := bn t.out
  ⟨z.out,t.gates+z.gates⟩

theorem q_le_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let r := qLe n (qEncode x) (qEncode y)
    r.out=decide (x≤y) ∧ r.gates=minusPrice n+1 := by
  obtain ⟨h,g⟩ := q_less_spec n hy hx
  by_cases e : y < x
  · simp [qLe,h,g,bn,e,not_le.mpr e]
  simp [qLe,h,g,bn,e,le_of_not_gt e]

def qSame (n : ℕ) (x y : Fraction) : Net Bool :=
  let l := qLe n x y
  let u := qLe n y x
  let z := ba l.out u.out
  ⟨z.out,l.gates+u.gates+z.gates⟩

theorem q_same_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let r := qSame n (qEncode x) (qEncode y)
    r.out=decide (x=y) ∧ r.gates=minusPrice n+1+(minusPrice n+1)+1 := by
  obtain ⟨h,g⟩ := q_le_spec n hx hy
  obtain ⟨h',g'⟩ := q_le_spec n hy hx
  simp [qSame,ba,h,h',g,g',le_antisymm_iff]

def qMin (n : ℕ) (x y : Fraction) : Net Fraction :=
  let s := qLe n x y
  let a := mux s.out x.1.neg y.1.neg
  let b := selectWord n s.out x.1.mag y.1.mag
  let d := selectWord n s.out x.2 y.2
  ⟨(⟨a.out,b.out⟩,d.out),s.gates+a.gates+b.gates+d.gates⟩

def minPrice (n : ℕ) := minusPrice n+1+4+4*n+4*n

theorem q_min_spec (n : ℕ) {x y : ℚ} (hx : fits n x) (hy : fits n y) :
    let r := qMin n (qEncode x) (qEncode y)
    r.out=qEncode (min x y) ∧ r.gates=minPrice n := by
  obtain ⟨h,g⟩ := q_le_spec n hx hy
  let s := (qLe n (qEncode x) (qEncode y)).out
  obtain ⟨ha,ga⟩ := mux_spec s (qEncode x).1.neg (qEncode y).1.neg
  obtain ⟨hb,gb⟩ := select_spec n s (a:=(qEncode x).1.mag) (b:=(qEncode y).1.mag) hx.1 hy.1
  obtain ⟨hd,gd⟩ := select_spec n s (a:=(qEncode x).2) (b:=(qEncode y).2) hx.2 hy.2
  unfold qMin
  dsimp only
  rw [ha,ga,hb,gb,hd,gd,g]
  by_cases hp : x≤y
  · simp [s,h,hp,min_eq_left hp,minPrice]
  simp [s,h,hp,min_eq_right (le_of_not_ge hp),minPrice]

def quotientMag (s : SWord) (d : ℕ) :=
  s.mag/d + (s.neg && decide (0<s.mag%d)).toNat

theorem quotient_sign (s : SWord) (d : ℕ) (hd : 0<d) :
    SWord.val ⟨s.neg,quotientMag s d⟩ = s.val / (d:ℤ) := by
  have hp : (d:ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hd)
  simp only [SWord.val,quotientMag]
  cases s.neg
  · simp [Int.ofNat_ediv]
  · simp only [Bool.true_and,if_true,Int.neg_ediv,Int.natCast_dvd_natCast,hp,
      Nat.dvd_iff_mod_eq_zero]
    by_cases h : s.mag%d=0
    · simp [h,Int.ofNat_ediv]
    simp [h,Nat.pos_of_ne_zero h,Int.ofNat_ediv]
    ring

def floorWord (n : ℕ) (s : SWord) (d : ℕ) : Net SWord :=
  let z := divWord n s.mag d
  let nz := positiveWord n z.out.2
  let correction := ba s.neg nz.out
  let a := addWith n z.out.1 0 correction.out
  let flag := positiveWord (n+1) a.out
  let b := ba s.neg flag.out
  ⟨⟨b.out,a.out⟩,z.gates+nz.gates+correction.gates+a.gates+flag.gates+b.gates⟩

def floorPrice (n : ℕ) := divPrice n n+7*n+1+5*n+7*(n+1)+1

theorem floor_word_spec (n : ℕ) (s : SWord) (d : ℕ)
    (hs : s.mag < 2^n) (hd : d < 2^n) (hp : 0<d) :
    let z := floorWord n s d
    z.out=sEncode (s.val/(d:ℤ)) ∧ z.out.mag<2^(n+1) ∧ z.gates=floorPrice n := by
  obtain ⟨h,g⟩ := div_spec n hs hd hp
  obtain ⟨hm,gm⟩ := positive_spec n ((Nat.mod_lt _ hp).trans hd : s.mag%d < 2^n)
  have hq := (Nat.div_le_self s.mag d).trans_lt hs
  obtain ⟨ha,ga⟩ := addWith_spec _ hq (by positivity : 0 < 2^n) (s.neg && decide (0<s.mag%d))
  have bound : quotientMag s d < 2^(n+1) := by
    unfold quotientMag;rw [pow_succ]
    cases s.neg && decide (0<s.mag%d) <;> simp <;> omega
  obtain ⟨hf,gf⟩ := positive_spec _ bound
  rw [← quotient_sign s d hp,encode_after_sign]
  unfold quotientMag at hf gf bound ⊢
  simp only [floorWord,h,g,hm,gm,ba,ha,ga,add_zero,hf,gf,bound,floorPrice,and_self]

def qFloor (n : ℕ) (x : Fraction) := floorWord n x.1 x.2

theorem q_floor_spec (n : ℕ) {x : ℚ} (hx : fits n x) :
    let z := qFloor n (qEncode x)
    z.out=sEncode ⌊x⌋ ∧ z.out.mag < 2^(n+1) ∧ z.gates=floorPrice n := by
  simpa only [qFloor,qEncode,encode_val,Rat.floor_def] using
    floor_word_spec n (sEncode x.num) _ hx.1 hx.2 x.den_pos

def qCeil (n : ℕ) (x : Fraction) : Net SWord :=
  let a := qNeg n x
  let b := qFloor n a.out
  let c := negateWord (n+1) b.out
  ⟨c.out,a.gates+b.gates+c.gates⟩

def ceilPrice (n : ℕ) := negPrice n+floorPrice n+negPrice (n+1)

theorem q_ceil_spec (n : ℕ) {x : ℚ} (hx : fits n x) :
    let z := qCeil n (qEncode x)
    z.out=sEncode ⌈x⌉ ∧ z.out.mag < 2^(n+1) ∧ z.gates=ceilPrice n := by
  obtain ⟨h,g⟩ := q_neg_spec n hx
  obtain ⟨hb,bound,gb⟩ := q_floor_spec n (fits_neg hx)
  obtain ⟨hc,gc⟩ := negate_word_spec _ _ bound
  unfold qCeil
  dsimp only
  rw [h,g,gb,hc,gc]
  rw [hb,encode_val,Int.floor_neg,neg_neg]
  simp only [true_and,ceilPrice,and_true]
  rw [hb,Int.floor_neg] at bound
  simpa only [sEncode,Int.natAbs_neg] using bound

def qCeilNat (n : ℕ) (x : Fraction) : Net ℕ :=
  let z := qCeil n x
  let a := selectWord (n+1) z.out.neg 0 z.out.mag
  ⟨a.out,z.gates+a.gates⟩

theorem q_ceil_nat_spec (n : ℕ) {x : ℚ} (hx : fits n x) :
    let z := qCeilNat n (qEncode x)
    z.out=⌈x⌉₊ ∧ z.gates=ceilPrice n + 4*(n+1) := by
  obtain ⟨h,b,g⟩ := q_ceil_spec n hx
  obtain ⟨h',g'⟩ := select_spec _ (qCeil n (qEncode x)).out.neg (by positivity : 0<2^(n+1)) b
  unfold qCeilNat
  dsimp only
  rw [h',g',h,g,← Int.ceil_toNat]
  simp only [sEncode,decide_eq_true_eq,and_true]
  split <;> omega

def qInverse (n : ℕ) (x : Fraction) := qDiv n (qEncode 1) x

theorem q_inverse_spec (n : ℕ) {x : ℚ} (hx : fits n x) :
    let z := qInverse n (qEncode x)
    z.out=qEncode x⁻¹ ∧ z.gates=timesPrice n := by
  have h : fits n 1 := by
    have he : 1 < 2^n := one_lt_pow₀ (by decide) (fits_pos hx).ne'
    simpa only [fits,Rat.num_one,Int.natAbs_one,Rat.den_one,and_self] using he
  simpa only [qInverse,one_div] using q_div_spec n h hx

end Atlas.Discrepancy.BitCost
