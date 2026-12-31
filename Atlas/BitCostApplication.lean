import Atlas.BitCostProfile

/-!
# Instantiations on actual solver values

The precision network wires division to ceiling to binary logarithm to
increment. The rounding trace records the scalar root and one center and
one matrix snap at any admissible ellipsoid step.
-/
namespace Atlas.Discrepancy.BitCost
open Ellipsoid Matrix
open scoped Matrix

def precisionNet (w : ℕ) (x y : Fraction) : Net ℕ :=
  let a := qDiv w x y
  let b := qCeilNat w a.out
  let c := logWord w b.out
  let d := addWith w c.out 0 true
  ⟨d.out,a.gates+b.gates+c.gates+d.gates⟩

def precisionPrice (w : ℕ) :=
  timesPrice w + (ceilPrice w+4*(w+1)) + logPrice w w + 5*w

theorem precision_price_le (w : ℕ) : precisionPrice w ≤ allowance w := by
  unfold precisionPrice allowance
  omega

variable {I P : Type} [Fintype I] [Fintype P]

theorem precision_net_spec (D : Data I P) (η : ℚ) (B A w : ℕ)
    (hd : encoded B D) (hη : sized A η)
    (hw : capBits (Fintype.card I) (Fintype.card P) B + A + 1 ≤ w) :
    let z := precisionNet w (qEncode (capQ D)) (qEncode η)
    z.out = precisionBits D η ∧ z.gates = precisionPrice w := by
  obtain ⟨u,v⟩ := size_setup D η B A hd hη
  have h : capBits (Fintype.card I) (Fintype.card P) B + A ≤ w-1 := by omega
  have hf {x : ℚ} (hx : sized (w-1) x) : fits w x := by
    have hh := guard_bit hx
    rwa [show w-1+1=w by omega] at hh
  have hd' := hf (sized_mono (le_trans (Nat.le_add_right _ _) h) (size_cap D B hd))
  have hη' := hf (sized_mono (le_trans (Nat.le_add_left _ _) h) hη)
  have hl := (mag_fits v).trans_le (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨e₁,c₁⟩ := q_div_spec w hd' hη'
  obtain ⟨e₂,c₂⟩ := q_ceil_nat_spec w (hf (sized_mono h u))
  obtain ⟨e₃,c₃⟩ := log_spec w hl
  obtain ⟨e₄,c₄⟩ := addWith_spec w ((Nat.log2_le_self _).trans_lt hl)
    (by positivity : 0 < 2^w) true
  simp only [precisionNet,precisionPrice,precisionBits,e₁,c₁,e₂,c₂,e₃,c₃,e₄,c₄,
    add_zero,Bool.toNat_true,and_self]

theorem precision_setup (D : Data I P) (η : ℚ) (B E A : ℕ)
    (hd : encoded B D) (hη : sized A η) :
    let w := widthFor (Fintype.card I) (Fintype.card P) B E A
    let z := precisionNet w (qEncode (capQ D)) (qEncode η)
    z.out = precisionBits D η ∧ z.gates ≤ allowance w := by
  intro w z
  have hw : capBits (Fintype.card I) (Fintype.card P) B + A + 1 ≤ w := by
    apply Nat.succ_le_succ
    apply width_mem
    simp [ports,setupPorts]
  obtain ⟨e,g⟩ := precision_net_spec D η B A w hd hη hw
  exact ⟨e,g.le.trans (precision_price_le _)⟩

def roundingCalls (s : State I) (g : I → ℚ) (k : ℕ) (i j : I) : List Op :=
  let t := delta (Fintype.card I)
  let h := grid (Fintype.card I) k
  let a := s.matrix *ᵥ g
  let q := g ⬝ᵥ a
  let v := (approxRoot q)⁻¹ • a
  [.approx q, .roundGrid h (s.center i - t * v i),
    .roundGrid h ((1+16*t^2)*s.matrix i j - t*(v i * v j))]

variable [LinearOrder I]

theorem rounding_legal (D : Data I P) (s : State I) (k B E A : ℕ)
    (hd : encoded (faceWidth (Fintype.card I) B) D)
    (hk : k ≤ limit (Fintype.card I) (Fintype.card P) B E)
    (hb : boundedState s k) (i j : I) :
    ∀ o ∈ roundingCalls s (cutQ D s.center) k i j,
      legal (widthFor (Fintype.card I) (Fintype.card P) B E A) o := by
  let n := Fintype.card I
  let p := Fintype.card P
  let X := faceWidth n B
  let T := limit n p B E
  let S := startBits n p B E
  let G := cutBits n p X S
  let w := widthFor n p B E A
  have hf {x : ℚ} {m : ℕ} (hm : m ∈ passPorts n p X T S G) (hx : sized m x) :
      fits w x := by
    apply port_fits _ hx
    exact List.mem_append_left _ (List.mem_append_right _ hm)
  have hs : stateBits n k ≤ S := by
    change stateBits n k ≤ stateBits n T
    have h : k ≤ T := hk
    unfold stateBits
    omega
  have hgrid : gridBits n k ≤ gridBits n T := by
    have h : k ≤ T := hk
    unfold gridBits
    omega
  obtain ⟨hc,hQ⟩ := state_size s k hb
  have h0 := fun i => sized_mono hs (hc i)
  have h1 := fun i j => sized_mono hs (hQ i j)
  have hg := size_cut D s.center X S hd h0
  obtain ⟨_,hq,_,_,_,_,hh,_,hc',hQ',_,_⟩ := update_widths s k S G _ h0 h1 hg
  have hq' := hf (by simp [passPorts,n]) hq
  have hh' := hf (by simp [passPorts,n]) (sized_mono hgrid hh)
  have hci := hf (by simp [passPorts,n]) (hc' i)
  have hQij := hf (by simp [passPorts,n]) (hQ' i j)
  intro o ho
  simp only [roundingCalls,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact hq'
  · exact ⟨hh',hci⟩
  · exact ⟨hh',hQij⟩


theorem rounding_spec (D : Data I P) (s : State I) (k B E A : ℕ)
    (hd : encoded (faceWidth (Fintype.card I) B) D)
    (hk : k ≤ limit (Fintype.card I) (Fintype.card P) B E)
    (hb : boundedState s k) (i j : I) :
    let w := widthFor (Fintype.card I) (Fintype.card P) B E A
    let g := cutQ D s.center
    let z := advanceGrid k s g
    let calls := roundingCalls s g k i j
    outputs w calls =
      [.fraction (qEncode (approxRoot (g ⬝ᵥ s.matrix *ᵥ g))),
       .fraction (qEncode (z.center i)), .fraction (qEncode (z.matrix i j))] ∧
    gateBill w calls ≤ 3 * allowance w := by
  intro w g z calls
  obtain ⟨e,_,u⟩ := trace_spec w calls (rounding_legal D s k B E A hd hk hb i j)
  refine ⟨e.trans ?_,u⟩
  simp only [calls,roundingCalls,z,advanceGrid,table_eq,tabMatrix_apply,
    List.map_cons,List.map_nil,reference]

variable [LinearOrder P]

def pivotNet (w : ℕ) (a b c d : Fraction) : Net Fraction :=
  let q := qDiv w a b
  let r := qMul w q.out c
  let z := qSub w d r.out
  ⟨z.out,q.gates+r.gates+z.gates⟩

theorem pivot_net_spec {D F : Data I P} (B E A : ℕ)
    (hd : encoded B D) (hr : PivotReach D F) (i k : I) (j l : P) :
    let w := widthFor (Fintype.card I) (Fintype.card P) B E A
    let z := pivotNet w (qEncode (F.rows k j)) (qEncode (F.rows i j))
      (qEncode (F.rows i l)) (qEncode (F.rows k l))
    z.out = qEncode ((eliminateQ F i j).rows k l) ∧
      z.gates = timesPrice w + timesPrice w + minusPrice w := by
  intro w z
  have f (i : I) (j : P) : fits w (F.rows i j) := by
    apply port_fits _ ((pivot_size hd hr).1 i j)
    simp [ports,postPorts]
  obtain ⟨h₁,h₂,_⟩ := pivot_arithmetic_size hd hr i j k l
  have a : fits w (F.rows k j / F.rows i j) := by
    apply port_fits _ h₁
    simp [ports,postPorts]
  have b : fits w (F.rows k j / F.rows i j * F.rows i l) := by
    apply port_fits _ h₂
    simp [ports,postPorts]
  obtain ⟨e₁,g₁⟩ := q_div_spec w (f k j) (f i j)
  obtain ⟨e₂,g₂⟩ := q_mul_spec w a (f i l)
  obtain ⟨e₃,g₃⟩ := q_sub_spec w (f k l) b
  simp only [z,pivotNet,pivot_entry,e₁,g₁,e₂,g₂,e₃,g₃,and_self]

theorem heavy_row_spec (D : Data I P) (ε : ℚ) (B E A : ℕ)
    (hd : encoded B D) (ha : sized A ε) (i : I) :
    let w := widthFor (Fintype.card I) (Fintype.card P) B E A
    let z := qLess w (qEncode (thresholdQ D ε)) (qEncode (∑ j, (D.rows i j)^2))
    (z.out = true ↔ i ∈ heavyQ D ε) ∧ z.gates = minusPrice w := by
  intro w z
  obtain ⟨h,ht⟩ := threshold_widths D ε B A hd ha
  have a : fits w (thresholdQ D ε) := by
    apply port_fits _ ht
    simp [ports,setupPorts]
  have b : fits w (∑ j, (D.rows i j)^2) := by
    apply port_fits _ (h i)
    simp [ports,setupPorts]
  obtain ⟨e,g⟩ := q_less_spec w a b
  exact ⟨by simp [z,e,heavyQ],g⟩

end Atlas.Discrepancy.BitCost
