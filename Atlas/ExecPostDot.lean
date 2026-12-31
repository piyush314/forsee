import Atlas.ExecPostRank
/-! Dot product traces include every partial sum, even when a factor
vanishes. The reverse substitution executes only on successful pivots. -/
namespace Atlas.Discrepancy.Execution.Post
open Ellipsoid BitCost Finset
variable {I P : Type*} [Fintype I] [Fintype P] [LinearOrder I] [LinearOrder P]
variable {w a b B : ℕ}

def innerList (x y : I → ℚ) : List I → ℚ × List Op
  | [] => (0,[])
  | i::s =>
    let z := innerList x y s
    let v := x i * y i
    (v + z.1,z.2 ++ [.times (x i) (y i),.plus v z.1])

omit [Fintype I] [LinearOrder I] in
theorem inner_list (x y : I → ℚ) (s : List I) :
    (innerList x y s).1 = (s.map (fun i => x i*y i)).sum ∧
    (innerList x y s).2.length = 2*s.length := by
  induction s with
  | nil => simp [innerList]
  | cons i s ih =>
    simp only [innerList,ih.1,List.map_cons,List.sum_cons,List.length_append,ih.2,
      List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩

def innerRun (x y : I → ℚ) := innerList x y (enumeration I)

theorem inner_eq (x y : I → ℚ) : (innerRun x y).1 = ∑ i, x i*y i := by
  rw [innerRun,(inner_list _ _ _).1,enumeration,←List.sum_toFinset _
    (sort_nodup _ _),sort_toFinset]

theorem inner_len (x y : I → ℚ) : (innerRun x y).2.length = 2*Fintype.card I := by
  rw [innerRun,(inner_list _ _ _).2,enum_length]

omit [Fintype I] [LinearOrder I] in
theorem inner_safe_aux {x y : I → ℚ} (s : List I) (hx : ∀ i, sized a (x i))
    (hy : ∀ i, sized b (y i)) :
    sized (s.length*(a+b+1)) (innerList x y s).1 ∧
    (∀ m, s.length*(a+b+1) ≤ m → Within m (innerList x y s).2) := by
  induction s with
  | nil => exact ⟨zero_size _,fun _ _ => within_nil⟩
  | cons i s ih =>
    rw [List.length_cons,Nat.succ_mul,innerList]
    dsimp only
    have h := size_mul (hx i) (hy i)
    refine ⟨sized_mono (by omega) (size_add h ih.1), fun m hm =>
      (ih.2 m (by omega)).append ?_⟩
    simp only [within_cons,legal,within_nil,and_true]
    exact ⟨⟨fits_of (hx i) (by omega),fits_of (hy i) (by omega)⟩,
      fits_of h (by omega),fits_of ih.1 (by omega)⟩

theorem inner_safe {x y : I → ℚ} (hx : ∀ i, sized a (x i)) (hy : ∀ i, sized b (y i))
    (hw : Fintype.card I * (a+b+1) ≤ w) : Within w (innerRun x y).2 :=
  (inner_safe_aux (enumeration I) hx hy).2 _ (by rwa [enum_length])

def reverseRun (D : Data I P) (i : I) (j : P) (h : I → ℚ) : (I → ℚ) × List Op :=
  let z := innerRun h (fun k => D.rows k j)
  let q := z.1 / D.rows i j
  (Function.update h i (-q),z.2 ++ [.quot z.1 (D.rows i j),.negate q])

omit [Fintype P] [LinearOrder P] in
theorem reverse_eq (D : Data I P) (i : I) (j : P) (h : I → ℚ) :
    (reverseRun D i j h).1 = backQ D i j h := by
  simp only [reverseRun,backQ,inner_eq]

omit [Fintype P] [LinearOrder P] in
theorem reverse_len (D : Data I P) (i : I) (j : P) (h : I → ℚ) :
    (reverseRun D i j h).2.length = 2*Fintype.card I + 2 := by
  simp only [reverseRun,List.length_append,inner_len]; rfl

omit [Fintype P] [LinearOrder P] in
theorem reverse_safe {D : Data I P} (i : I) (j : P) {h : I → ℚ}
    (hd : encoded b D) (hx : ∀ k, sized a (h k))
    (hw : Fintype.card I*(a+b+1)+b ≤ w) : Within w (reverseRun D i j h).2 := by
  have hy (k : I) := hd.1 k j
  have hz := size_sum_all _ (fun k => size_mul (hx k) (hy k))
  refine (inner_safe hx hy (by omega)).append ?_
  simp only [within_cons,within_nil,and_true,legal,inner_eq]
  exact ⟨⟨fits_of hz (by omega),fits_of (hy i) (by omega)⟩,fits_of (size_div hz (hy i)) hw⟩

def gaussRun : List I → Data I P → (I → ℚ) × List Op
  | [],_ => (0,[])
  | i::s,D =>
    let test := pivotTests D i
    if h : (pivotsQ D i).Nonempty then
      let j := (pivotsQ D i).min' h
      let z := gaussRun s (eliminateQ D i j)
      let r := reverseRun D i j (table z.1)
      (r.1,test ++ elimOps D i j ++ z.2 ++ r.2)
    else (Function.update 0 i 1,test)

theorem gauss_run_spec (s : List I) (D : Data I P) :
    (gaussRun s D).1 = gaussQ s D ∧
    (gaussRun s D).2.length ≤ s.length*pivotCharge (Fintype.card I) (Fintype.card P) := by
  induction s generalizing D with
  | nil => simp [gaussRun,gaussQ]
  | cons i s ih =>
    rw [gaussRun,gaussQ,List.length_cons,Nat.succ_mul]
    dsimp only
    split
    · next h =>
      let j := (pivotsQ D i).min' h
      have c := ih (eliminateQ D i j)
      have d := elim_length D i j
      simp only [reverse_eq,c.1,List.length_append,pivotTests_length,reverse_len]
      refine ⟨by rw [c.1],?_⟩
      change Fintype.card P + (elimOps D i j).length + (gaussRun s (eliminateQ D i j)).2.length +
        (2*Fintype.card I+2) ≤ _
      unfold pivotCharge rankCharge at *
      omega
    · simp only [pivotTests_length]
      exact ⟨trivial,by unfold pivotCharge rankCharge;omega⟩

def gaussCostBits (n p B : ℕ) :=
  let M := pivotBits n p B
  3*M + n*(eliminationBits n p B + M + 1) + M

theorem gauss_run_legal {D F : Data I P} (hd : encoded B D) (hr : PivotReach D F)
    (s : List I) (hs : s.length ≤ Fintype.card I)
    (hw : gaussCostBits (Fintype.card I) (Fintype.card P) B ≤ w) :
    Within w (gaussRun s F).2 := by
  induction s generalizing F with
  | nil => exact within_nil
  | cons i s ih =>
    rw [List.length_cons] at hs
    have h := pivot_size hd hr
    unfold gaussCostBits at hw
    dsimp only at hw
    have ht := pivotTests_legal i h (show pivotBits (Fintype.card I) (Fintype.card P) B ≤ w by omega)
    rw [gaussRun]
    dsimp only
    split
    · next hp =>
      let j := (pivotsQ F i).min' hp
      have e := hr.step i j (mem_filter.mp (min'_mem _ hp)).2
      have hz := ih e (by omega)
      refine ((ht.append (elim_legal i j h (by omega))).append hz).append ?_
      rw [table_eq,(gauss_run_spec _ _).1]
      exact reverse_safe i j h (gauss_width hd e s (by omega)) (by omega)
    · exact ht

end Atlas.Discrepancy.Execution.Post
