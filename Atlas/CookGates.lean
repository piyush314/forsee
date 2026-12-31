import Atlas.SATBase

/-! Local circuit constraints for a polynomial-size computation tableau.
Base variables occupy the even indices. The odd indices name AND gates by
their two signed inputs. Gates may be shared, even across different cells. -/
namespace Atlas.Discrepancy.BitModel.Cook

def pair (x y : ℕ) := (x+y)*(x+y)+x

theorem pair_inj {x y a b : ℕ} (h : pair x y = pair a b) : x = a ∧ y = b := by
  unfold pair at h
  have eq : x+y = a+b := by
    rcases lt_trichotomy (x+y) (a+b) with l|l|l
    · nlinarith [Nat.mul_le_mul l l]
    · exact l
    · nlinarith [Nat.mul_le_mul l l]
  rw [eq] at h
  omega

def key (x : Literal) := 2*x.1 + (if x.2 then 1 else 0)

theorem key_inj : Function.Injective key := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases a <;> cases b <;> simp [key] at * <;> omega

def base (x : Literal) : Literal := (2*x.1,x.2)
def neg (x : Literal) : Literal := (x.1,!x.2)
def aux (a b : Literal) : Literal := (2*pair (key a) (key b)+1,true)

def holds (v : ℕ → Bool) (f : Formula) := ∀ c ∈ f, clauseSat v c

theorem holds_append (v : ℕ → Bool) (f g : Formula) :
    holds v (f++g) ↔ holds v f ∧ holds v g := by
  simp only [holds,List.mem_append,or_imp,forall_and]

theorem holds_flat {A : Type} (v : ℕ → Bool) (l : List A) (f : A → Formula) :
    holds v (l.flatMap f) ↔ ∀ i ∈ l, holds v (f i) := by
  induction l with
  | nil => simp [holds]
  | cons a l ih => rw [List.flatMap_cons,holds_append,ih];simp

def requireBit (x : Literal) : Formula := [(base x,base x,base x)]

def imply4 (a b c d e : Literal) : Formula :=
  [(neg (base a),neg (base b),aux a b),
   (neg (base c),neg (base d),aux c d),
   (neg (aux a b),neg (aux c d),base e)]

def project (v : ℕ → Bool) := fun i => v (2*i)

theorem neg_ok (v : ℕ → Bool) (x : Literal) : literal v (neg x) ↔ ¬literal v x := by
  simp [literal,neg]
  cases v x.1 <;> cases x.2 <;> decide

theorem require_ok (v : ℕ → Bool) (x : Literal) :
    holds v (requireBit x) ↔ literal (project v) x := by
  simp [holds,requireBit,clauseSat,literal,project,base]

theorem imply_sound (v : ℕ → Bool) (a b c d e : Literal) (h : holds v (imply4 a b c d e))
    (ha : literal (project v) a) (hb : literal (project v) b)
    (hc : literal (project v) c) (hd : literal (project v) d) : literal (project v) e := by
  simp only [holds,imply4,List.forall_mem_cons,List.forall_mem_nil,clauseSat,neg_ok] at h
  have hab := (h.1.resolve_left (not_not.mpr ha)).resolve_left (not_not.mpr hb)
  have hcd := (h.2.1.resolve_left (not_not.mpr hc)).resolve_left (not_not.mpr hd)
  exact (h.2.2.1.resolve_left (not_not.mpr hab)).resolve_left (not_not.mpr hcd)

noncomputable section
open Classical

def extend (v : ℕ → Bool) (n : ℕ) : Bool :=
  decide ((∃ i : ℕ, n = 2*i ∧ v i = true) ∨
    ∃ a b, n = (aux a b).1 ∧ literal v a ∧ literal v b)

theorem extend_project (v : ℕ → Bool) : project (extend v) = v := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [project,extend,decide_eq_true_eq,aux]
  constructor
  · rintro (⟨j,h,hj⟩ | ⟨a,b,h,_⟩)
    · rwa [show i = j by omega]
    · omega
  · exact fun h => Or.inl ⟨i,rfl,h⟩

theorem aux_ok (v : ℕ → Bool) (a b : Literal) :
    literal (extend v) (aux a b) ↔ literal v a ∧ literal v b := by
  simp only [literal,extend,aux,decide_eq_true_eq]
  constructor
  · rintro (⟨i,h,_⟩ | ⟨c,d,h,hc,hd⟩)
    · omega
    obtain ⟨e,f⟩ := pair_inj (show pair (key a) (key b) = pair (key c) (key d) by omega)
    rw [key_inj e,key_inj f]; exact ⟨hc,hd⟩
  · exact fun h => Or.inr ⟨a,b,rfl,h⟩

theorem imply_complete (v : ℕ → Bool) (a b c d e : Literal)
    (h : literal v a → literal v b → literal v c → literal v d → literal v e) :
    holds (extend v) (imply4 a b c d e) := by
  have he (x : Literal) : literal (extend v) (base x) ↔ literal v x := by
    change literal (project (extend v)) x ↔ _
    rw [extend_project]
  simp only [holds,imply4,List.forall_mem_cons,List.forall_mem_nil,clauseSat,neg_ok,he,aux_ok]
  tauto
end

variable {A B C : Type} [Wire A] [Wire B] [Wire C]

theorem fast_pair {f g : A → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => pair (f x) (g x)) := ((hf.add hg).mul (hf.add hg)).add hf

theorem fast_key : Fast key := by
  have h : Fast (fun a : Literal => a) := .prim .copy
  exact ((Fast.fixed 2).mul h.out₁).add (h.out₂.branchOn (.fixed 1) (.fixed 0))

theorem fast_neg : Fast neg := by
  have h : Fast (fun a : Literal => a) := .prim .copy
  exact h.out₁.zipOut h.out₂.negate

theorem fast_base : Fast base := by
  have h : Fast (fun a : Literal => a) := .prim .copy
  exact ((Fast.fixed 2).mul h.out₁).zipOut h.out₂

theorem fast_aux {a b : A → Literal} (ha : Fast a) (hb : Fast b) :
    Fast (fun x => aux (a x) (b x)) :=
  (((Fast.fixed 2).mul (fast_pair (ha.thenDo fast_key) (hb.thenDo fast_key))).add (.fixed 1)).zipOut
    (.fixed true)

theorem fast_single {f : A → B} (hf : Fast f) : Fast (fun x => [f x]) := hf.thenDo (.prim .single)
theorem fast_cons {f : A → B} {g : A → List B} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f x :: g x) := (fast_single hf).listJoin hg

theorem fast_flat {f : A → List B} {g : A × B → List C} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x).flatMap (fun y => g (x,y))) := by
  convert ((Fast.prim .copy).zipOut hf).thenDo (hg.each.thenDo (.prim .flatten)) using 1

omit [Wire B] in
theorem fast_fixed (l : List B) (f : A → B → List C) (hf : ∀ b, Fast (fun a => f a b)) :
    Fast (fun a => l.flatMap (f a)) := by
  induction l with
  | nil => exact .fixed []
  | cons b l ih => exact (hf b).listJoin ih

theorem fast_require {f : A → Literal} (hf : Fast f) : Fast (fun x => requireBit (f x)) :=
  fast_single ((hf.thenDo fast_base).zipOut ((hf.thenDo fast_base).zipOut (hf.thenDo fast_base)))

theorem fast_imply {a b c d e : A → Literal} (ha : Fast a) (hb : Fast b)
    (hc : Fast c) (hd : Fast d) (he : Fast e) :
    Fast (fun x => imply4 (a x) (b x) (c x) (d x) (e x)) :=
  fast_cons (((ha.thenDo fast_base).thenDo fast_neg).zipOut
    (((hb.thenDo fast_base).thenDo fast_neg).zipOut (fast_aux ha hb)))
    (fast_cons (((hc.thenDo fast_base).thenDo fast_neg).zipOut
      (((hd.thenDo fast_base).thenDo fast_neg).zipOut (fast_aux hc hd)))
      (fast_single (((fast_aux ha hb).thenDo fast_neg).zipOut
        (((fast_aux hc hd).thenDo fast_neg).zipOut (he.thenDo fast_base)))))

end Atlas.Discrepancy.BitModel.Cook
