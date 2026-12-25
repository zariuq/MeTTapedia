module

public import Mettapedia.GSLT.Compilation.Correctness.SettledRenaming
public import Mettapedia.GSLT.Compilation.Correctness.SettledValues
public import Mettapedia.GSLT.Compilation.Correctness.SortDisplays
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.StrongNormalization.Candidates

/-!
# What a template shows of its instances

An interpretation can send a constructor to a template: a term of the
receiver with one hole for each field. Take the part of a template that is
reached from its root through binders and through constructors without laws.
It stands unchanged in every instance, whatever is put into the holes and
whatever is computed below. So two templates that have different
constructors at one such place have no value in common. And if a field
stands at such a place, the value of an instance determines the value of the
field.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality.StrongNormalization (ReducesStar)
open ConstructorNames (collLit collConsName)

namespace TemplateInstances

variable {L : List CollectionLaw} {n m k : Nat}

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

/-! ### A constructor with its fields -/

/-- The term applied to these fields. The last field has number zero, as
the innermost binder of an abstraction. -/
def spine (f : Term n) : (k : Nat) → (Fin k → Term n) → Term n
  | 0, _ => f
  | k+1, σ => .app (spine f k fun i => σ i.succ) (σ 0)

theorem headName_spine (f : Term n) : ∀ {k : Nat} (σ : Fin k → Term n),
    headName? (spine f k σ) = headName? f
  | 0, _ => rfl
  | _+1, σ => headName_spine f fun i => σ i.succ

/-- A term whose head is a constant is this constant with fields. -/
theorem exists_spine {x : Term n} {c : DeclName} (h : headName? x = some c) :
    ∃ k σ, x = spine (.const c) k σ := by
  induction x with
  | const d =>
    obtain rfl := Option.some.inj h
    exact ⟨0,Fin.elim0,rfl⟩
  | app f x ih _ =>
    obtain ⟨k,σ,rfl⟩ := ih h
    exact ⟨k+1,Fin.cases (motive := fun _ => Term _) x σ,rfl⟩
  | _ => cases h

theorem spine_smaller {f : Term n} : ∀ {k : Nat} (σ : Fin k → Term n) (i : Fin k),
    sizeOf (σ i) < sizeOf (spine f k σ)
  | 0, _, i => i.elim0
  | k+1, σ, i => by
    have whole : sizeOf (spine f (k+1) σ) =
        1 + sizeOf n + sizeOf (spine f k fun i => σ i.succ) + sizeOf (σ 0) := rfl
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · have := spine_smaller (f := f) (fun i => σ i.succ) j
      omega

theorem filled_spine {need : DeclName → Nat} {W : Fin n → Bool} {f : Term n} :
    ∀ {k : Nat} {σ : Fin k → Term n} {j : List Bool}, filled need W j (spine f k σ) →
      (∃ i, i.length = j.length + k ∧ filled need W i f) ∧ ∀ i, filled need W [] (σ i)
  | 0, _, j, h => ⟨⟨j,rfl,h⟩,fun i => i.elim0⟩
  | k+1, σ, j, h => by
    obtain ⟨front,last⟩ := parts h
    obtain ⟨⟨i,size,whole⟩,rest⟩ := filled_spine (σ := fun i => σ i.succ) front
    rw [List.length_cons] at size
    exact ⟨⟨i,by omega,whole⟩,Fin.forall_fin_succ.mpr ⟨last,rest⟩⟩

theorem within_spine {known : DeclName → Prop} {f : Term n} : ∀ {k : Nat} {σ : Fin k → Term n},
    Within known (spine f k σ) ↔ Within known f ∧ ∀ i, Within known (σ i)
  | 0, _ => ⟨fun h => ⟨h,fun i => i.elim0⟩,fun h => h.1⟩
  | k+1, σ => by
    have ih := within_spine (known := known) (f := f) (σ := fun i => σ i.succ)
    change Within known (spine f k fun i => σ i.succ) ∧ Within known (σ 0) ↔ _
    rw [ih,Fin.forall_fin_succ]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem settled_spine {f : Term n} : ∀ {k : Nat} {σ : Fin k → Term n}, settled L (spine f k σ) →
    settled L f ∧ ∀ i, settled L (σ i)
  | 0, _, h => ⟨h,fun i => i.elim0⟩
  | _+1, _, h => by
    obtain ⟨front,last,_⟩ := Values.settled_app h
    have rest := settled_spine front
    exact ⟨rest.1,Fin.forall_fin_succ.mpr ⟨last,rest.2⟩⟩

/-- No law is used on a term whose head has none. -/
theorem useLaw_plain {f x : Term n} (free : ∀ c, headName? f = some c → lawAt L c = none) :
    useLaw L f x = .app f x := by
  rcases useLaw_cases (L := L) f x with ⟨same,_⟩ | ⟨o,_,found,rfl,_,_⟩
  · exact same
  · rw [free o.carrier rfl] at found
    cases found

theorem applyLaws_spine {c : DeclName} (free : lawAt L c = none) : ∀ {k : Nat} (σ : Fin k → Term n),
    applyLaws L (spine (.const c) k σ) = spine (.const c) k fun i => applyLaws L (σ i)
  | 0, _ => rfl
  | k+1, σ => by
    change useLaw L (applyLaws L (spine (.const c) k fun i => σ i.succ)) (applyLaws L (σ 0)) = _
    rw [applyLaws_spine free]
    refine useLaw_plain fun d h => ?_
    rw [headName_spine] at h
    obtain rfl := Option.some.inj h
    exact free

/-! ### Opening an abstraction over all fields -/

/-- The body of an abstraction over `k` fields. -/
def opened : (k : Nat) → Term 0 → Option (Term k)
  | 0, t => some t
  | k+1, t => match opened k t with
    | some (.lam p) => some p
    | _ => none

theorem closed_subst (A : Term 0) (ρ : Fin 0 → Term n) : (liftClosed A : Term n) = subst ρ A := by
  rw [liftClosed,← subst_ids (rename _ A),subst_rename]
  congr 1
  exact funext fun i => i.elim0

private theorem opened_body (a : Term n) (s : Fin k → Term n) (p : Term (k+1)) :
    inst0 a (subst (liftSub s) p) = subst (Fin.cases (motive := fun _ => Term n) a s) p := by
  rw [inst0,subst_comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact inst0_rename_wk a (s j)

/-- An abstraction with all its fields computes to its body. -/
theorem opened_steps : ∀ {k : Nat} {t : Term 0} {p : Term k} (_ : opened k t = some p)
    (ρ : Fin k → Term n), ReducesStar Tower.rules (spine (liftClosed t) k ρ) (subst ρ p)
  | 0, t, p, h, ρ => by
    obtain rfl : t = p := Option.some.inj h
    rw [← closed_subst t ρ]
    exact .refl
  | k+1, t, p, h, ρ => by
    unfold opened at h
    split at h
    · rename_i q one
      obtain rfl := Option.some.inj h
      have front := opened_steps one fun i => ρ i.succ
      refine Relation.ReflTransGen.tail (ReducesStar.app front .refl) ?_
      have whole : (Fin.cases (motive := fun _ => Term n) (ρ 0) fun i => ρ i.succ) = ρ :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      have last := opened_body (ρ 0) (fun i => ρ i.succ) q
      rw [whole] at last
      rw [← last]
      exact .betaPi _ _
    · cases h

/-! ### The part of a template that stays -/

/-- A constant that no law mentions and that builds no literal collection. -/
def solid (L : List CollectionLaw) (c : DeclName) : Bool := ordinary L c && !isCell c

theorem solid.free {c : DeclName} (h : solid L c) : lawAt L c = none :=
  Option.isNone_iff_eq_none.mp (parts (parts h).1).1

/-- A solid constant with any arguments. -/
def firm (L : List CollectionLaw) : {n : Nat} → Term n → Bool
  | _, .const c => solid L c
  | _, .app f _ => firm L f
  | _, _ => false

theorem firm.head {p : Term m} (h : firm L p) : ∃ c, headName? p = some c ∧ solid L c := by
  induction p with
  | const c => exact ⟨c,rfl,h⟩
  | app f _ ih _ => exact ih h
  | _ => cases h

theorem firm.free {p : Term m} (h : firm L p) (c : DeclName) (named : headName? p = some c) :
    lawAt L c = none := by
  obtain ⟨d,same,hard⟩ := firm.head h
  obtain rfl := Option.some.inj (named.symm.trans same)
  exact solid.free hard

/-- The properties of the fields, below a binder. -/
def under (S : Fin m → Term n → Prop) : Fin (m+1) → Term (n+1) → Prop :=
  Fin.cases (fun _ => True) fun i t => ∃ s, t = rename wk s ∧ S i s

/-- The term has the part of the template that stays, and for each field
there a term with the property that is required of the field. -/
def fits (L : List CollectionLaw) : {m : Nat} → Term m → {n : Nat} → (Fin m → Term n → Prop) →
    Term n → Prop
  | _, .var i, _, S, t => S i t
  | _, .const c, _, _, t => solid L c → t = .const c
  | _, .app f x, _, S, t => firm L f → ∃ g y, t = .app g y ∧ fits L f S g ∧ fits L x S y
  | _, .lam q, _, S, t => ∃ s, t = .lam s ∧ fits L q (under S) s
  | _, _, _, _, _ => True

/-- The field stands at a place that is reached from the root through
binders and solid constants. -/
def visible (L : List CollectionLaw) : {m : Nat} → Term m → Fin m → Bool
  | _, .var j, i => j == i
  | _, .app f x, i => firm L f && (visible L f i || visible L x i)
  | _, .lam q, i => visible L q i.succ
  | _, _, _ => false

/-- At one such place the two templates have different constructors. -/
def clash (L : List CollectionLaw) : {m : Nat} → Term m → {k : Nat} → Term k → Bool
  | _, .const c, _, q => solid L c && match q with
    | .const d => solid L d && decide (c ≠ d)
    | .app g _ => firm L g
    | _ => false
  | _, .app f x, _, q => firm L f && match q with
    | .const d => solid L d
    | .app g y => firm L g && (clash L f g || clash L x y)
    | _ => false
  | _, .lam p, _, q => match q with
    | .lam q => clash L p q
    | _ => false
  | _, _, _, _ => false

theorem under_mono {S S' : Fin m → Term n → Prop} (le : ∀ i t, S i t → S' i t) (i : Fin (m+1))
    (t : Term (n+1)) (h : under S i t) : under S' i t := by
  cases i using Fin.cases with
  | zero => trivial
  | succ i =>
    obtain ⟨s,rfl,h⟩ := h
    exact ⟨s,rfl,le i s h⟩

theorem fits_mono {p : Term m} : ∀ {n : Nat} {S S' : Fin m → Term n → Prop} {t : Term n},
    (∀ i t, S i t → S' i t) → fits L p S t → fits L p S' t := by
  induction p with
  | var i => exact fun le h => le i _ h
  | const c => exact fun _ h => h
  | app f x hf hx =>
    intro n S S' t le h hard
    obtain ⟨g,y,rfl,one,two⟩ := h hard
    exact ⟨g,y,rfl,hf le one,hx le two⟩
  | lam q ih =>
    intro n S S' t le h
    obtain ⟨s,rfl,h⟩ := h
    exact ⟨s,rfl,ih (under_mono le) h⟩
  | _ => exact fun _ _ => trivial

theorem fits_head {p : Term m} : ∀ {n : Nat} {S : Fin m → Term n → Prop} {t : Term n},
    firm L p → fits L p S t → headName? t = headName? p := by
  induction p with
  | const c =>
    intro n S t hard h
    rw [h hard]
    rfl
  | app f x ih _ =>
    intro n S t hard h
    obtain ⟨g,y,rfl,one,_⟩ := h hard
    change headName? g = headName? f
    exact ih hard one
  | _ => intro n S t hard; cases hard

/-! ### Values of instances -/

theorem headName_canon (t : Term n) : headName? (Values.canon t) = headName? t := by
  induction t with
  | app f x ih _ =>
    change headName? (Values.join (Values.canon f) (Values.canon x)) = headName? f
    by_cases ex : Values.Joins (Values.canon f) (Values.canon x)
    · obtain ⟨k,a,y,xs,one,two⟩ := ex
      rw [← ih,one,two,Values.join_literal]
      cases form : arrange k (y :: xs) with
      | nil => exact absurd (arrange_eq_nil.mp form) (List.cons_ne_nil _ _)
      | cons z zs => rfl
    · rw [Values.join_plain ex]
      exact ih
  | _ => rfl

/-- A solid constant with arguments is no part of a literal collection. -/
theorem canon_app {g : Term n} {c : DeclName} (h : headName? g = some c) (hard : solid L c)
    (y : Term n) : Values.canon (.app g y) = .app (Values.canon g) (Values.canon y) := by
  refine Values.join_plain fun ex => ?_
  obtain ⟨k,a,z,xs,one,_⟩ := ex
  have named := headName_canon g
  rw [one,h] at named
  obtain rfl : collConsName k = c := Option.some.inj named
  simp [solid] at hard

private theorem firm_canon {p : Term m} (hard : firm L p) {S : Fin m → Term n → Prop} {g : Term n}
    (h : fits L p S g) (y : Term n) :
    Values.canon (.app g y) = .app (Values.canon g) (Values.canon y) := by
  obtain ⟨c,named,here⟩ := firm.head hard
  exact canon_app ((fits_head hard h).trans named) here y

/-- Instances of templates that clash have different values. -/
theorem clash_canon {p : Term m} : ∀ {k n : Nat} {q : Term k} {S : Fin m → Term n → Prop}
    {S' : Fin k → Term n → Prop} {t u : Term n}, clash L p q → fits L p S t → fits L q S' u →
      Values.canon t ≠ Values.canon u := by
  have applied {n : Nat} (g y : Term n) : ∃ f x, Values.canon (.app g y) = .app f x :=
    Values.join_app _ _
  induction p with
  | const c =>
    intro k n q S S' t u h ht hu same
    obtain ⟨hc,h⟩ := parts h
    obtain rfl := ht hc
    cases q with
    | const d =>
      obtain ⟨hd,other⟩ := parts h
      obtain rfl := hu hd
      exact of_decide_eq_true other (Tm.const.inj same)
    | app g y =>
      obtain ⟨g',y',rfl,_⟩ := hu h
      obtain ⟨_,_,form⟩ := applied g' y'
      exact nomatch same.trans form
    | _ => cases h
  | app f x hf hx =>
    intro k n q S S' t u h ht hu same
    obtain ⟨hard,h⟩ := parts h
    obtain ⟨g,y,rfl,fg,xy⟩ := ht hard
    cases q with
    | const d =>
      obtain rfl := hu h
      obtain ⟨_,_,form⟩ := applied g y
      exact nomatch form.symm.trans same
    | app f' x' =>
      obtain ⟨hard',h⟩ := parts h
      obtain ⟨g',y',rfl,fg',xy'⟩ := hu hard'
      rw [firm_canon hard fg,firm_canon hard' fg'] at same
      obtain ⟨one,two⟩ := Tm.app.inj same
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact hf h fg fg' one
      · exact hx h xy xy' two
    | _ => cases h
  | lam p ih =>
    intro k n q S S' t u h ht hu same
    cases q with
    | lam q =>
      obtain ⟨s,rfl,ht⟩ := ht
      obtain ⟨s',rfl,hu⟩ := hu
      exact ih h ht hu (Tm.lam.inj same)
    | _ => cases h
  | _ => intro k n q S S' t u h; cases h

theorem settled_rename {v : Ren n m} (hv : Function.Injective v) (t : Term n) :
    settled L (rename v t) = settled L t := by
  rw [← relabel_variables]
  exact settled_relabel (Relabels.variables L) hv (within_all t) (placed_none L t)

theorem canon_rename {v : Ren n m} (hv : Function.Injective v) {x y : Term n} (hx : settled L x)
    (hy : settled L y) (h : Values.canon (rename v x) = Values.canon (rename v y)) :
    Values.canon x = Values.canon y := by
  have moved := (Values.same_iff (L := L) ((settled_rename hv x).trans hx)
    ((settled_rename hv y).trans hy)).mpr h
  rw [← relabel_variables,← relabel_variables,
    same_relabel (Relabels.variables L) hv (within_all x) (within_all y)] at moved
  exact (Values.same_iff hx hy).mp moved

/-- Instances of a template with the same value have fields with the same
value at each visible place. -/
theorem visible_canon {p : Term m} : ∀ {n : Nat} {S S' : Fin m → Term n → Prop} {t u : Term n}
    {i : Fin m}, visible L p i → fits L p S t → fits L p S' u → settled L t → settled L u →
      Values.canon t = Values.canon u →
      ∃ a b, S i a ∧ S' i b ∧ settled L a ∧ settled L b ∧ Values.canon a = Values.canon b := by
  induction p with
  | var j =>
    intro n S S' t u i h ht hu ct cu same
    obtain rfl := beq_iff_eq.mp h
    exact ⟨t,u,ht,hu,ct,cu,same⟩
  | app f x hf hx =>
    intro n S S' t u i h ht hu ct cu same
    obtain ⟨hard,h⟩ := parts h
    obtain ⟨g,y,rfl,fg,xy⟩ := ht hard
    obtain ⟨g',y',rfl,fg',xy'⟩ := hu hard
    rw [firm_canon hard fg,firm_canon hard fg'] at same
    obtain ⟨one,two⟩ := Tm.app.inj same
    obtain ⟨cg,cy,_⟩ := Values.settled_app ct
    obtain ⟨cg',cy',_⟩ := Values.settled_app cu
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hf h fg fg' cg cg' one
    · exact hx h xy xy' cy cy' two
  | lam q ih =>
    intro n S S' t u i h ht hu ct cu same
    obtain ⟨s,rfl,ht⟩ := ht
    obtain ⟨s',rfl,hu⟩ := hu
    obtain ⟨_,_,⟨a,rfl,ha⟩,⟨b,rfl,hb⟩,ca,cb,equal⟩ :=
      ih (i := i.succ) h ht hu ct cu (Tm.lam.inj same)
    have wide : Function.Injective (wk : Ren n (n+1)) := Fin.succ_injective n
    rw [settled_rename wide] at ca cb
    exact ⟨a,b,ha,hb,ca,cb,canon_rename wide ca cb equal⟩
  | _ => intro n S S' t u i h; cases h

end TemplateInstances

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
