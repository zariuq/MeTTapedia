module

public import Mettapedia.GSLT.Compilation.Correctness.BasicConstants
public import Mettapedia.GSLT.Compilation.Correctness.SettledValues
public import Mettapedia.GSLT.Compilation.Correctness.TypedNormalForms

/-!
# Each typed term has a settled value

A typed term reduces to one in which no abstraction is applied and no pair is
projected. The types say what can stand where in such a term: a function is an
abstraction or an unknown with arguments, a pair likewise, and a collection
is a literal or ends in an unknown rest. So nothing is left to compute once
the laws have been applied to it. Hence each typed term displays one whose
laws have been applied and that is settled.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit collTy collTyName collNilName collConsName unfoldCollLit
  unfoldCollLit_eq collOf? collOf?_eq_some collOf_ty collOf_nil collOf_cons)
open FormationSensitive (Typing Judgment)
open TypedEquality.StrongNormalization (betaNormal isAbstraction isTuple normal_unique)
open Values (coherent_at cell_free ordinary_cell unitIn_iff unfold_literal literal_injective
  settled_app settled_literal inert_cell)

variable {n : Nat}

private theorem both {x y : Bool} (hx : x) (hy : y) : x && y := Bool.and_eq_true_iff.mpr ⟨hx,hy⟩

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

section Laws

variable {L : List CollectionLaw} {o : CollectionLaw}

/-! ### Convertible normal terms -/

theorem applyLaws_leveled (t : Term n) : applyLaws L (t.mapHead leveled) = applyLaws L t := by
  induction t with
  | head u => exact congrArg Tm.head ((leveled_iff _ _).mpr (level_leveled u))
  | var | const => rfl
  | _ => simp only [Tm.mapHead, applyLaws, *]

/-- Convertible terms in normal form are equal once the laws are applied. -/
theorem applyLaws_conv {x y : Term n} (hx : betaNormal x) (hy : betaNormal y)
    (same : Conv Tower.rules.headEq x y Tower.rules.computation) :
    applyLaws L x = applyLaws L y := by
  have one := normal_unique (R := Tower.rules) rfl leveled
    (fun h => (leveled_iff _ _).mpr ((level_iff _ _).mpr h)) hx hy same
  rw [← applyLaws_leveled x,one,applyLaws_leveled]

/-! ### Normal terms and values -/

theorem normal_literal (k : CollType) (a : Term n) (xs : List (Term n)) :
    betaNormal (collLit k a xs) = (betaNormal a && xs.all betaNormal) := by
  induction xs with
  | nil =>
    change (true && !false && betaNormal a) = _
    simp
  | cons x xs ih =>
    change (((true && !false && betaNormal a) && !false && betaNormal x) && !false &&
      betaNormal (collLit k a xs)) = _
    simp only [ih,List.all_cons,Bool.not_false,Bool.and_true,Bool.true_and,Bool.and_assoc]
    cases betaNormal a <;> cases betaNormal x <;> rfl

private theorem literal_applied (k : CollType) (a : Term n) (xs : List (Term n)) :
    isAbstraction (collLit k a xs) = false ∧ isTuple (collLit k a xs) = false := by
  cases xs <;> exact ⟨rfl,rfl⟩

theorem normal_same {x y : Term n} (h : same x y) : betaNormal x = betaNormal y := by
  refine (sameAt_least (R := fun _ x y => (isAbstraction x = isAbstraction y ∧
    isTuple x = isTuple y) ∧ betaNormal x = betaNormal y) ?_ (fun _ => ⟨⟨rfl,rfl⟩,rfl⟩) ?_ h).2
  · intro n x y one
    cases one <;> simp_all [betaNormal,isAbstraction,isTuple]
  · intro n k a b eq xs ys ha each all
    obtain ⟨one,two⟩ := literal_applied k a xs
    obtain ⟨one',two'⟩ := literal_applied k b ys
    refine ⟨⟨one.trans one'.symm,two.trans two'.symm⟩,?_⟩
    rw [normal_literal,normal_literal,ha.2]
    refine congrArg _ (Bool.eq_iff_iff.mpr ?_)
    rw [List.all_eq_true,List.all_eq_true]
    exact sameMembers_all all fun x y one => by rw [(each x y one).2]

theorem normal_settled {t : Term n} (calm : settled L t) : betaNormal t := by
  induction t with
  | var | const | head => rfl
  | pi a b ha hb | sigma a b ha hb | pair a b ha hb =>
    exact both (ha (parts calm).1) (hb (parts calm).2)
  | id a x y ha hx hy =>
    exact both (ha (parts (parts calm).1).1) (both (hx (parts (parts calm).1).2) (hy (parts calm).2))
  | lam b ih | refl b ih => exact ih calm
  | fst p ih | snd p ih =>
    obtain ⟨hard,still⟩ := parts calm
    refine both (ih still) ?_
    cases p <;> first | rfl | cases hard
  | app f x hf hx =>
    obtain ⟨cf,cx,still⟩ := settled_app calm
    refine both (both (hf cf) ?_) (hx cx)
    cases f <;> first | rfl | cases still

/-- The laws drop units, repeated members and the constants of nested
collections. So a term is in normal form if nothing is left to compute once
they are applied. -/
theorem normal_applied (coh : coherent L) {t : Term n} (h : betaNormal (applyLaws L t)) :
    betaNormal t := by
  induction t with
  | var | const | head => rfl
  | pi a b ha hb | sigma a b ha hb | pair a b ha hb => exact both (ha (parts h).1) (hb (parts h).2)
  | id a x y ha hx hy =>
    exact both (ha (parts h).1) (both (hx (parts (parts h).2).1) (hy (parts (parts h).2).2))
  | lam b ih | refl b ih => exact ih h
  | fst p ih | snd p ih =>
    obtain ⟨one,plain⟩ := parts h
    refine both (ih one) ?_
    cases p <;> first | rfl | cases plain
  | app f x hf hx =>
    have plain (h : isAbstraction (applyLaws L f) = false) : isAbstraction f = false := by
      cases f <;> first | rfl | cases h
    change betaNormal (useLaw L (applyLaws L f) (applyLaws L x)) = true at h
    rcases useLaw_cases (L := L) (applyLaws L f) (applyLaws L x) with
      ⟨same,_⟩ | ⟨o,xs,found,first,second,same⟩
    · rw [same] at h
      obtain ⟨front,last⟩ := parts h
      obtain ⟨one,two⟩ := parts front
      exact both (both (hf one) (by rw [plain (by simpa using two)]; rfl)) (hx last)
    · rw [same] at h
      obtain ⟨_,_,_,_,a,form,_⟩ := coherent_at coh (lawAt_some found).1
      have element {j : Nat} : betaNormal (liftClosed o.element : Term j) := by rw [form]; rfl
      have literal {j : Nat} (xs : List (Term j)) :
          (betaNormal (o.collection xs) = true) ↔ ∀ x ∈ xs, betaNormal x = true := by
        change (true && !false && betaNormal (collLit _ _ xs)) = true ↔ _
        rw [normal_literal,element]
        simp
      have members := members_of_reduct (P := fun t => betaNormal t = true) (fun _ _ => rfl)
        (fun x y one => by rw [normal_same one]) literal h
      refine both (both (hf (by rw [first]; rfl)) (by rw [plain (by rw [first]; rfl)]; rfl)) (hx ?_)
      rw [second,normal_literal,element]
      exact List.all_eq_true.mpr members

/-! ### One use of a law on settled members -/

theorem openTail_literal (k j : CollType) (a b : Term n) (xs : List (Term n)) :
    openTail L k a (collLit j b xs) = false := by
  induction xs with
  | nil =>
    change openTail L k a (.app (.const (collNilName j)) b) = false
    simp only [openTail,collOf_nil,Option.isNone_some,Bool.false_and]
  | cons x xs ih =>
    change openTail L k a
      (.app (.app (.app (.const (collConsName j)) b) x) (collLit j b xs)) = false
    simp only [openTail,collOf_cons,ih,Bool.and_false]

section Coherent

variable (coh : coherent L)
include coh

theorem literal_settled {k : CollType} {a : Term n} {xs : List (Term n)} (ha : settled L a)
    (hxs : ∀ x ∈ xs, settled L x) : settled L (collLit k a xs) := by
  induction xs with
  | nil =>
    obtain ⟨law,unit⟩ := cell_free coh (isCell_nil k)
    change settled L (.app (.const (collNilName k)) a) = true
    simp only [settled,inert,law,unit,ha,Bool.not_false,Bool.and_self]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp hxs
    obtain ⟨law,unit⟩ := cell_free coh (isCell_cons k)
    have one : inert L (.const (collConsName k)) a = true := by
      simp only [inert,law,unit,Bool.not_false]
    have two : inert L (.app (.const (collConsName k)) a) x = true := by
      refine (inert_plain ?_ ?_).trans (ordinary_cell coh (isCell_cons k))
      · intro _ h; cases h
      · intro _ _ _ h; cases h
    change settled L (.app (.app (.app (.const (collConsName k)) a) x) (collLit k a xs)) = true
    simp only [settled,one,two,inert_cell,restOf,unfold_literal,ha,hx,ih rest,beq_self_eq_true,
      decide_true,Bool.and_self]

theorem collection_settled (mem : o ∈ L) {xs : List (Term n)} (hxs : ∀ x ∈ xs, settled L x)
    (steady : o.steady xs) : settled L (o.collection xs) := by
  obtain ⟨found,_,_,_,a,form,_⟩ := coherent_at coh mem
  have element : settled L (liftClosed o.element : Term n) := by rw [form]; rfl
  have literal := literal_settled coh (k := o.kind) element hxs
  change settled L (.app (.const o.carrier) (collLit o.kind (liftClosed o.element) xs)) = true
  simp only [settled,inert,found,unfold_literal,literal,steady,beq_self_eq_true,decide_true,
    Bool.and_self]

omit coh in
/-- The members that one use of the law leaves. -/
theorem core_settled (found : lawAt L o.carrier = some o) {xs : List (Term n)}
    (hxs : ∀ x ∈ xs, settled L x) {y : Term n} (mem : y ∈ o.core xs) :
    settled L y ∧ (o.neutral != some y && !(o.flatten && (o.members? y).isSome)) := by
  obtain ⟨here,unit⟩ := List.mem_filter.mp mem
  obtain ⟨x,inside,there⟩ := List.mem_flatMap.mp here
  have hx := hxs x inside
  unfold CollectionLaw.expose at there
  split at there
  · cases seen : o.members? x with
    | none =>
      rw [seen] at there
      obtain rfl := List.mem_singleton.mp there
      exact ⟨hx,both unit (by rw [seen]; simp)⟩
    | some zs =>
      rw [seen] at there
      obtain rfl := CollectionLaw.members_iff.mp seen
      obtain ⟨_,literal,still⟩ := settled_app hx
      simp only [inert,found,unfold_literal,beq_self_eq_true,decide_true,Bool.true_and] at still
      exact ⟨(settled_literal literal).2 y there,
        List.all_eq_true.mp (parts (parts still).1).1 y there⟩
  · rename_i no
    obtain rfl := List.mem_singleton.mp there
    exact ⟨hx,both unit (by simp [no])⟩

/-- One use of a law on settled members gives a settled term. -/
theorem reduct_settled (mem : o ∈ L) {xs : List (Term n)} (hxs : ∀ x ∈ xs, settled L x) :
    settled L (o.reduct xs) := by
  have each := fun y (here : y ∈ o.core xs) => core_settled (coherent_at coh mem).1 hxs here
  unfold CollectionLaw.reduct
  cases form : o.core xs with
  | nil =>
    cases named : o.unit with
    | none =>
      have empty : settled L (o.collection ([] : List (Term n))) :=
        collection_settled coh mem (fun _ h => nomatch h) (by
          simp [CollectionLaw.steady,named,alone])
      simpa only [CollectionLaw.neutral,named,Option.map_none,Option.getD_none] using empty
    | some u => simp only [CollectionLaw.neutral,named,Option.map_some,Option.getD_some,settled]
  | cons y ys =>
    rw [form] at each
    dsimp only
    split
    · exact (each y List.mem_cons_self).1
    · rename_i several
      refine collection_settled coh mem (fun z h => (each z h).1) (both (both
        (List.all_eq_true.mpr fun z h => (each z h).2) rfl) ?_)
      exact (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr several)

end Coherent

end Laws

/-! ### Normal terms of a given type -/

section Shapes

variable {e : Entry} {Γ : Context n} {A : Term n}

theorem not_abstraction {g : Term n} (typing : Typing (rules e) Γ g A)
    (product : HasShape .product A) (plain : !isAbstraction g) : introduces g = none := by
  cases found : introduces g with
  | none => rfl
  | some p =>
    obtain rfl := (introduces_shape typing found).unique product
    cases g <;> simp [introduces,isAbstraction] at found plain

theorem not_tuple {p : Term n} (typing : Typing (rules e) Γ p A) (sum : HasShape .sum A)
    (plain : !isTuple p) : introduces p = none := by
  cases found : introduces p with
  | none => rfl
  | some q =>
    obtain rfl := (introduces_shape typing found).unique sum
    cases p <;> simp [introduces,isTuple] at found plain

theorem not_introduced {x : Term n} (typing : Typing (rules e) Γ x A) {c : DeclName} {j : Nat}
    (constant : HasShape (.constant c j) A) : introduces x = none := by
  cases found : introduces x with
  | none => rfl
  | some p =>
    obtain rfl := (introduces_shape typing found).unique constant
    cases x <;> simp [introduces] at found

end Shapes

section Typed

variable {T : Theory} (ok : typedLaws T) (coh : coherent (laws T))

include ok in
theorem operator_shape {o : CollectionLaw} (mem : o ∈ laws T) {Γ : Context n} {A : Term n}
    (typing : Typing (rules T.entry) Γ (.const o.carrier) A) : HasShape .product A :=
  (HasShape.of_eq (p := .product) rfl).adjust
    (hasType.adjust (parts (List.all_eq_true.mp (parts ok).2 o mem)).1 typing)

include ok coh

/-- A unit has a constant sort as its type. -/
theorem unit_shape {c : DeclName} (unit : unitIn (laws T) c) {Γ : Context n} {A : Term n}
    (typing : Typing (rules T.entry) Γ (.const c) A) : ∃ s, HasShape (.constant s 0) A := by
  obtain ⟨o,mem,named⟩ := unitIn_iff.mp unit
  obtain ⟨s,elem⟩ := element_shape coh mem
  have go := unit_typed ok mem named typing
  rw [elem] at go
  exact ⟨s,(HasShape.of_eq (A := .const s) rfl).adjust go⟩

/-- A normal term that does not introduce its type, and whose type is no
constant sort, is an unknown with arguments and projections or an operator
with a law. -/
theorem typed_rigid (t : Term n) : ∀ {Γ : Context n} {A : Term n}, Typing (rules T.entry) Γ t A →
    NoSort A → betaNormal t → introduces t = none →
      rigid (laws T) (applyLaws (laws T) t) ∨ ∃ o ∈ laws T, t = .const o.carrier := by
  induction t with
  | var => exact fun _ _ _ _ => .inl rfl
  | const c =>
    intro Γ A typing other _ _
    cases found : lawAt (laws T) c with
    | some o =>
      obtain ⟨mem,rfl⟩ := lawAt_some found
      exact .inr ⟨o,mem,rfl⟩
    | none =>
      cases unit : unitIn (laws T) c with
      | false =>
        refine .inl ?_
        change ordinary (laws T) c = true
        simp only [ordinary,found,unit,Option.isNone_none,Bool.not_false,Bool.and_self]
      | true => exact (unit_shape ok coh unit typing).elim fun s h => absurd h (other s)
  | app g x hg _ =>
    intro Γ A typing other normal _
    obtain ⟨D,C,function,_,go,_⟩ := typing.appGeneration
    obtain ⟨ng,plain⟩ := parts (parts normal).1
    rw [applied_app ok coh typing other]
    rcases hg function (.pi D C) ng (not_abstraction function (.pi D C) plain) with
      hard | ⟨o,mem,rfl⟩
    · exact .inl hard
    · obtain ⟨s,elem⟩ := element_shape coh mem
      have result := (operator_typed ok mem function).2.substitute (subst0 x)
      rw [elem] at result
      exact absurd (((HasShape.of_eq (A := .const s) rfl).conv result).adjust go) (other s)
  | fst p hp =>
    intro Γ A typing _ normal _
    obtain ⟨B,inner,sum⟩ := projection_shape typing (.inl rfl)
    obtain ⟨np,plain⟩ := parts normal
    rcases hp inner (sum.noSort nofun) np (not_tuple inner sum plain) with hard | ⟨o,mem,rfl⟩
    · exact .inl hard
    · exact nomatch (operator_shape ok mem inner).unique sum
  | snd p hp =>
    intro Γ A typing _ normal _
    obtain ⟨B,inner,sum⟩ := projection_shape typing (.inr rfl)
    obtain ⟨np,plain⟩ := parts normal
    rcases hp inner (sum.noSort nofun) np (not_tuple inner sum plain) with hard | ⟨o,mem,rfl⟩
    · exact .inl hard
    · exact nomatch (operator_shape ok mem inner).unique sum
  | _ => intro _ _ _ _ _ plain; cases plain

private theorem collection_rigid {Γ : Context n} {x A a : Term n} {k : CollType}
    (typing : Typing (rules T.entry) Γ x A)
    (same : Conv Tower.rules.headEq (collTy k a) A Tower.rules.computation)
    (normal : betaNormal x) : rigid (laws T) (applyLaws (laws T) x) ∧ NoSort A := by
  have shape : HasShape (.constant (collTyName k) 1) A :=
    (HasShape.of_eq (A := collTy k a) rfl).conv same
  have other := shape.noSort nofun
  refine ⟨?_,other⟩
  rcases typed_rigid ok coh x typing other normal (not_introduced typing shape) with
    hard | ⟨o,mem,rfl⟩
  · exact hard
  · exact nomatch (operator_shape ok mem typing).unique shape

/-- The laws make a normal term of a type of collections a literal, or
members before an unknown rest. -/
theorem typed_collection (x : Term n) : ∀ {Γ : Context n} {A a : Term n} {k : CollType},
    Typing (rules T.entry) Γ x A →
    Conv Tower.rules.headEq (collTy k a) A Tower.rules.computation → betaNormal x → betaNormal a →
      (∃ xs, applyLaws (laws T) x = collLit k (applyLaws (laws T) a) xs) ∨
        openTail (laws T) k (applyLaws (laws T) a) (applyLaws (laws T) x) := by
  have kinds {j k : CollType} (h : collTyName j = collTyName k) : j = k := by
    have one := collOf_ty j
    rw [h,collOf_ty] at one
    exact (Option.some.inj one).symm
  induction x with
  | app g y _ hy =>
    intro Γ A a k typing same normal na
    obtain ⟨hard,other⟩ := collection_rigid ok coh typing same normal
    rw [applied_app ok coh typing other] at hard ⊢
    obtain ⟨D,C,function,given,go,_⟩ := typing.appGeneration
    obtain ⟨front,ny⟩ := parts normal
    by_cases one : ∃ c, applyLaws (laws T) g = .const c
    · obtain ⟨c,form⟩ := one
      obtain rfl := applied_const ok coh function (.pi _ _) form
      change rigid (laws T) (.app (.const c) (applyLaws (laws T) y)) = true at hard
      change (∃ xs, Tm.app (.const c) (applyLaws (laws T) y) = _) ∨
        openTail (laws T) k _ (.app (.const c) (applyLaws (laws T) y)) = true
      cases cell : collOf? collNilName c with
      | some j =>
        obtain rfl := collOf?_eq_some cell
        obtain ⟨kind,equal⟩ := constant_parts (.trans _ _ _ (nil_typed ok typing) (.symm _ _ same))
        obtain rfl := kinds kind
        rw [applyLaws_conv ny na equal]
        exact .inl ⟨[],rfl⟩
      | none =>
        refine .inr ?_
        simp only [openTail,cell,Option.isNone_none,Bool.true_and]
        exact hard
    · by_cases two : ∃ c b z, applyLaws (laws T) g = .app (.app (.const c) b) z
      · obtain ⟨c,b,z,form⟩ := two
        have whole := form
        obtain ⟨g₂,z',rfl,form,_⟩ := applied_app_inv ok coh function (.pi _ _) form
        obtain ⟨_,_,second,_,_,_⟩ := function.appGeneration
        obtain ⟨g₁,b',rfl,form,hb⟩ := applied_app_inv ok coh second (.pi _ _) form
        obtain ⟨_,_,first,_,_,_⟩ := second.appGeneration
        obtain rfl := applied_const ok coh first (.pi _ _) form
        rw [whole] at hard ⊢
        cases cell : collOf? collConsName c with
        | none =>
          refine .inr ?_
          simp only [openTail,cell]
          exact hard
        | some j =>
          obtain rfl := collOf?_eq_some cell
          obtain ⟨here,there⟩ := cons_typed ok function
          have result := there.substitute (subst0 y)
          have back : subst (subst0 y) (rename wk (collTy j b')) = collTy j b' :=
            inst0_rename_wk y _
          rw [back] at result
          have outer := adjust_conv go ((HasShape.of_eq (A := collTy j b') rfl).conv result) nofun
          have own : Conv Tower.rules.headEq (collTy j b') A Tower.rules.computation :=
            .trans _ _ _ result outer
          obtain ⟨kind,equal⟩ := constant_parts (.trans _ _ _ own (.symm _ _ same))
          obtain rfl := kinds kind
          have nb : betaNormal b' := (parts (parts (parts (parts front).1).1).1).2
          rw [applyLaws_conv nb na equal] at hb
          subst hb
          rcases hy given (.trans _ _ _ (.trans _ _ _ same (.symm _ _ own)) here) ny na with
            ⟨xs,tail⟩ | tail
          · exact .inl ⟨z :: xs,by rw [tail]; rfl⟩
          · refine .inr ?_
            simp only [openTail,collOf_cons,beq_self_eq_true,decide_true,Bool.true_and]
            exact tail
      · refine .inr ?_
        rw [openTail_plain (fun c b z r eq => two ⟨c,b,z,(Tm.app.inj eq).1⟩)
          fun c b eq => one ⟨c,(Tm.app.inj eq).1⟩]
        exact hard
  | _ =>
    intro Γ A a k typing same normal _
    refine .inr ((openTail_plain ?_ ?_).trans (collection_rigid ok coh typing same normal).1)
    · intro _ _ _ _ h; cases h
    · intro _ _ h; cases h

/-- Nothing computes when the laws have been applied to a normal function and
to its argument, unless a law applies to the whole. -/
theorem typed_inert {Γ : Context n} {g x A : Term n} {C : Term (n+1)}
    (function : Typing (rules T.entry) Γ g (.pi A C)) (given : Typing (rules T.entry) Γ x A)
    (ng : betaNormal g) (plain : !isAbstraction g) (nx : betaNormal x)
    (free : ∀ o xs, lawAt (laws T) o.carrier = some o → applyLaws (laws T) g = .const o.carrier →
      applyLaws (laws T) x ≠ collLit o.kind (liftClosed o.element) xs) :
    inert (laws T) (applyLaws (laws T) g) (applyLaws (laws T) x) := by
  have hard := typed_rigid ok coh g function (.pi _ _) ng (not_abstraction function (.pi _ _) plain)
  by_cases one : ∃ c, applyLaws (laws T) g = .const c
  · obtain ⟨c,form⟩ := one
    obtain rfl := applied_const ok coh function (.pi _ _) form
    change inert (laws T) (.const c) (applyLaws (laws T) x) = true
    cases found : lawAt (laws T) c with
    | none =>
      simp only [inert,found]
      cases unit : unitIn (laws T) c with
      | false => rfl
      | true => exact (unit_shape ok coh unit function).elim fun s h => absurd h (NoSort.pi _ _ s)
    | some o =>
      obtain ⟨mem,rfl⟩ := lawAt_some found
      obtain ⟨s,elem⟩ := element_shape coh mem
      have fixed : applyLaws (laws T) (liftClosed o.element : Term n) = liftClosed o.element := by
        rw [elem]
        rfl
      have normal : betaNormal (liftClosed o.element : Term n) := by
        rw [elem]
        rfl
      have members := typed_collection ok coh x given (operator_typed ok mem function).1 nx normal
      rw [fixed] at members
      simp only [inert,found]
      rcases members with ⟨xs,eq⟩ | tail
      · exact absurd eq (free o xs found rfl)
      · cases seen : unfoldCollLit (applyLaws (laws T) x) with
        | none => exact tail
        | some w =>
          rw [unfoldCollLit_eq seen,openTail_literal] at tail
          cases tail
  · by_cases two : ∃ c a y, applyLaws (laws T) g = .app (.app (.const c) a) y
    · obtain ⟨c,a,y,form⟩ := two
      have whole := form
      obtain ⟨g₂,y',rfl,form,_⟩ := applied_app_inv ok coh function (.pi _ _) form
      obtain ⟨_,_,second,_,_,_⟩ := function.appGeneration
      obtain ⟨g₁,a',rfl,form,ha⟩ := applied_app_inv ok coh second (.pi _ _) form
      obtain ⟨_,_,first,_,_,_⟩ := second.appGeneration
      obtain rfl := applied_const ok coh first (.pi _ _) form
      rw [whole] at hard ⊢
      cases cell : collOf? collConsName c with
      | none =>
        simp only [inert,cell]
        rcases hard with hard | ⟨o,_,impossible⟩
        · exact hard
        · cases impossible
      | some k =>
        obtain rfl := collOf?_eq_some cell
        have na : betaNormal a' := (parts (parts (parts ng).1).1).2
        have members := typed_collection ok coh x given (cons_typed ok function).1 nx na
        rw [ha] at members
        rw [inert_cell]
        unfold restOf
        rcases members with ⟨xs,eq⟩ | tail
        · rw [eq,unfold_literal]
          simp only [beq_self_eq_true,decide_true,Bool.and_self]
        · cases seen : unfoldCollLit (applyLaws (laws T) x) with
          | none => exact tail
          | some w =>
            rw [unfoldCollLit_eq seen,openTail_literal] at tail
            cases tail
    · rw [inert_plain (fun c eq => one ⟨c,eq⟩) fun c a y eq => two ⟨c,a,y,eq⟩]
      rcases hard with hard | ⟨o,_,rfl⟩
      · exact hard
      · exact absurd ⟨o.carrier,rfl⟩ one

/-- Nothing is left to compute once the laws have been applied to a typed
term in normal form. -/
theorem typed_settled {Γ : Context n} {t A : Term n} (typing : Typing (rules T.entry) Γ t A) :
    betaNormal t → settled (laws T) (applyLaws (laws T) t) := by
  induction typing with
  | headType | var | const => exact fun _ => rfl
  | piForm _ _ _ _ _ one two => exact fun h => both (one (parts h).1) (two (parts h).2)
  | sigmaForm _ _ _ _ _ one two => exact fun h => both (one (parts h).1) (two (parts h).2)
  | lamIntro _ _ _ _ body => exact body
  | pairIntro _ _ _ _ _ one two => exact fun h => both (one (parts h).1) (two (parts h).2)
  | idForm _ _ _ _ one two three =>
    exact fun h => both (both (one (parts h).1) (two (parts (parts h).2).1))
      (three (parts (parts h).2).2)
  | reflIntro _ one => exact one
  | cumul _ _ ih => exact ih
  | conv _ _ _ _ ih _ => exact ih
  | fstElim pair ih | sndElim pair ih =>
    intro normal
    obtain ⟨np,plain⟩ := parts normal
    refine both ?_ (ih np)
    rcases typed_rigid ok coh _ pair (.sigma _ _) np (not_tuple pair (.sigma _ _) plain) with
      hard | ⟨o,mem,rfl⟩
    · exact hard
    · exact nomatch (operator_shape ok mem pair).unique (.sigma _ _)
  | @appElim _ Γ g x A C function given left right =>
    intro normal
    obtain ⟨front,nx⟩ := parts normal
    obtain ⟨ng,plain⟩ := parts front
    change settled (laws T) (useLaw (laws T) (applyLaws (laws T) g) (applyLaws (laws T) x)) = true
    rcases useLaw_cases (L := laws T) (applyLaws (laws T) g) (applyLaws (laws T) x) with
      ⟨same,free⟩ | ⟨o,xs,found,_,second,same⟩
    · rw [same]
      exact both (both (left ng) (right nx)) (typed_inert ok coh function given ng plain nx free)
    · rw [same]
      have members := right nx
      rw [second] at members
      exact reduct_settled coh (lawAt_some found).1 (settled_literal members).2

/-- Each typed term displays a typed one that is settled once the laws are
applied. It is complete, or can be written, if the term is. -/
theorem typed_value {Γ : Context n} {t A : Term n} (typed : Judgment (rules T.entry) Γ t A) :
    ∃ v, Judgment (rules T.entry) Γ v A ∧ Related T v t ∧
      settled (laws T) (applyLaws (laws T) v) ∧
        ∀ W, filled (needs T.entry) W [] t → filled (needs T.entry) W [] v := by
  obtain ⟨v,steps,normal,formed⟩ := typed_normal typed
  exact ⟨v,formed,.symm (.computation (ConversionCoherence.stepStar_implies_conv steps)),
    typed_settled ok coh formed.typing normal,fun _ => filled_steps steps⟩

end Typed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
