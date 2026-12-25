module

public import Mettapedia.GSLT.Compilation.Correctness.FilledTerms
public import Mettapedia.GSLT.Compilation.Correctness.TypeShapes

/-!
# Laws of collections in typed terms

Literal collections and the operators with a law have standard types: the
operator takes a collection of elements and gives an element. So a law
applies in a typed term only where the type is that of the elements, a
constant sort. The function of an application and the argument of a
projection keep their outermost form when the laws are applied.

The unit of an operator is a constant of a basic sort. In a typed term such
a constant is an argument or stands alone. It is never applied, never
projected and never the rest of a collection, also after the laws have been
applied. A typed term in which an operator does not occur is therefore
settled whether or not one of its constants is the unit of that operator.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit collTy collOf? collOf?_eq_some collOf_cons collNilName collConsName)
open FormationSensitive (Typing)

variable {n : Nat} {e : Entry}

/-! ### The standard types -/

/-- If the constant is declared, then with this type. -/
def hasType (e : Entry) (c : DeclName) (A : Term 0) : Bool :=
  ((rules e).constantType c).all fun B => decide (B = A)

/-- The universe of the types of elements. -/
def elements {n : Nat} : Term n := .head (.sort Tower.zero)

/-- The empty collection and the constant that adds a member have their
standard types. So has each operator with a law and its unit. -/
def typedLaws (T : Theory) : Bool :=
  [CollType.hashBag,.hashSet,.vec].all (fun k =>
    hasType T.entry (collNilName k) (.pi elements (collTy k (.var 0))) &&
    hasType T.entry (collConsName k)
      (.pi elements (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2)))))) &&
  (laws T).all fun o =>
    hasType T.entry o.carrier (.pi (collTy o.kind o.element) (liftClosed o.element)) &&
    o.unit.all fun u => hasType T.entry u o.element

theorem hasType.adjust {c : DeclName} {A : Term 0} (ok : hasType e c A) {Γ : Context n} {B : Term n}
    (typing : Typing (rules e) Γ (.const c) B) : TypeAdjustment (rules e) (liftClosed A) B := by
  obtain ⟨A',found,go⟩ := typing.toRaw.constantGeneration
  rw [hasType,found,Option.all_some] at ok
  exact of_decide_eq_true ok ▸ go

theorem hasType.needs {c : DeclName} {A : Term 0} (ok : hasType e c A) :
    needs e c ≤ arguments A := by
  unfold Display.needs
  unfold hasType at ok
  cases found : (rules e).constantType c with
  | none => exact Nat.zero_le _
  | some B =>
    rw [found,Option.all_some] at ok
    obtain rfl := of_decide_eq_true ok
    exact le_rfl

variable {T : Theory}

private theorem cell_types (ok : typedLaws T) (k : CollType) :
    hasType T.entry (collNilName k) (.pi elements (collTy k (.var 0))) ∧
      hasType T.entry (collConsName k)
        (.pi elements (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2))))) := by
  have cells := (Bool.and_eq_true_iff.mp ok).1
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp cells k (by cases k <;> simp))

/-- The empty collection of a type is typed by the collections of it. -/
theorem nil_typed (ok : typedLaws T) {k : CollType} {Γ : Context n} {a B : Term n}
    (typing : Typing (rules T.entry) Γ (.app (.const (collNilName k)) a) B) :
    Conv Tower.rules.headEq (collTy k a) B Tower.rules.computation := by
  obtain ⟨D,C,function,_,go,_⟩ := typing.appGeneration
  have parts := product_adjust (hasType.adjust (cell_types ok k).1 function)
  have whole : Conv Tower.rules.headEq (collTy k a) (inst0 a C) Tower.rules.computation :=
    parts.2.substitute (subst0 a)
  exact .trans _ _ _ whole
    (adjust_conv go ((HasShape.of_eq (A := collTy k a) rfl).conv whole) nofun)

/-- What the constant that adds a member still asks for. -/
theorem cons_typed (ok : typedLaws T) {k : CollType} {Γ : Context n} {a x A : Term n}
    {C : Term (n+1)}
    (typing : Typing (rules T.entry) Γ (.app (.app (.const (collConsName k)) a) x) (.pi A C)) :
    Conv Tower.rules.headEq (collTy k a) A Tower.rules.computation ∧
      Conv Tower.rules.headEq (rename wk (collTy k a)) C Tower.rules.computation := by
  obtain ⟨D₂,C₂,second,_,outer,_⟩ := typing.appGeneration
  obtain ⟨D₁,C₁,first,_,inner,_⟩ := second.appGeneration
  have one := (product_adjust (hasType.adjust (cell_types ok k).2 first)).2.substitute (subst0 a)
  have two := product_adjust (.trans (.conversion one) inner)
  have three : Conv Tower.rules.headEq (.pi (collTy k a) (rename wk (collTy k a))) (inst0 x C₂)
      Tower.rules.computation := by
    have near : inst0 x (rename wk a) = a := inst0_rename_wk x a
    have far : subst (liftSub (subst0 x)) (rename wk (rename wk a)) = rename wk a :=
      (subst_liftSub_wk _ _).trans (congrArg (rename wk) near)
    have h := two.2.substitute (subst0 x)
    change Conv _ (.pi (collTy k (inst0 x (rename wk a)))
      (collTy k (subst (liftSub (subst0 x)) (rename wk (rename wk a))))) _ _ at h
    rwa [near,far] at h
  exact product_adjust (.trans (.conversion three) outer)

/-- An operator with a law takes a collection and gives an element. -/
theorem operator_typed (ok : typedLaws T) {o : CollectionLaw} (mem : o ∈ laws T) {Γ : Context n}
    {A : Term n} {C : Term (n+1)} (typing : Typing (rules T.entry) Γ (.const o.carrier) (.pi A C)) :
    Conv Tower.rules.headEq (collTy o.kind (liftClosed o.element)) A Tower.rules.computation ∧
      Conv Tower.rules.headEq (liftClosed o.element) C Tower.rules.computation := by
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 o mem
  have parts := product_adjust (hasType.adjust (Bool.and_eq_true_iff.mp here).1 typing)
  refine ⟨parts.1,?_⟩
  have twice : (liftClosed o.element : Term (n+1)) =
      rename (liftRen Fin.elim0) (liftClosed o.element : Term 1) := (rename_liftClosed _ _).symm
  rw [twice]
  exact parts.2

theorem unit_typed (ok : typedLaws T) {o : CollectionLaw} (mem : o ∈ laws T) {u : DeclName}
    (unit : o.unit = some u) {Γ : Context n} {A : Term n}
    (typing : Typing (rules T.entry) Γ (.const u) A) :
    TypeAdjustment (rules T.entry) (liftClosed o.element) A := by
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 o mem
  have one := (Bool.and_eq_true_iff.mp here).2
  rw [unit,Option.all_some] at one
  exact hasType.adjust one typing

/-- The elements of an operator with a law have a constant sort. -/
theorem element_shape (coh : coherent (laws T)) {o : CollectionLaw} (mem : o ∈ laws T) :
    ∃ s, o.element = .const s := by
  have here := List.all_eq_true.mp coh o mem
  simp only [Bool.and_eq_true] at here
  have last := here.2
  cases elem : o.element with
  | const s => exact ⟨s,rfl⟩
  | _ => rw [elem] at last; cases last

/-- A unit needs no argument. -/
theorem unit_needs (ok : typedLaws T) (coh : coherent (laws T)) {o : CollectionLaw}
    (mem : o ∈ laws T) (u : DeclName) (unit : o.unit = some u) : needs T.entry u = 0 := by
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 o mem
  have one := (Bool.and_eq_true_iff.mp here).2
  rw [unit,Option.all_some] at one
  obtain ⟨s,elem⟩ := element_shape coh mem
  have few := hasType.needs one
  rw [elem] at few
  exact Nat.le_zero.mp few

/-- A literal gives its constants all their arguments. The operators with a
law and their units are other constants. -/
theorem suits_of_types (ok : typedLaws T) (coh : coherent (laws T)) :
    Suits (needs T.entry) (laws T) where
  nil k := hasType.needs (cell_types ok k).1
  cons k := hasType.needs (cell_types ok k).2
  carrier o mem := by
    have here := List.all_eq_true.mp coh o mem
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at here
    exact here.1.1.2
  unit o mem u unit := by
    have here := List.all_eq_true.mp coh o mem
    simp only [Bool.and_eq_true,unit,Option.all_some,Bool.not_eq_true'] at here
    exact ⟨unit_needs ok coh mem u unit,here.1.2⟩

/-! ### Where no law applies -/

/-- The type is not a constant sort. -/
def NoSort (A : Term n) : Prop := ∀ s, ¬ HasShape (.constant s 0) A

theorem HasShape.noSort {p : Shape} {A : Term n} (h : HasShape p A)
    (other : ∀ s, p ≠ .constant s 0) : NoSort A := fun s one => other s (h.unique one)

theorem NoSort.pi (A : Term n) (B : Term (n+1)) : NoSort (.pi A B) := (HasShape.pi A B).noSort nofun

theorem NoSort.sigma (A : Term n) (B : Term (n+1)) : NoSort (.sigma A B) :=
  (HasShape.sigma A B).noSort nofun

variable (ok : typedLaws T) (coh : coherent (laws T))

include ok coh

private theorem outermost (t : Term n) : ∀ {Γ : Context n} {A : Term n},
    Typing (rules T.entry) Γ t A → NoSort A →
      (∀ c, applyLaws (laws T) t = .const c → t = .const c) ∧
      ∀ g x, t = .app g x → applyLaws (laws T) t =
        .app (applyLaws (laws T) g) (applyLaws (laws T) x) := by
  induction t with
  | app g x hg _ =>
    intro Γ A typing other
    have same : applyLaws (laws T) (.app g x) =
        .app (applyLaws (laws T) g) (applyLaws (laws T) x) := by
      change useLaw (laws T) (applyLaws (laws T) g) (applyLaws (laws T) x) = _
      rcases useLaw_cases (L := laws T) (applyLaws (laws T) g) (applyLaws (laws T) x) with
        ⟨same,_⟩ | ⟨o,xs,found,left,_,_⟩
      · exact same
      · obtain ⟨D,C,function,_,go,_⟩ := typing.appGeneration
        obtain rfl := (hg function (.pi D C)).1 _ left
        obtain ⟨mem,_⟩ := lawAt_some found
        obtain ⟨s,elem⟩ := element_shape coh mem
        have result := (operator_typed ok mem function).2.substitute (subst0 x)
        rw [elem] at result
        exact absurd (((HasShape.of_eq (A := .const s) rfl).conv result).adjust go) (other s)
    refine ⟨fun c const => ?_,fun g' x' eq => ?_⟩
    · rw [same] at const
      cases const
    · cases eq
      exact same
  | const c => exact fun _ _ => ⟨fun _ h => h,fun _ _ h => nomatch h⟩
  | _ => exact fun _ _ => ⟨(fun _ h => nomatch h),fun _ _ h => nomatch h⟩

/-- A term of another type becomes a constant only if it is one. -/
theorem applied_const {Γ : Context n} {t A : Term n} (typing : Typing (rules T.entry) Γ t A)
    (other : NoSort A) {c : DeclName} (h : applyLaws (laws T) t = .const c) : t = .const c :=
  (outermost ok coh t typing other).1 c h

/-- An application of another type stays one. -/
theorem applied_app {Γ : Context n} {g x A : Term n}
    (typing : Typing (rules T.entry) Γ (.app g x) A) (other : NoSort A) :
    applyLaws (laws T) (.app g x) = .app (applyLaws (laws T) g) (applyLaws (laws T) x) :=
  (outermost ok coh _ typing other).2 g x rfl

theorem applied_app_inv {Γ : Context n} {t A g x : Term n}
    (typing : Typing (rules T.entry) Γ t A) (other : NoSort A)
    (h : applyLaws (laws T) t = .app g x) :
    ∃ g' x', t = .app g' x' ∧ applyLaws (laws T) g' = g ∧ applyLaws (laws T) x' = x := by
  cases t with
  | app g' x' =>
    rw [applied_app ok coh typing other] at h
    exact ⟨g',x',rfl,(Tm.app.inj h).1,(Tm.app.inj h).2⟩
  | _ => cases h

/-- A function that gathers a collection takes a collection. -/
theorem gathers_typed {Γ : Context n} {g A : Term n} {C : Term (n+1)}
    (typing : Typing (rules T.entry) Γ g (.pi A C))
    (gathered : gathers (laws T) (applyLaws (laws T) g)) : ∃ d, HasShape (.constant d 1) A := by
  unfold gathers at gathered
  split at gathered
  · rename_i c form
    obtain rfl := applied_const ok coh typing (.pi _ _) form
    obtain ⟨o,found⟩ := Option.isSome_iff_exists.mp gathered
    obtain ⟨mem,rfl⟩ := lawAt_some found
    exact ⟨_,(HasShape.of_eq rfl).conv (operator_typed ok mem typing).1⟩
  · rename_i c _ _ form
    obtain ⟨k,cell⟩ := Option.isSome_iff_exists.mp gathered
    obtain rfl := collOf?_eq_some cell
    obtain ⟨g,x,rfl,form,_⟩ := applied_app_inv ok coh typing (.pi _ _) form
    obtain ⟨_,_,second,_,_,_⟩ := typing.appGeneration
    obtain ⟨g,a,rfl,form,_⟩ := applied_app_inv ok coh second (.pi _ _) form
    obtain ⟨_,_,first,_,_,_⟩ := second.appGeneration
    obtain rfl := applied_const ok coh first (.pi _ _) form
    exact ⟨_,(HasShape.of_eq rfl).conv (cons_typed ok typing).1⟩
  · cases gathered

omit ok coh

/-! ### Constants of a basic sort -/

/-- The declared type of the constant is a constant. -/
def basic (e : Entry) (c : DeclName) : Bool :=
  match (rules e).constantType c with
  | some (.const _) => true
  | _ => false

theorem basic_shape {c : DeclName} (sort : basic e c) {Γ : Context n} {B : Term n}
    (typing : Typing (rules e) Γ (.const c) B) : ∃ s, HasShape (.constant s 0) B := by
  obtain ⟨A,found,go⟩ := typing.toRaw.constantGeneration
  rw [basic,found] at sort
  cases A with
  | const s => exact ⟨s,(HasShape.of_eq rfl).adjust go⟩
  | _ => cases sort

section Members

variable {L : List CollectionLaw} {single : DeclName → Prop} {k : CollType} {a : Term n}

theorem placed_members {xs : List (Term n)} (h : Placed L single (collLit k a xs)) :
    ∀ x ∈ xs, Placed L single x := by
  induction xs with
  | nil => exact fun _ mem => nomatch mem
  | cons x xs ih => exact List.forall_mem_cons.mpr ⟨h.1.2.1,ih h.2.1⟩

/-- Other members of such a collection. -/
theorem placed_other {xs ys : List (Term n)} (h : Placed L single (collLit k a xs))
    (hys : ∀ y ∈ ys, Placed L single y) (more : ys ≠ [] → xs ≠ []) :
    Placed L single (collLit k a ys) := by
  have last {zs : List (Term n)} (hz : Placed L single (collLit k a zs)) :
      Placed L single (collLit k a []) := by
    induction zs with
    | nil => exact hz
    | cons z zs ih => exact ih hz.2.1
  have front : ys ≠ [] → Placed L single (.app (.const (collConsName k)) a) := fun some => by
    cases xs with
    | nil => exact absurd rfl (more some)
    | cons x xs => exact h.1.1
  clear more
  induction ys with
  | nil => exact last h
  | cons y ys ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp hys
    refine ⟨⟨front (List.cons_ne_nil _ _),one,(fun _ _ h => nomatch h),fun h => nomatch h⟩,
      ih rest fun _ => front (List.cons_ne_nil _ _),(fun _ _ h => nomatch h),fun _ _ _ h => ?_⟩
    cases ys <;> cases h

theorem placed_reduct {o : CollectionLaw} {xs : List (Term n)}
    (h : Placed L single (o.collection xs)) : Placed L single (o.reduct xs) := by
  have members : ∀ y ∈ o.core xs, Placed L single y := by
    intro y mem
    obtain ⟨x,inside,here⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    have hx := placed_members h.2.1 x inside
    unfold CollectionLaw.expose at here
    split at here
    · cases found : o.members? x with
      | none =>
        rw [found] at here
        obtain rfl := List.mem_singleton.mp here
        exact hx
      | some zs =>
        rw [found] at here
        obtain rfl := CollectionLaw.members_iff.mp found
        exact placed_members hx.2.1 y here
    · obtain rfl := List.mem_singleton.mp here
      exact hx
  have collected {ys : List (Term n)} (hys : ∀ y ∈ ys, Placed L single y)
      (more : ys ≠ [] → xs ≠ []) : Placed L single (o.collection ys) := by
    refine ⟨trivial,placed_other h.2.1 hys more,h.2.2.1,fun _ _ _ h => ?_⟩
    cases ys <;> cases h
  have more : o.core xs ≠ [] → xs ≠ [] := by
    rintro some rfl
    exact some rfl
  unfold CollectionLaw.reduct
  split
  · cases named : o.neutral with
    | none => exact collected (fun _ mem => nomatch mem) fun h => absurd rfl h
    | some u =>
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp named
      trivial
  · rename_i x ys form
    rw [form] at members more
    split
    · exact members x List.mem_cons_self
    · exact collected members more

end Members

/-- In a typed term a constant of a basic sort is never applied, never
projected and never the rest of a collection, and the laws do not change
this. -/
theorem typed_placed (ok : typedLaws T) (coh : coherent (laws T)) {Γ : Context n} {t B : Term n}
    (typing : Typing (rules T.entry) Γ t B) :
    Placed (laws T) (fun c => basic T.entry c) (applyLaws (laws T) t) := by
  induction typing with
  | headType _ | var _ | const _ _ _ => trivial
  | piForm _ _ _ _ _ one two => exact ⟨one,two⟩
  | sigmaForm _ _ _ _ _ one two => exact ⟨one,two⟩
  | lamIntro _ _ _ _ body => exact body
  | pairIntro _ _ _ _ _ one two => exact ⟨one,two⟩
  | idForm _ _ _ _ one two three => exact ⟨one,two,three⟩
  | reflIntro _ one => exact one
  | cumul _ _ ih => exact ih
  | conv _ _ _ _ ih _ => exact ih
  | fstElim pair ih | sndElim pair ih =>
    refine ⟨ih,fun c sort form => ?_⟩
    obtain rfl := applied_const ok coh pair (.sigma _ _) form
    exact (basic_shape sort pair).elim (NoSort.sigma _ _)
  | @appElim _ Γ g x A C function given left right =>
    have outer : Other (fun c => basic T.entry c) (applyLaws (laws T) g) := by
      intro c sort form
      obtain rfl := applied_const ok coh function (.pi A C) form
      exact (basic_shape sort function).elim (NoSort.pi A C)
    have whole : Placed (laws T) (fun c => basic T.entry c)
        (.app (applyLaws (laws T) g) (applyLaws (laws T) x)) := by
      refine ⟨left,right,outer,fun gathered c sort form => ?_⟩
      obtain ⟨d,collection⟩ := gathers_typed ok coh function gathered
      have none := collection.noSort nofun
      obtain rfl := applied_const ok coh given none form
      exact (basic_shape sort given).elim none
    change Placed _ _ (useLaw (laws T) (applyLaws (laws T) g) (applyLaws (laws T) x))
    rcases useLaw_cases (L := laws T) (applyLaws (laws T) g) (applyLaws (laws T) x) with
      ⟨same,_⟩ | ⟨o,xs,_,first,second,same⟩
    · rw [same]
      exact whole
    · rw [first,second] at whole
      rw [same]
      exact placed_reduct whole

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
