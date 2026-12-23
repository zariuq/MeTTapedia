module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.StandardSoundness
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Comparison

/-!
# The page proves HOL Light's definitions and axioms

Each application of a connective of HOL Light stands for the page's operation: the page proves the two equal, by
the connective's definition. So HOL Light's thirteen theorems, the ten definitions and the three axioms, are
theorems of the page (`axioms_derivable`), and with the other direction the page matches HOL Light
(`standard_matches`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter SortExpr Occurrence)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open Mettapedia.Languages.HOLLight
open Mettapedia.Languages.HOLLight.ModelInterpretation (selectionConstant)
open GuardedPremises (Query Facts)

section
variable [DecidableEq AtomicTy] {B : Frame (Constructor.signature (Terms standard) AtomicTy)}
  (C : GuardedPremises.Interpretation B)

/-- What the page derives is a theory with HOL Light's definitions and axioms. -/
theorem page_parts : Closed (FamilyFormation.Derives (signature standard) B C) ∧
    Unfolds (FamilyFormation.Derives (signature standard) B C) ∧
      Axioms (FamilyFormation.Derives (signature standard) B C) := by
  have parts := derives_parts (B := B) (C := C) inferences_read
  have both := further_iff.mp parts.2
  exact ⟨parts.1, (unfolds_iff parts.1).mpr both.1, both.2⟩

variable {C} {α : AtomicTy → Srt standard} {Γ : List (Srt standard)} {ν : Valuation B Γ}

omit [DecidableEq AtomicTy] in
theorem srt_type (c : Defined Ty) : srt α c.type = (c.map (srt α)).sort := by
  cases c <;> simp only [Defined.type, Defined.map, Defined.sort, srt_function, srt_bool]

/-- A constant of HOL Light stands for its page term. -/
theorem Stands.defined (c : Defined Ty) :
    Stands C α ν (.const c.constant c.type) ((c.map (srt α)).term (B := B)) := by
  have h : Stands C α ν (.const (c.map (srt α)).constant c.type) ((c.map (srt α)).term (B := B)) :=
    Stands.known (C := C) (ν := ν) inferences_read (.inl (c.map (srt α))) (srt_type c)
  rwa [c.constant_map] at h

theorem Stands.eq {ty : Kind} {a : Srt standard} (sort : srt α ty = a) {l r : DBTerm} {l' r' : T B Γ a}
    (hl : Stands C α ν l l') (hr : Stands C α ν r r') : Stands C α ν (equalityDB ty l r) (Page.Eq l' r') :=
  (Stands.equation inferences_read sort hl hr).trans inferences_read fun hs =>
    (page_parts C).1.symm ((page_parts C).2.1.eq hs l' r')

theorem Stands.truth : Stands C α ν truthDB (Page.T : T B Γ bool) :=
  (Stands.defined (C := C) (ν := ν) .truth).trans inferences_read fun hs =>
    (page_parts C).1.symm ((page_parts C).2.1.truth hs)

theorem Stands.falsity : Stands C α ν falsityDB (Page.F : T B Γ bool) :=
  (Stands.defined (C := C) (ν := ν) .falsity).trans inferences_read fun hs =>
    (page_parts C).1.symm ((page_parts C).2.1.falsity hs)

theorem Stands.not {p : DBTerm} {p' : T B Γ bool} (h : Stands C α ν p p') : Stands C α ν (notDB p) (Page.Not p') :=
  (Stands.comb (a := bool) (b := bool) inferences_read (Stands.defined .negation) h).trans inferences_read fun hs =>
    (page_parts C).1.symm ((page_parts C).2.1.not hs p')

section
variable {p q : DBTerm} {p' q' : T B Γ bool} (hp : Stands C α ν p p') (hq : Stands C α ν q q')
include hp hq

theorem Stands.and : Stands C α ν (andDB p q) (Page.And p' q') :=
  (Stands.comb (a := bool) (b := bool) inferences_read (Stands.comb (a := bool) (b := fn bool bool) inferences_read
    (Stands.defined .conjunction) hp) hq).trans inferences_read fun hs =>
      (page_parts C).1.symm ((page_parts C).2.1.and hs p' q')

theorem Stands.imp : Stands C α ν (impDB p q) (Page.Imp p' q') :=
  (Stands.comb (a := bool) (b := bool) inferences_read (Stands.comb (a := bool) (b := fn bool bool) inferences_read
    (Stands.defined .implication) hp) hq).trans inferences_read fun hs =>
      (page_parts C).1.symm ((page_parts C).2.1.imp hs p' q')

theorem Stands.or : Stands C α ν (orDB p q) (Page.Or p' q') :=
  (Stands.comb (a := bool) (b := bool) inferences_read (Stands.comb (a := bool) (b := fn bool bool) inferences_read
    (Stands.defined .disjunction) hp) hq).trans inferences_read fun hs =>
      (page_parts C).1.symm ((page_parts C).2.1.or hs p' q')
end

section
variable {ty : Kind} {a : Srt standard} (sort : srt α ty = a) {p : DBTerm} {p' : T B (a :: Γ) bool}
  (h : Stands C α (ν.under a) p p')
include sort h

theorem Stands.all : Stands C α ν (forallDB ty p) (Page.Forall p') := by
  subst sort
  exact (Stands.comb (a := fn (srt α ty) bool) (b := bool) inferences_read (Stands.defined (.universal ty))
    (Stands.abs inferences_read rfl h)).trans inferences_read fun hs =>
      (page_parts C).1.symm ((page_parts C).2.1.all hs p')

theorem Stands.ex : Stands C α ν (existsDB ty p) (Page.Exists p') := by
  subst sort
  exact (Stands.comb (a := fn (srt α ty) bool) (b := bool) inferences_read (Stands.defined (.existential ty))
    (Stands.abs inferences_read rfl h)).trans inferences_read fun hs =>
      (page_parts C).1.symm ((page_parts C).2.1.ex hs p')
end

theorem Stands.select (ty : Kind) : Stands C α ν (.const selectionConstant (.function (.function ty .bool) ty))
    (Page.Select (srt α ty) : T B Γ _) :=
  Stands.known (C := C) (ν := ν) inferences_read (.inr (srt α ty)) (by
    simp only [srt_function, srt_bool]
    rfl)

/-- A bound variable of a kernel term below a binder of the page. -/
theorem Stands.newest {a : Srt standard} : Stands C α (ν.under a) (.bound 0) (.var .zero : T B (a :: Γ) a) :=
  .variable inferences_read rfl

theorem Stands.older {a b : Srt standard} {i : Nat} {x : Var Γ a} (same : ν.bound i = ⟨a, .var x⟩) :
    Stands C α (ν.under b) (.bound (i + 1)) (.var (.succ x) : T B (b :: Γ) a) :=
  .variable inferences_read (congrArg (Any.weaken b) same)

/-! ## The definitions and the axioms -/

/-- The definition of a constant stands for its page term. -/
theorem Stands.body (c : Defined Ty) : Stands C α ν c.body ((c.map (srt α)).term (B := B)) := by
  have reads := inferences_read
  cases c with
  | truth => exact .eq (by simp only [srt_function, srt_bool]) (.abs reads (srt_bool α) .newest) (.abs reads (srt_bool α) .newest)
  | falsity => exact .all (srt_bool α) .newest
  | negation => exact .abs reads (srt_bool α) (.imp .newest .falsity)
  | conjunction =>
      exact .abs reads (srt_bool α) (.abs reads (srt_bool α) (.eq (a := fn (fn bool (fn bool bool)) bool)
        (by simp only [srt_function, srt_bool])
        (.abs reads (by simp only [srt_function, srt_bool])
          (.comb reads (.comb (a := bool) (b := fn bool bool) reads .newest (.older rfl)) (.older rfl)))
        (.abs reads (by simp only [srt_function, srt_bool])
          (.comb reads (.comb (a := bool) (b := fn bool bool) reads .newest .truth) .truth))))
  | implication => exact .abs reads (srt_bool α) (.abs reads (srt_bool α) (.eq (srt_bool α) (.and (.older rfl) .newest) (.older rfl)))
  | disjunction =>
      exact .abs reads (srt_bool α) (.abs reads (srt_bool α) (.all (srt_bool α)
        (.imp (.imp (.older rfl) .newest) (.imp (.imp (.older rfl) .newest) .newest))))
  | universal a =>
      exact .abs reads (by simp only [srt_function, srt_bool]) (.eq (by simp only [srt_function, srt_bool]) .newest
        (.abs reads rfl .truth))
  | existential a =>
      exact .abs reads (by simp only [srt_function, srt_bool]) (.all (srt_bool α) (.imp (.all rfl (.imp
        (.comb (a := srt α a) (b := bool) reads (.older rfl) .newest) (.older rfl))) .newest))
  | oneOne a b =>
      exact .abs reads (srt_function α a b) (.all rfl (.all rfl (.imp
        (.eq rfl (.comb (a := srt α a) (b := srt α b) reads (.older rfl) (.older rfl))
          (.comb (a := srt α a) (b := srt α b) reads (.older rfl) .newest))
        (.eq rfl (.older rfl) .newest))))
  | onto a b =>
      exact .abs reads (srt_function α a b) (.all rfl (.ex rfl (.eq rfl (.older rfl)
        (.comb (a := srt α a) (b := srt α b) reads (.older rfl) .newest))))

/-- ETA_AX, SELECT_AX and INFINITY_AX stand for the page's propositions. -/
theorem Stands.eta (a b : Ty) : Stands C α ν (etaDB a b) (etaPage (B := B) (Γ := Γ) (srt α a) (srt α b)) :=
  .all (srt_function α a b) (.eq (srt_function α a b) (.abs inferences_read rfl
    (.comb (a := srt α a) (b := srt α b) inferences_read (.older rfl) .newest)) .newest)

theorem Stands.selection (a : Ty) : Stands C α ν (selectDB a) (selectPage (B := B) (Γ := Γ) (srt α a)) :=
  .all (by simp only [srt_function, srt_bool]) (.all rfl (.imp
    (.comb (a := srt α a) (b := bool) inferences_read (.older rfl) .newest)
    (.comb (a := srt α a) (b := bool) inferences_read (.older rfl)
      (.comb (a := fn (srt α a) bool) (b := srt α a) inferences_read (.select a) (.older rfl)))))

section
variable {i j : Ty} {a b : Srt standard} (hi : srt α i = a) (hj : srt α j = b)
include hi hj

theorem Stands.injective : Stands C α ν (.const (Defined.oneOne () ()).constant (.function (.function i j) .bool))
    (Page.oneOneBody (F := B) (Γ := Γ) a b) := by
  subst hi hj
  exact .defined (.oneOne i j)

theorem Stands.surjective : Stands C α ν (.const (Defined.onto () ()).constant (.function (.function i j) .bool))
    (Page.ontoBody (F := B) (Γ := Γ) a b) := by
  subst hi hj
  exact .defined (.onto i j)
end

omit [DecidableEq AtomicTy] in
theorem srt_individuals (own : Own α) : srt α individuals = Page.Ind :=
  (srt_atomic α SourceProfile.individualBase).trans (own _ _ (ite_eq_left rfl))

theorem Stands.infinity (own : Own α) : Stands C α ν infinityDB
    (infinityPage (B := B) (Γ := Γ) (Page.oneOneBody Page.Ind Page.Ind) (Page.ontoBody Page.Ind Page.Ind)) := by
  have sort : srt α (.function individuals individuals) = fn Page.Ind Page.Ind := by
    rw [srt_function, srt_individuals own]
  exact .ex sort (.and
    (.comb (a := fn Page.Ind Page.Ind) (b := bool) inferences_read (.injective (srt_individuals own) (srt_individuals own))
      .newest)
    (.not (.comb (a := fn Page.Ind Page.Ind) (b := bool) inferences_read
      (.surjective (srt_individuals own) (srt_individuals own)) .newest)))

/-- **The page proves HOL Light's definitions and axioms.** -/
theorem axioms_derivable (out : Theorem) (axiomatic : Standard out.sequent) : Derivable C out := by
  have parts := @page_parts _ B C
  obtain ⟨_, ⟨c, same⟩ | same | same | same⟩ := axiomatic.cases <;>
    refine derivable_of_stands inferences_read fun α Γ ν own => ?_ <;> rw [same]
  · exact ⟨_, .eq (srt_type c.declared) (.defined _) (.body _), fun hs =>
      (equation_holds parts.1 parts.2.1).mpr (parts.1.refl hs _)⟩
  · exact ⟨_, .eta _ _, fun hs => generalize parts.1 parts.2.1 fun hs =>
      (equation_holds parts.1 parts.2.1).mpr (kernel! (parts.2.2.eta hs (.var .zero)))⟩
  · exact ⟨_, .selection _, fun hs => generalize parts.1 parts.2.1 fun hs => generalize parts.1 parts.2.1 fun hs =>
      kernel! (parts.2.2.select hs (.var (.succ .zero)) (.var .zero))⟩
  · exact ⟨_, .infinity own, fun hs => parts.1.eqMp hs _ _ (parts.1.symm (infinite_unfolded parts.1 parts.2.1
      (parts.1.refl _ _) (parts.1.refl _ _))) (parts.2.2.infinity hs)⟩
end

/-! ## The page's own notation -/

section
variable (S : Constants standard) {Γ : List (Srt standard)}

/-! A term written with the page's operations is plain. -/

theorem plain_eq {a : Srt standard} {s t : T S.frame Γ a} (ha : PlainSort a) (hs : Plain S s) (ht : Plain S t) :
    Plain S (Page.Eq s t) := ⟨plain_one ha, hs, ht, trivial⟩
theorem plain_truth : Plain S (Page.T : T S.frame Γ bool) := ⟨plain_none, trivial⟩
theorem plain_falsity : Plain S (Page.F : T S.frame Γ bool) := ⟨plain_none, trivial⟩
theorem plain_not {p : T S.frame Γ bool} (hp : Plain S p) : Plain S (Page.Not p) := ⟨plain_none, hp, trivial⟩
theorem plain_and {p q : T S.frame Γ bool} (hp : Plain S p) (hq : Plain S q) : Plain S (Page.And p q) :=
  ⟨plain_none, hp, hq, trivial⟩
theorem plain_imp {p q : T S.frame Γ bool} (hp : Plain S p) (hq : Plain S q) : Plain S (Page.Imp p q) :=
  ⟨plain_none, hp, hq, trivial⟩
theorem plain_or {p q : T S.frame Γ bool} (hp : Plain S p) (hq : Plain S q) : Plain S (Page.Or p q) :=
  ⟨plain_none, hp, hq, trivial⟩
theorem plain_all {a : Srt standard} {p : T S.frame (a :: Γ) bool} (ha : PlainSort a) (hp : Plain S p) :
    Plain S (Page.Forall p) := ⟨plain_one ha, hp, trivial⟩
theorem plain_ex {a : Srt standard} {p : T S.frame (a :: Γ) bool} (ha : PlainSort a) (hp : Plain S p) :
    Plain S (Page.Exists p) := ⟨plain_one ha, hp, trivial⟩
theorem plain_select {a : Srt standard} (ha : PlainSort a) : Plain S (Page.Select a : T S.frame Γ _) :=
  ⟨plain_one ha, trivial⟩
theorem plain_comb {a b : Srt standard} {f : T S.frame Γ (fn a b)} {x : T S.frame Γ a} (ha : PlainSort a)
    (hb : PlainSort b) (hf : Plain S f) (hx : Plain S x) : Plain S (Comb f x) := ⟨plain_two ha hb, hf, hx, trivial⟩
theorem plain_abs {a b : Srt standard} {t : T S.frame (a :: Γ) b} (ha : PlainSort a) (hb : PlainSort b)
    (ht : Plain S t) : Plain S (Abs t) := ⟨plain_two ha hb, ht, trivial⟩
theorem plain_var {a : Srt standard} (x : Var Γ a) : Plain S (.var x : T S.frame Γ a) := trivial

/-- The definitions of HOL Light's constants are written with the page's operations. -/
theorem Defined.plain_term (c : Defined (Srt standard)) (plain : PlainSort c.sort) :
    Plain S (c.term : T S.frame Γ _) := by
  have b : PlainSort (E := standard) bool := .bool
  cases c with
  | truth => exact plain_eq S (.fn b b) (plain_abs S b b (plain_var S _)) (plain_abs S b b (plain_var S _))
  | falsity => exact plain_all S b (plain_var S _)
  | negation => exact plain_abs S b b (plain_imp S (plain_var S _) (plain_falsity S))
  | conjunction =>
      have f : PlainSort (E := standard) (fn bool (fn bool bool)) := .fn b (.fn b b)
      exact plain_abs S b (.fn b b) (plain_abs S b b (plain_eq S (.fn f b)
        (plain_abs S f b (plain_comb S b b (plain_comb S b (.fn b b) (plain_var S _) (plain_var S _)) (plain_var S _)))
        (plain_abs S f b (plain_comb S b b (plain_comb S b (.fn b b) (plain_var S _) (plain_truth S)) (plain_truth S)))))
  | implication =>
      exact plain_abs S b (.fn b b) (plain_abs S b b (plain_eq S b (plain_and S (plain_var S _) (plain_var S _)) (plain_var S _)))
  | disjunction =>
      exact plain_abs S b (.fn b b) (plain_abs S b b (plain_all S b (plain_imp S (plain_imp S (plain_var S _) (plain_var S _))
        (plain_imp S (plain_imp S (plain_var S _) (plain_var S _)) (plain_var S _)))))
  | universal a =>
      have p := (plain_fn plain).1
      exact plain_abs S p b (plain_eq S p (plain_var S _) (plain_abs S (plain_fn p).1 b (plain_truth S)))
  | existential a =>
      have p := (plain_fn plain).1
      exact plain_abs S p b (plain_all S b (plain_imp S (plain_all S (plain_fn p).1 (plain_imp S
        (plain_comb S (plain_fn p).1 b (plain_var S _) (plain_var S _)) (plain_var S _))) (plain_var S _)))
  | oneOne a c =>
      have f := (plain_fn plain).1
      have parts := plain_fn f
      exact plain_abs S f b (plain_all S parts.1 (plain_all S parts.1 (plain_imp S
        (plain_eq S parts.2 (plain_comb S parts.1 parts.2 (plain_var S _) (plain_var S _))
          (plain_comb S parts.1 parts.2 (plain_var S _) (plain_var S _)))
        (plain_eq S parts.1 (plain_var S _) (plain_var S _)))))
  | onto a c =>
      have f := (plain_fn plain).1
      have parts := plain_fn f
      exact plain_abs S f b (plain_all S parts.2 (plain_ex S parts.1 (plain_eq S parts.2 (plain_var S _)
        (plain_comb S parts.1 parts.2 (plain_var S _) (plain_var S _)))))

/-! A term written with them stands for its kernel term. -/

variable [DecidableEq AtomicTy] {S} {C : GuardedPremises.Interpretation S.frame}

theorem Faithful.unary {op : T S.frame Γ bool → T S.frame Γ bool} {opDB : DBTerm → DBTerm}
    (stands : ∀ {ν : Valuation S.frame Γ} {p p'}, Stands C atom ν p p' → Stands C atom ν (opDB p) (op p'))
    {p : T S.frame Γ bool} (reads : ∀ ρ n, read S.name ρ (op p) n = opDB (read S.name ρ p n)) (hp : Faithful S C p) :
    Faithful S C (op p) := fun n ν ρ r k => reads ρ n ▸ stands (hp n ν ρ r k)

theorem Faithful.binary {op : T S.frame Γ bool → T S.frame Γ bool → T S.frame Γ bool}
    {opDB : DBTerm → DBTerm → DBTerm}
    (stands : ∀ {ν : Valuation S.frame Γ} {p q p' q'}, Stands C atom ν p p' → Stands C atom ν q q' →
      Stands C atom ν (opDB p q) (op p' q'))
    {p q : T S.frame Γ bool}
    (reads : ∀ ρ n, read S.name ρ (op p q) n = opDB (read S.name ρ p n) (read S.name ρ q n)) (hp : Faithful S C p)
    (hq : Faithful S C q) : Faithful S C (op p q) := fun n ν ρ r k => reads ρ n ▸ stands (hp n ν ρ r k) (hq n ν ρ r k)

theorem Faithful.truth : Faithful S C (Page.T : T S.frame Γ bool) := fun _ ν _ _ _ =>
  kernel! (Stands.truth (C := C) (α := atom) (ν := ν))

theorem Faithful.falsity : Faithful S C (Page.F : T S.frame Γ bool) := fun _ ν _ _ _ =>
  kernel! (Stands.falsity (C := C) (α := atom) (ν := ν))

theorem Faithful.eq {a : Srt standard} {s t : T S.frame Γ a} (plain : PlainSort a) (hs : Faithful S C s)
    (ht : Faithful S C t) : Faithful S C (Page.Eq s t) := fun n ν ρ r k =>
  kernel! (Stands.eq (C := C) (srt_kind plain) (hs n ν ρ r k) (ht n ν ρ r k))

theorem Faithful.all {a : Srt standard} {p : T S.frame (a :: Γ) bool} (plain : PlainSort a) (hp : Faithful S C p) :
    Faithful S C (Page.Forall p) := fun n ν _ r k =>
  kernel! (Stands.all (C := C) (srt_kind plain) (hp (n + 1) (ν.under a) _ (r.under S a) (k.under S a)))

theorem Faithful.ex {a : Srt standard} {p : T S.frame (a :: Γ) bool} (plain : PlainSort a) (hp : Faithful S C p) :
    Faithful S C (Page.Exists p) := fun n ν _ r k =>
  kernel! (Stands.ex (C := C) (srt_kind plain) (hp (n + 1) (ν.under a) _ (r.under S a) (k.under S a)))

theorem Faithful.select {a : Srt standard} (plain : PlainSort a) : Faithful S C (Page.Select a : T S.frame Γ _) :=
  fun _ ν _ _ _ => by
    have h := Stands.select (C := C) (α := atom) (ν := ν) (kind a)
    rw [srt_kind plain] at h
    exact kernel! h

/-- **The page's operations stand for HOL Light's constants.** -/
theorem operations_faithful : (n : Nat) → (inside : n + 3 < (constructors standard).length) →
    (τ : Parameter ((constructors standard).get ⟨n + 3, inside⟩).names → Srt standard) →
    (args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame)
      (Occurrence.arity Constructor.fields (ds := Terms standard) ⟨.inl ⟨n + 3, inside⟩, τ⟩) Γ) →
    (∀ x, PlainSort (τ x)) → FaithfulArgs S C args → Faithful S C (operation S ⟨n + 3, inside⟩ τ args)
  | 0, _, τ, args, plain, faithful => by
      obtain ⟨a, rfl⟩ := sorts_one τ
      have ha : PlainSort a := kernel! (plain A₁)
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [([], a), ([], a)] Γ,
          FaithfulArgs S C args →
          Faithful S C (kernel! operation S ⟨3, by decide⟩ (sortsAt ["A"] [a] rfl) (kernel! args) : T S.frame Γ bool)
        | .cons s (.cons t .nil), ⟨hs, ht, _⟩ => kernel! (Faithful.eq (s := s) (t := t) ha hs ht)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | 1, _, τ, args, _, _ => by
      obtain rfl := sorts_none τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [] Γ,
          Faithful S C (kernel! operation S ⟨4, by decide⟩ (sortsAt [] [] rfl) (kernel! args) : T S.frame Γ bool)
        | .nil => kernel! (Faithful.truth (S := S) (C := C) (Γ := Γ))
      exact kernel! (h (kernel! args))
  | 2, _, τ, args, _, faithful => by
      obtain rfl := sorts_none τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [([], bool), ([], bool)] Γ,
          FaithfulArgs S C args →
          Faithful S C (kernel! operation S ⟨5, by decide⟩ (sortsAt [] [] rfl) (kernel! args) : T S.frame Γ bool)
        | .cons p (.cons q .nil), ⟨hp, hq, _⟩ =>
            kernel! (Faithful.binary (op := Page.And) (p := p) (q := q) Stands.and (fun _ _ => by kernel_rfl) hp hq)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | 3, _, τ, args, _, faithful => by
      obtain rfl := sorts_none τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [([], bool), ([], bool)] Γ,
          FaithfulArgs S C args →
          Faithful S C (kernel! operation S ⟨6, by decide⟩ (sortsAt [] [] rfl) (kernel! args) : T S.frame Γ bool)
        | .cons p (.cons q .nil), ⟨hp, hq, _⟩ =>
            kernel! (Faithful.binary (op := Page.Imp) (p := p) (q := q) Stands.imp (fun _ _ => by kernel_rfl) hp hq)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | 4, _, τ, args, plain, faithful => by
      obtain ⟨a, rfl⟩ := sorts_one τ
      have ha : PlainSort a := kernel! (plain A₁)
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [([a], bool)] Γ,
          FaithfulArgs S C args →
          Faithful S C (kernel! operation S ⟨7, by decide⟩ (sortsAt ["A"] [a] rfl) (kernel! args) : T S.frame Γ bool)
        | .cons p .nil, ⟨hp, _⟩ => kernel! (Faithful.all (p := p) ha hp)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | 5, _, τ, args, plain, faithful => by
      obtain ⟨a, rfl⟩ := sorts_one τ
      have ha : PlainSort a := kernel! (plain A₁)
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [([a], bool)] Γ,
          FaithfulArgs S C args →
          Faithful S C (kernel! operation S ⟨8, by decide⟩ (sortsAt ["A"] [a] rfl) (kernel! args) : T S.frame Γ bool)
        | .cons p .nil, ⟨hp, _⟩ => kernel! (Faithful.ex (p := p) ha hp)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | 6, _, τ, args, _, faithful => by
      obtain rfl := sorts_none τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [([], bool), ([], bool)] Γ,
          FaithfulArgs S C args →
          Faithful S C (kernel! operation S ⟨9, by decide⟩ (sortsAt [] [] rfl) (kernel! args) : T S.frame Γ bool)
        | .cons p (.cons q .nil), ⟨hp, hq, _⟩ =>
            kernel! (Faithful.binary (op := Page.Or) (p := p) (q := q) Stands.or (fun _ _ => by kernel_rfl) hp hq)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | 7, _, τ, args, _, _ => by
      obtain rfl := sorts_none τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [] Γ,
          Faithful S C (kernel! operation S ⟨10, by decide⟩ (sortsAt [] [] rfl) (kernel! args) : T S.frame Γ bool)
        | .nil => kernel! (Faithful.falsity (S := S) (C := C) (Γ := Γ))
      exact kernel! (h (kernel! args))
  | 8, _, τ, args, _, faithful => by
      obtain rfl := sorts_none τ
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [([], bool)] Γ,
          FaithfulArgs S C args →
          Faithful S C (kernel! operation S ⟨11, by decide⟩ (sortsAt [] [] rfl) (kernel! args) : T S.frame Γ bool)
        | .cons p .nil, ⟨hp, _⟩ =>
            kernel! (Faithful.unary (op := Page.Not) (p := p) Stands.not (fun _ _ => by kernel_rfl) hp)
      exact kernel! (h (kernel! args) (kernel! faithful))
  | 9, _, τ, args, plain, _ => by
      obtain ⟨a, rfl⟩ := sorts_one τ
      have ha : PlainSort a := kernel! (plain A₁)
      have h : ∀ args : Args (ParametricSource.ParameterTerms (Terms standard) S.frame) [] Γ,
          Faithful S C (kernel! operation S ⟨12, by decide⟩ (sortsAt ["A"] [a] rfl) (kernel! args) : T S.frame Γ (fn (fn a bool) a))
        | .nil => kernel! (Faithful.select (S := S) (C := C) (Γ := Γ) ha)
      exact kernel! (h (kernel! args))
  | n + 10, inside, _, _, _, _ => absurd (show n + 13 < 13 from inside) (by omega)
end

/-- **The page and HOL Light have the same definitions and axioms.** -/
theorem standard_matches [DecidableEq AtomicTy] : Matches standard further Standard where
  reads := inferences_read
  holds C nm := further_hold nm C
  axioms _ := axioms_derivable
  operations _ _ _ := operations_faithful
  written S c Γ plain := by
    rcases c with c | a
    · exact c.plain_term S plain
    · exact plain_select S (plain_fn plain).2
  known c B nm Γ θ := by
    rcases c with c | a
    · exact c.unfolded nm θ fun _ mem => absurd mem (Finset.notMem_empty _)
    · exact kernel! (KernelProvable.refl (policy := Standard) (inferType_value nm θ (Page.Select a)))

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
