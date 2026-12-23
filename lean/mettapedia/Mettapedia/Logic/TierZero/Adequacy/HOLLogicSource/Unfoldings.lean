module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Connectives

/-!
# The connectives as functions

HOL Light defines a connective as a function, for example `(/\\) = \\p q. …`, and the page defines it applied to
its arguments. `Unfolds` states the definitions in HOL Light's way, with a closed term for each connective, and
`unfolds_iff` shows that the two ways agree in any theory over the core.

The rest of the file is what such a theory proves with the connectives: the congruences, `T`, and the two rules
for the universal quantifier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (below across)

/-! ## Applying a closed function -/

section
variable {E : Extension} {V : Type} {B : Frame (Constructor.signature (Terms E) V)} {Ω Δ : List (Ty E.H V)}

theorem weaken_under (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Ω Δ) (a : Ty E.H V) {b : Ty E.H V}
    (t : T B Ω b) : bind (S := ParametricSource.ParameterTerms (Terms E) B) (Γ := a :: Ω) (Δ := a :: Δ) (liftSub σ [a])
      (weaken (S := ParametricSource.ParameterTerms (Terms E) B) t) =
        weaken (S := ParametricSource.ParameterTerms (Terms E) B) (bind σ t) := by
  let lifted : Sub (ParametricSource.ParameterTerms (Terms E) B) (a :: Ω) (a :: Δ) := liftSub σ [a]
  have h : bind lifted (weaken t) = bind (fun s x => lifted s (.succ x)) t := bind_rename _ lifted t
  exact h.trans (rename_bind σ (fun _ x => .succ x) t).symm

variable {D : Query (Judged E) B → Prop} (closed : Closed D) (hs : Facts (Judged E) B Ω)
include closed

/-- A function of one argument, written with a variable and applied. -/
theorem Closed.applied {a b : Ty E.H V} (u : ∀ {Γ : List (Ty E.H V)}, T B Γ a → T B Γ b)
    (natural : ∀ {Γ Δ : List (Ty E.H V)} (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (p : T B Γ a),
      bind σ (u p) = u (bind σ p)) (p : T B Ω a) :
    D ⟨Ω, hs, equal (Comb (Abs (u (.var .zero))) p) (u p)⟩ := by
  have h := closed.beta hs (u (.var .zero)) p
  rwa [show inst (S := ParametricSource.ParameterTerms (Terms E) B) (u (.var .zero)) p = u p from natural _ _] at h

/-- A function of two arguments, written with variables and applied. -/
theorem Closed.applied_two {a b c : Ty E.H V} (u : ∀ {Γ : List (Ty E.H V)}, T B Γ a → T B Γ b → T B Γ c)
    (natural : ∀ {Γ Δ : List (Ty E.H V)} (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (p : T B Γ a)
      (q : T B Γ b), bind σ (u p q) = u (bind σ p) (bind σ q)) (p : T B Ω a) (q : T B Ω b) :
    D ⟨Ω, hs, equal (Comb (Comb (Abs (Abs (u (.var (.succ .zero)) (.var .zero)))) p) q) (u p q)⟩ := by
  have outer := closed.beta hs (Abs (u (.var (.succ .zero)) (.var .zero))) p
  have same : inst (S := ParametricSource.ParameterTerms (Terms E) B)
      (Abs (u (.var (.succ .zero)) (.var .zero) : T B (b :: a :: Ω) c)) p =
        Abs (u (weaken (S := ParametricSource.ParameterTerms (Terms E) B) p) (.var .zero)) :=
    congrArg Abs (natural (Γ := b :: a :: Ω) (Δ := b :: Ω) (liftSub (extend p) [b]) _ _)
  rw [same] at outer
  refine closed.trans hs _ _ _ (closed.mkComb hs _ _ _ _ outer (closed.refl hs q)) ?_
  have inner := closed.beta hs (u (weaken (S := ParametricSource.ParameterTerms (Terms E) B) p) (.var .zero)) q
  rwa [show inst (S := ParametricSource.ParameterTerms (Terms E) B)
    (u (weaken (S := ParametricSource.ParameterTerms (Terms E) B) p) (.var .zero)) q = u p q from
      (natural _ _ _).trans (congrArg (u · q) (inst_weaken p q))] at inner
end

section
variable {E : Extension} {V : Type} {B : Frame (Constructor.signature (Terms E) V)} {Ω : List (Ty E.H V)}
  {D : Query (Judged E) B → Prop} (closed : Closed D) {hs : Facts (Judged E) B Ω}
include closed

/-! An operation that is a function applied respects equality. -/

theorem Closed.congr_one {a b : Ty E.H V} {u : T B Ω a → T B Ω b} {f : T B Ω (fn a b)}
    (applied : ∀ p, D ⟨Ω, hs, equal (u p) (Comb f p)⟩) {p p' : T B Ω a} (e : D ⟨Ω, hs, equal p p'⟩) :
    D ⟨Ω, hs, equal (u p) (u p')⟩ :=
  closed.trans hs _ _ _ (applied p) (closed.trans hs _ _ _ (closed.mkComb hs _ _ _ _ (closed.refl hs f) e)
    (closed.symm (applied p')))

theorem Closed.congr_two {a b c : Ty E.H V} {u : T B Ω a → T B Ω b → T B Ω c} {f : T B Ω (fn a (fn b c))}
    (applied : ∀ p q, D ⟨Ω, hs, equal (u p q) (Comb (Comb f p) q)⟩) {p p' : T B Ω a} {q q' : T B Ω b}
    (e : D ⟨Ω, hs, equal p p'⟩) (e' : D ⟨Ω, hs, equal q q'⟩) : D ⟨Ω, hs, equal (u p q) (u p' q')⟩ :=
  closed.trans hs _ _ _ (applied p q) (closed.trans hs _ _ _
    (closed.mkComb hs _ _ _ _ (closed.mkComb hs _ _ _ _ (closed.refl hs f) e) e') (closed.symm (applied p' q')))

theorem Closed.congr_below {a b c : Ty E.H V} {u : T B (a :: Ω) b → T B Ω c} {f : T B Ω (fn (fn a b) c)}
    (applied : ∀ p, D ⟨Ω, hs, equal (u p) (Comb f (Abs p))⟩) {p p' : T B (a :: Ω) b}
    (e : D ⟨a :: Ω, below a hs, equal p p'⟩) : D ⟨Ω, hs, equal (u p) (u p')⟩ :=
  closed.trans hs _ _ _ (applied p) (closed.trans hs _ _ _
    (closed.mkComb hs _ _ _ _ (closed.refl hs f) (closed.abs hs _ _ e)) (closed.symm (applied p')))
end

/-! ## The functions that define the connectives -/

namespace Page
variable {U : Type} {F : Frame (Constructor.signature (Terms standard) U)} {Γ Δ : List (Ty standard.H U)}

/-- For `?`, applied to a function `f`: `!q. (!x. f x ==> q) ==> q`. -/
def existsOf {a : Ty standard.H U} (f : T F Γ (fn a bool)) : T F Γ bool :=
  Page.Forall (Page.Imp (Page.Forall (Page.Imp (Comb (weaken (S := ParametricSource.ParameterTerms (Terms standard) F)
    (t := a) (weaken (S := ParametricSource.ParameterTerms (Terms standard) F) (t := bool) f)) (.var .zero))
    (.var (.succ .zero)))) (.var .zero))

/-- `ONE_ONE f`: `!x y. f x = f y ==> x = y`. -/
def oneOneOf {a b : Ty standard.H U} (f : T F Γ (fn a b)) : T F Γ bool :=
  let f' : T F (a :: a :: Γ) (fn a b) := weaken (S := ParametricSource.ParameterTerms (Terms standard) F) (t := a)
    (weaken (S := ParametricSource.ParameterTerms (Terms standard) F) (t := a) f)
  Page.Forall (Page.Forall (Page.Imp (Page.Eq (Comb f' (.var (.succ .zero))) (Comb f' (.var .zero)))
    (Page.Eq (.var (.succ .zero)) (.var .zero))))

/-- `ONTO f`: `!y. ?x. y = f x`. -/
def ontoOf {a b : Ty standard.H U} (f : T F Γ (fn a b)) : T F Γ bool :=
  Page.Forall (Page.Exists (Page.Eq (.var (.succ .zero)) (Comb
    (weaken (S := ParametricSource.ParameterTerms (Terms standard) F) (t := a)
      (weaken (S := ParametricSource.ParameterTerms (Terms standard) F) (t := b) f)) (.var .zero))))

def andBody : T F Γ (fn bool (fn bool bool)) := Abs (Abs (unfoldAnd (.var (.succ .zero)) (.var .zero)))
def impBody : T F Γ (fn bool (fn bool bool)) := Abs (Abs (unfoldImp (.var (.succ .zero)) (.var .zero)))
def orBody : T F Γ (fn bool (fn bool bool)) := Abs (Abs (unfoldOr (.var (.succ .zero)) (.var .zero)))
def notBody : T F Γ (fn bool bool) := Abs (unfoldNot (.var .zero))
def forallBody (a : Ty standard.H U) : T F Γ (fn (fn a bool) bool) := Abs (Page.Eq (.var .zero) (Abs Page.T))
def existsBody (a : Ty standard.H U) : T F Γ (fn (fn a bool) bool) := Abs (existsOf (.var .zero))
def oneOneBody (a b : Ty standard.H U) : T F Γ (fn (fn a b) bool) := Abs (oneOneOf (.var .zero))
def ontoBody (a b : Ty standard.H U) : T F Γ (fn (fn a b) bool) := Abs (ontoOf (.var .zero))

section
variable (σ : Sub (ParametricSource.ParameterTerms (Terms standard) F) Γ Δ)

theorem bind_unfoldAnd (p q : T F Γ bool) : bind σ (unfoldAnd p q) = unfoldAnd (bind σ p) (bind σ q) := by
  unfold unfoldAnd
  rw [← weaken_under σ _ p, ← weaken_under σ _ q]
  kernel_rfl

theorem bind_unfoldOr (p q : T F Γ bool) : bind σ (unfoldOr p q) = unfoldOr (bind σ p) (bind σ q) := by
  unfold unfoldOr
  rw [← weaken_under σ _ p, ← weaken_under σ _ q]
  kernel_rfl

theorem bind_existsOf {a : Ty standard.H U} (f : T F Γ (fn a bool)) : bind σ (existsOf f) = existsOf (bind σ f) := by
  unfold existsOf
  rw [← weaken_under σ bool f, ← weaken_under (Ω := bool :: Γ) (Δ := bool :: Δ) (liftSub σ [bool]) a]
  kernel_rfl

theorem bind_oneOneOf {a b : Ty standard.H U} (f : T F Γ (fn a b)) : bind σ (oneOneOf f) = oneOneOf (bind σ f) := by
  unfold oneOneOf
  rw [← weaken_under σ a f, ← weaken_under (Ω := a :: Γ) (Δ := a :: Δ) (liftSub σ [a]) a]
  kernel_rfl

theorem bind_ontoOf {a b : Ty standard.H U} (f : T F Γ (fn a b)) : bind σ (ontoOf f) = ontoOf (bind σ f) := by
  unfold ontoOf
  rw [← weaken_under σ b f, ← weaken_under (Ω := b :: Γ) (Δ := b :: Δ) (liftSub σ [b]) a]
  kernel_rfl
end

/-- For a predicate `λx. p`, the function that defines `?` is applied inside. -/
theorem across_eq {a : Ty standard.H U} (p : T F (a :: Γ) bool) :
    across bool p = inst (S := ParametricSource.ParameterTerms (Terms standard) F) (Γ := a :: bool :: Γ)
      (rename (S := ParametricSource.ParameterTerms (Terms standard) F) (Γ := a :: bool :: Γ) (Δ := a :: a :: bool :: Γ)
        (liftRen (fun _ v => .succ v) [a]) (across bool p)) (.var .zero) := by
  refine Eq.symm ((bind_rename _ _ (across bool p)).trans (Eq.trans (congrArg (bind · (across bool p)) ?_) (bind_id _)))
  funext s v
  cases v <;> rfl

end Page

/-! ## The definitions in HOL Light's way -/

section
variable {V : Type} {B : Frame (Constructor.signature (Terms standard) V)}

/-- A predicate on sequents of the page in which each connective is its defining function, applied. -/
structure Unfolds (D : Query (Judged standard) B → Prop) : Prop where
  eq : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (s t : T B Ω a),
    D ⟨Ω, hs, equal (Page.Eq s t) (Comb (Comb (Equal a) s) t)⟩
  truth : ∀ {Ω} (hs : Facts (Judged standard) B Ω), D ⟨Ω, hs, equal Page.T Page.unfoldTruth⟩
  and : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p q : T B Ω bool),
    D ⟨Ω, hs, equal (Page.And p q) (Comb (Comb Page.andBody p) q)⟩
  imp : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p q : T B Ω bool),
    D ⟨Ω, hs, equal (Page.Imp p q) (Comb (Comb Page.impBody p) q)⟩
  all : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (p : T B (a :: Ω) bool),
    D ⟨Ω, hs, equal (Page.Forall p) (Comb (Page.forallBody a) (Abs p))⟩
  ex : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (p : T B (a :: Ω) bool),
    D ⟨Ω, hs, equal (Page.Exists p) (Comb (Page.existsBody a) (Abs p))⟩
  or : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p q : T B Ω bool),
    D ⟨Ω, hs, equal (Page.Or p q) (Comb (Comb Page.orBody p) q)⟩
  falsity : ∀ {Ω} (hs : Facts (Judged standard) B Ω), D ⟨Ω, hs, equal Page.F Page.unfoldFalse⟩
  not : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p : T B Ω bool),
    D ⟨Ω, hs, equal (Page.Not p) (Comb Page.notBody p)⟩

variable {D : Query (Judged standard) B → Prop} (closed : Closed D)
  {Ω : List (Ty standard.H V)} (hs : Facts (Judged standard) B Ω)

/-! Each defining function, applied, is what the page writes for the connective. -/

section
include closed

theorem and_applied (p q : T B Ω bool) :
    D ⟨Ω, hs, equal (Comb (Comb Page.andBody p) q) (Page.unfoldAnd p q)⟩ :=
  closed.applied_two hs Page.unfoldAnd Page.bind_unfoldAnd p q

theorem imp_applied (p q : T B Ω bool) :
    D ⟨Ω, hs, equal (Comb (Comb Page.impBody p) q) (Page.unfoldImp p q)⟩ :=
  closed.applied_two hs Page.unfoldImp (fun _ _ _ => by kernel_rfl) p q

theorem or_applied (p q : T B Ω bool) :
    D ⟨Ω, hs, equal (Comb (Comb Page.orBody p) q) (Page.unfoldOr p q)⟩ :=
  closed.applied_two hs Page.unfoldOr Page.bind_unfoldOr p q

theorem not_applied (p : T B Ω bool) : D ⟨Ω, hs, equal (Comb Page.notBody p) (Page.unfoldNot p)⟩ :=
  closed.applied hs Page.unfoldNot (fun _ _ => by kernel_rfl) p

theorem forall_applied {a : Ty standard.H V} (p : T B (a :: Ω) bool) :
    D ⟨Ω, hs, equal (Comb (Page.forallBody a) (Abs p)) (Page.unfoldForall p)⟩ :=
  closed.applied hs (fun f => Page.Eq f (Abs Page.T)) (fun _ _ => by kernel_rfl) (Abs p)

theorem exists_applied {a : Ty standard.H V} (f : T B Ω (fn a bool)) :
    D ⟨Ω, hs, equal (Comb (Page.existsBody a) f) (Page.existsOf f)⟩ :=
  closed.applied hs Page.existsOf (fun σ f => Page.bind_existsOf σ f) f

theorem oneOne_applied {a b : Ty standard.H V} (f : T B Ω (fn a b)) :
    D ⟨Ω, hs, equal (Comb (Page.oneOneBody a b) f) (Page.oneOneOf f)⟩ :=
  closed.applied hs Page.oneOneOf (fun σ f => Page.bind_oneOneOf σ f) f

theorem onto_applied {a b : Ty standard.H V} (f : T B Ω (fn a b)) :
    D ⟨Ω, hs, equal (Comb (Page.ontoBody a b) f) (Page.ontoOf f)⟩ :=
  closed.applied hs Page.ontoOf (fun σ f => Page.bind_ontoOf σ f) f

/-- The predicate `λx. p` below the binder that `?` is defined with, applied to the variable of the next one. -/
theorem predicate_applied {a : Ty standard.H V} (p : T B (a :: Ω) bool)
    (hs : Facts (Judged standard) B (a :: bool :: Ω)) :
    D ⟨a :: bool :: Ω, hs, equal (Comb (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) (t := a)
      (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) (t := bool) (Abs p))) (.var .zero))
      (across bool p)⟩ := by
  rw [Page.across_eq p]
  exact kernel! (closed.beta hs (rename (S := ParametricSource.ParameterTerms (Terms standard) B) (Γ := a :: bool :: Ω)
    (Δ := a :: a :: bool :: Ω) (liftRen (fun _ v => .succ v) [a]) (across bool p)) (.var .zero))

/-- The definition of `?` at `λx. p` is the page's equation for `∃x. p`. -/
theorem exists_inner
    (imp : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p q : T B Ω bool),
      D ⟨Ω, hs, equal (Page.Imp p q) (Comb (Comb Page.impBody p) q)⟩)
    (all : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (p : T B (a :: Ω) bool),
      D ⟨Ω, hs, equal (Page.Forall p) (Comb (Page.forallBody a) (Abs p))⟩)
    {a : Ty standard.H V} (p : T B (a :: Ω) bool) :
    D ⟨Ω, hs, equal (Page.existsOf (Abs p)) (Page.unfoldExists p)⟩ :=
  closed.congr_below (all hs) (closed.congr_two (imp _) (closed.congr_below (all _)
    (closed.congr_two (imp _) (predicate_applied closed p _) (closed.refl _ _))) (closed.refl _ _))

/-- **The page's definitions are HOL Light's**: in a theory over the core, a connective is its defining function,
applied, exactly when the page's equation for it holds. -/
theorem unfolds_iff : Unfolds D ↔ Definitions D := by
  constructor
  · intro unfolds
    exact {
      eq := unfolds.eq
      truth := unfolds.truth
      and := fun hs p q => closed.trans hs _ _ _ (unfolds.and hs p q) (and_applied closed hs p q)
      imp := fun hs p q => closed.trans hs _ _ _ (unfolds.imp hs p q) (imp_applied closed hs p q)
      all := fun hs a p => closed.trans hs _ _ _ (unfolds.all hs p) (forall_applied closed hs p)
      ex := fun hs a p => closed.trans hs _ _ _ (unfolds.ex hs p) (closed.trans hs _ _ _
        (exists_applied closed hs (Abs p)) (exists_inner closed hs unfolds.imp unfolds.all p))
      or := fun hs p q => closed.trans hs _ _ _ (unfolds.or hs p q) (or_applied closed hs p q)
      falsity := unfolds.falsity
      not := fun hs p => closed.trans hs _ _ _ (unfolds.not hs p) (not_applied closed hs p) }
  · intro defined
    have imp : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p q : T B Ω bool),
        D ⟨Ω, hs, equal (Page.Imp p q) (Comb (Comb Page.impBody p) q)⟩ := fun hs p q =>
      closed.trans hs _ _ _ (defined.imp hs p q) (closed.symm (imp_applied closed hs p q))
    have all : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (p : T B (a :: Ω) bool),
        D ⟨Ω, hs, equal (Page.Forall p) (Comb (Page.forallBody a) (Abs p))⟩ := fun hs a p =>
      closed.trans hs _ _ _ (defined.all hs p) (closed.symm (forall_applied closed hs p))
    exact {
      eq := defined.eq
      truth := defined.truth
      and := fun hs p q => closed.trans hs _ _ _ (defined.and hs p q) (closed.symm (and_applied closed hs p q))
      imp, all
      ex := fun hs a p => closed.trans hs _ _ _ (defined.ex hs p) (closed.symm (closed.trans hs _ _ _
        (exists_applied closed hs (Abs p)) (exists_inner closed hs imp all p)))
      or := fun hs p q => closed.trans hs _ _ _ (defined.or hs p q) (closed.symm (or_applied closed hs p q))
      falsity := defined.falsity
      not := fun hs p => closed.trans hs _ _ _ (defined.not hs p) (closed.symm (not_applied closed hs p)) }
end

/-! ## What a theory with these definitions proves -/

section
variable {hs} (unfolds : Unfolds D)
include closed unfolds

/-- TRUTH. -/
theorem truth_holds : D ⟨Ω, hs, «theorem» Page.T⟩ :=
  closed.eqMp hs _ _ (closed.symm (closed.trans hs _ _ _ (unfolds.truth hs) (unfolds.eq hs _ _)))
    (closed.mkEq hs _ _ (closed.refl hs _))

/-- The proposition `s = t` and the judgment `s ≡ t`. -/
theorem equation_holds {a : Ty standard.H V} {s t : T B Ω a} :
    D ⟨Ω, hs, «theorem» (Page.Eq s t)⟩ ↔ D ⟨Ω, hs, equal s t⟩ :=
  ⟨fun h => closed.destEq hs s t (closed.eqMp hs _ _ (unfolds.eq hs s t) h),
    fun h => closed.eqMp hs _ _ (closed.symm (unfolds.eq hs s t)) (closed.mkEq hs s t h)⟩

/-- GEN, for a proposition that needs no hypotheses. -/
theorem generalize {a : Ty standard.H V} {p : T B (a :: Ω) bool}
    (h : ∀ hs : Facts (Judged standard) B (a :: Ω), D ⟨a :: Ω, hs, «theorem» p⟩) :
    D ⟨Ω, hs, «theorem» (Page.Forall p)⟩ :=
  closed.eqMp hs _ _ (closed.symm (closed.trans hs _ _ _ (unfolds.all hs p) (forall_applied closed hs p)))
    ((equation_holds closed unfolds).mpr (closed.abs hs _ _
      (closed.deductAntisym _ p Page.T (h _) (truth_holds closed unfolds))))

/-- SPEC. -/
theorem specialize {a : Ty standard.H V} {p : T B (a :: Ω) bool} (h : D ⟨Ω, hs, «theorem» (Page.Forall p)⟩)
    (x : T B Ω a) : D ⟨Ω, hs, «theorem» (inst (S := ParametricSource.ParameterTerms (Terms standard) B) p x)⟩ := by
  have same := (equation_holds closed unfolds).mp
    (closed.eqMp hs _ _ (closed.trans hs _ _ _ (unfolds.all hs p) (forall_applied closed hs p)) h)
  have constant : D ⟨Ω, hs, equal (Comb (Abs (Page.T : T B (a :: Ω) bool)) x) Page.T⟩ :=
    kernel! (closed.beta hs (Page.T : T B (a :: Ω) bool) x)
  exact closed.eqMp hs _ _ (closed.symm (closed.trans hs _ _ _ (closed.symm (closed.beta hs p x))
    (closed.trans hs _ _ _ (closed.mkComb hs _ _ _ _ same (closed.refl hs x)) constant))) (truth_holds closed unfolds)

/-- INFINITY_AX is stated in HOL Light with `ONE_ONE` and `ONTO`, and on the page with their definitions. -/
theorem infinite_unfolded {one onto : T B (fn Page.Ind Page.Ind :: Ω) (fn (fn Page.Ind Page.Ind) bool)}
    (h₁ : D ⟨_, below _ hs, equal one (Page.oneOneBody Page.Ind Page.Ind)⟩)
    (h₂ : D ⟨_, below _ hs, equal onto (Page.ontoBody Page.Ind Page.Ind)⟩) :
    D ⟨Ω, hs, equal (Page.Exists (Page.And (Comb one (.var .zero)) (Page.Not (Comb onto (.var .zero))))) infinite⟩ := by
  have h := closed.congr_below (unfolds.ex hs) (closed.congr_two (unfolds.and _)
    (closed.trans _ _ _ _ (closed.mkComb _ _ _ _ _ h₁ (closed.refl _ (.var .zero))) (oneOne_applied closed _ (.var .zero)))
    (closed.congr_one (unfolds.not _)
      (closed.trans _ _ _ _ (closed.mkComb _ _ _ _ _ h₂ (closed.refl _ (.var .zero))) (onto_applied closed _ (.var .zero)))))
  exact kernel! h
end
end

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
