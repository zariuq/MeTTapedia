module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Inferences
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Page

/-!
# The connectives and the axioms, for terms in any context

The page defines the connectives by nine equations and states three axioms. This file carries them out at chosen
sorts and terms, as `Inferences` does for the core. `Definitions` and `Axioms` state them for terms in any
context, and `further_iff` says that a predicate is closed under the page's further inferences exactly when both
hold.
-/

@[expose] public section

set_option autoImplicit false

/-! ## An unknown below its own binder and another one -/

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (unit)
open ParametricSource (ParameterTerms)

section
variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {B : Frame (Constructor.signature cs V)}
  {Ω : List (Ty H V)}

/-- No value for no unknown. -/
def zero {P : Fin 0 → Type} : ∀ i, P i := fun i => i.elim0

/-- A term below a binder, when another binder is put around that one: the variables outside move by one. -/
def across (c : Ty H V) {a b : Ty H V} (t : Term (ParameterTerms cs B) (a :: Ω) b) :
    Term (ParameterTerms cs B) (a :: c :: Ω) b :=
  Mettapedia.OSLF.Binding.rename (S := ParameterTerms cs B)
    (liftRen (Γ := Ω) (Δ := c :: Ω) (fun _ v => .succ v) [a]) (show Term (ParameterTerms cs B) ([a] ++ Ω) b from t)

/-- An unknown with one argument, applied to the innermost variable, with another binder in between. -/
def writtenAcross (c : Ty H V) {a b : Ty H V} (t : Term (ParameterTerms cs B) (a :: Ω) b) :
    Term (ParameterTerms cs B) (a :: c :: Ω) b :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a])
    (argsToSub (S := ParameterTerms cs B) (bs := [a]) (.cons (bs := []) (.var .zero) .nil))
    (GuardedPremises.liftCaller [a] (GuardedPremises.liftCaller [c] (unit (Δ := Ω) B))))
    (show Term (ParameterTerms cs B) ([a] ++ Ω) b from t)

theorem writtenAcross_eq (c : Ty H V) {a b : Ty H V} (t : Term (ParameterTerms cs B) (a :: Ω) b) :
    writtenAcross c t = across c t := by
  refine Eq.trans (congrArg (fun κ => Mettapedia.OSLF.Binding.bind κ
    (show Term (ParameterTerms cs B) ([a] ++ Ω) b from t)) ?_) (bind_var_eq_rename _ _)
  funext s v
  cases v <;> rfl
end
end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty)
open SortInstantiation (atContext strictAt)
open FamilyFormation (Reading one two forall_nil across written written_eq writtenAt_eq writtenAtVar_eq writtenBelow_eq
  writtenAcross_eq conclusion_strict)

/-! ## What the definitions put for the connectives -/

namespace Page

section
variable {U : Type} {F : Frame (Constructor.signature (Terms standard) U)} {Γ : List (Ty standard.H U)}

/-- For `T`: `(λp. p) = (λp. p)`. -/
def unfoldTruth : T F Γ bool := Page.Eq (Abs (a := bool) (.var .zero)) (Abs (.var .zero))

/-- For `p ∧ q`: `(λf. f p q) = (λf. f T T)`. -/
def unfoldAnd (p q : T F Γ bool) : T F Γ bool :=
  Page.Eq (Abs (a := fn bool (fn bool bool)) (Comb (Comb (.var .zero)
      (weaken (S := ParametricSource.ParameterTerms (Terms standard) F) p))
      (weaken (S := ParametricSource.ParameterTerms (Terms standard) F) q)))
    (Abs (Comb (Comb (.var .zero) Page.T) Page.T))

/-- For `p ⇒ q`: `(p ∧ q) = p`. -/
def unfoldImp (p q : T F Γ bool) : T F Γ bool := Page.Eq (Page.And p q) p

/-- For `∀x. p`: `(λx. p) = (λx. T)`. -/
def unfoldForall {a : Ty standard.H U} (p : T F (a :: Γ) bool) : T F Γ bool := Page.Eq (Abs p) (Abs Page.T)

/-- For `∃x. p`: `∀q. (∀x. p ⇒ q) ⇒ q`. -/
def unfoldExists {a : Ty standard.H U} (p : T F (a :: Γ) bool) : T F Γ bool :=
  Page.Forall (Page.Imp (Page.Forall (Page.Imp (across bool p) (.var (.succ .zero)))) (.var .zero))

/-- For `p ∨ q`: `∀r. (p ⇒ r) ⇒ (q ⇒ r) ⇒ r`. -/
def unfoldOr (p q : T F Γ bool) : T F Γ bool :=
  Page.Forall (Page.Imp (Page.Imp (weaken (S := ParametricSource.ParameterTerms (Terms standard) F) p) (.var .zero))
    (Page.Imp (Page.Imp (weaken (S := ParametricSource.ParameterTerms (Terms standard) F) q) (.var .zero)) (.var .zero)))

/-- For `F`: `∀p. p`. -/
def unfoldFalse : T F Γ bool := Page.Forall (.var .zero)

/-- For `¬p`: `p ⇒ F`. -/
def unfoldNot (p : T F Γ bool) : T F Γ bool := Page.Imp p Page.F
end

/-! ## The operations after a change of sorts -/

section
variable {U : Type} {F : Frame (Constructor.signature (Terms standard) U)} {Γ : List (Ty standard.H U)}
  {P : Type} (σ : P → Ty standard.H U)

def EqAt (τ : Parameter ["A"] → Ty standard.H U) (s t : T F Γ (τ A₁)) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 13), τ⟩, rfl⟩) (.cons s (.cons t .nil))

theorem equality (a : Ty standard.H P) {s s' t t' : T F Γ (a.subst σ)} (hs : s = s') (ht : t = t') :
    EqAt (image σ ["A"] [a] rfl) s t = Page.Eq s' t' := by
  subst hs ht
  have at_all (τ : Parameter ["A"] → Ty standard.H U) (s t : T F Γ (τ A₁)) : EqAt τ s t = Page.Eq s t := by
    obtain ⟨a, rfl⟩ := sorts_one τ
    kernel_rfl
  exact at_all (image σ ["A"] [a] rfl) s t

def TAt (τ : Parameter [] → Ty standard.H U) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 13), τ⟩, rfl⟩) .nil

theorem truth : TAt (F := F) (Γ := Γ) (image σ [] [] rfl) = Page.T := by
  rw [sorts_none (image σ [] [] rfl)]
  kernel_rfl

def FAt (τ : Parameter [] → Ty standard.H U) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (10 : Fin 13), τ⟩, rfl⟩) .nil

theorem falsity : FAt (F := F) (Γ := Γ) (image σ [] [] rfl) = Page.F := by
  rw [sorts_none (image σ [] [] rfl)]
  kernel_rfl

def AndAt (τ : Parameter [] → Ty standard.H U) (p q : T F Γ bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (5 : Fin 13), τ⟩, rfl⟩) (.cons p (.cons q .nil))

theorem conjunction {p p' q q' : T F Γ bool} (hp : p = p') (hq : q = q') :
    AndAt (image σ [] [] rfl) p q = Page.And p' q' := by
  subst hp hq
  rw [sorts_none (image σ [] [] rfl)]
  kernel_rfl

def ImpAt (τ : Parameter [] → Ty standard.H U) (p q : T F Γ bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (6 : Fin 13), τ⟩, rfl⟩) (.cons p (.cons q .nil))

theorem implication {p p' q q' : T F Γ bool} (hp : p = p') (hq : q = q') :
    ImpAt (image σ [] [] rfl) p q = Page.Imp p' q' := by
  subst hp hq
  rw [sorts_none (image σ [] [] rfl)]
  kernel_rfl

def OrAt (τ : Parameter [] → Ty standard.H U) (p q : T F Γ bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (9 : Fin 13), τ⟩, rfl⟩) (.cons p (.cons q .nil))

theorem disjunction {p p' q q' : T F Γ bool} (hp : p = p') (hq : q = q') :
    OrAt (image σ [] [] rfl) p q = Page.Or p' q' := by
  subst hp hq
  rw [sorts_none (image σ [] [] rfl)]
  kernel_rfl

def NotAt (τ : Parameter [] → Ty standard.H U) (p : T F Γ bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (11 : Fin 13), τ⟩, rfl⟩) (.cons p .nil)

theorem negation {p p' : T F Γ bool} (hp : p = p') : NotAt (image σ [] [] rfl) p = Page.Not p' := by
  subst hp
  rw [sorts_none (image σ [] [] rfl)]
  kernel_rfl

def ForallAt (τ : Parameter ["A"] → Ty standard.H U) (p : T F (τ A₁ :: Γ) bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (7 : Fin 13), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms (Terms standard) F) [([τ A₁], bool)] Γ from .cons p .nil)

theorem universal (a : Ty standard.H P) {p p' : T F (a.subst σ :: Γ) bool} (hp : p = p') :
    ForallAt (image σ ["A"] [a] rfl) p = Page.Forall p' := by
  subst hp
  have at_all (τ : Parameter ["A"] → Ty standard.H U) (p : T F (τ A₁ :: Γ) bool) : ForallAt τ p = Page.Forall p := by
    obtain ⟨a, rfl⟩ := sorts_one τ
    kernel_rfl
  exact at_all (image σ ["A"] [a] rfl) p

def ExistsAt (τ : Parameter ["A"] → Ty standard.H U) (p : T F (τ A₁ :: Γ) bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (8 : Fin 13), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms (Terms standard) F) [([τ A₁], bool)] Γ from .cons p .nil)

theorem existential (a : Ty standard.H P) {p p' : T F (a.subst σ :: Γ) bool} (hp : p = p') :
    ExistsAt (image σ ["A"] [a] rfl) p = Page.Exists p' := by
  subst hp
  have at_all (τ : Parameter ["A"] → Ty standard.H U) (p : T F (τ A₁ :: Γ) bool) : ExistsAt τ p = Page.Exists p := by
    obtain ⟨a, rfl⟩ := sorts_one τ
    kernel_rfl
  exact at_all (image σ ["A"] [a] rfl) p

def SelectAt (τ : Parameter ["A"] → Ty standard.H U) : T F Γ (fn (fn (τ A₁) bool) (τ A₁)) :=
  .op (.inl ⟨.declared ⟨.inl (12 : Fin 13), τ⟩, rfl⟩) .nil

theorem choice (a : Ty standard.H P) :
    SelectAt (F := F) (Γ := Γ) (image σ ["A"] [a] rfl) = Page.Select (a.subst σ) := by
  have at_all (τ : Parameter ["A"] → Ty standard.H U) : SelectAt (F := F) (Γ := Γ) τ = Page.Select (τ A₁) := by
    obtain ⟨a, rfl⟩ := sorts_one τ
    kernel_rfl
  exact at_all (image σ ["A"] [a] rfl)
end

end Page

/-! ## Each definition and axiom at chosen sorts and terms -/

section
variable {V : Type} {B : Frame (Constructor.signature (Terms standard) V)} {Ω : List (Ty standard.H V)}

theorem eqDef_at (σ : Parameter ["A"] → Ty standard.H V) (θ : Supplied eqDef σ B Ω) :
    let s : T B Ω (σ A₁) := kernel! θ (0 : Fin 2)
    let t : T B Ω (σ A₁) := kernel! θ (1 : Fin 2)
    supply θ (unit B) (empty B) (strictAt σ eqDef.body.2) = equal (Page.Eq s t) (Comb (Comb (Equal _) s) t) := by
  intro s t
  exact .trans (by kernel_rfl) (equated σ bool (Page.equality σ (.param A₁) (written_eq s) (written_eq t))
    (combined σ (.param A₁) bool
      (combined σ (.param A₁) (fn (.param A₁) bool) (equalsConst σ (.param A₁)) (written_eq s)) (written_eq t)))

theorem truthDef_at (σ : Parameter [] → Ty standard.H V) (θ : Supplied truthDef σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ truthDef.body.2) = equal Page.T Page.unfoldTruth :=
  .trans (by kernel_rfl) (equated σ bool (Page.truth σ) (Page.equality σ (fn bool bool)
    (abstracted σ bool bool (t := .var .zero) rfl) (abstracted σ bool bool (t := .var .zero) rfl)))

theorem andDef_at (σ : Parameter [] → Ty standard.H V) (θ : Supplied andDef σ B Ω) :
    let p : T B Ω bool := kernel! θ (0 : Fin 2)
    let q : T B Ω bool := kernel! θ (1 : Fin 2)
    supply θ (unit B) (empty B) (strictAt σ andDef.body.2) = equal (Page.And p q) (Page.unfoldAnd p q) := by
  intro p q
  exact .trans (by kernel_rfl) (equated σ bool (Page.conjunction σ (written_eq p) (written_eq q))
    (Page.equality σ (fn (fn bool (fn bool bool)) bool)
      (abstracted σ (fn bool (fn bool bool)) bool (combined σ bool bool
        (combined σ bool (fn bool bool) (f := .var .zero) rfl (writtenBelow_eq _ p)) (writtenBelow_eq _ q)))
      (abstracted σ (fn bool (fn bool bool)) bool (combined σ bool bool
        (combined σ bool (fn bool bool) (f := .var .zero) rfl (Page.truth σ)) (Page.truth σ)))))

theorem impDef_at (σ : Parameter [] → Ty standard.H V) (θ : Supplied impDef σ B Ω) :
    let p : T B Ω bool := kernel! θ (0 : Fin 2)
    let q : T B Ω bool := kernel! θ (1 : Fin 2)
    supply θ (unit B) (empty B) (strictAt σ impDef.body.2) = equal (Page.Imp p q) (Page.unfoldImp p q) := by
  intro p q
  exact .trans (by kernel_rfl) (equated σ bool (Page.implication σ (written_eq p) (written_eq q))
    (Page.equality σ bool (Page.conjunction σ (written_eq p) (written_eq q)) (written_eq p)))

theorem forallDef_at (σ : Parameter ["A"] → Ty standard.H V) (θ : Supplied forallDef σ B Ω) :
    let p : T B (σ A₁ :: Ω) bool := kernel! θ (0 : Fin 1)
    supply θ (unit B) (empty B) (strictAt σ forallDef.body.2) = equal (Page.Forall p) (Page.unfoldForall p) := by
  intro p
  exact .trans (by kernel_rfl) (equated σ bool (Page.universal σ (.param A₁) (writtenAtVar_eq p))
    (Page.equality σ (fn (.param A₁) bool) (abstracted σ (.param A₁) bool (writtenAtVar_eq p))
      (abstracted σ (.param A₁) bool (Page.truth σ))))

theorem existsDef_at (σ : Parameter ["A"] → Ty standard.H V) (θ : Supplied existsDef σ B Ω) :
    let p : T B (σ A₁ :: Ω) bool := kernel! θ (0 : Fin 1)
    supply θ (unit B) (empty B) (strictAt σ existsDef.body.2) = equal (Page.Exists p) (Page.unfoldExists p) := by
  intro p
  exact .trans (by kernel_rfl) (equated σ bool (Page.existential σ (.param A₁) (writtenAtVar_eq p))
    (Page.universal σ bool (Page.implication σ
      (Page.universal σ (.param A₁) (Page.implication σ (writtenAcross_eq bool p) (q := .var (.succ .zero)) rfl))
      (q := .var .zero) rfl)))

theorem orDef_at (σ : Parameter [] → Ty standard.H V) (θ : Supplied orDef σ B Ω) :
    let p : T B Ω bool := kernel! θ (0 : Fin 2)
    let q : T B Ω bool := kernel! θ (1 : Fin 2)
    supply θ (unit B) (empty B) (strictAt σ orDef.body.2) = equal (Page.Or p q) (Page.unfoldOr p q) := by
  intro p q
  exact .trans (by kernel_rfl) (equated σ bool (Page.disjunction σ (written_eq p) (written_eq q))
    (Page.universal σ bool (Page.implication σ
      (Page.implication σ (writtenBelow_eq bool p) (q := .var .zero) rfl)
      (Page.implication σ (Page.implication σ (writtenBelow_eq bool q) (q := .var .zero) rfl) (q := .var .zero) rfl))))

theorem falsityDef_at (σ : Parameter [] → Ty standard.H V) (θ : Supplied falsityDef σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ falsityDef.body.2) = equal Page.F Page.unfoldFalse :=
  .trans (by kernel_rfl) (equated σ bool (Page.falsity σ) (Page.universal σ bool (p := .var .zero) rfl))

theorem notDef_at (σ : Parameter [] → Ty standard.H V) (θ : Supplied notDef σ B Ω) :
    let p : T B Ω bool := kernel! θ (0 : Fin 1)
    supply θ (unit B) (empty B) (strictAt σ notDef.body.2) = equal (Page.Not p) (Page.unfoldNot p) := by
  intro p
  exact .trans (by kernel_rfl) (equated σ bool (Page.negation σ (written_eq p))
    (Page.implication σ (written_eq p) (Page.falsity σ)))

theorem etaAx_at (σ : Parameter ["A", "B"] → Ty standard.H V) (θ : Supplied etaAx σ B Ω) :
    let t : T B Ω (fn (σ A₂) (σ B₂)) := kernel! θ (0 : Fin 1)
    supply θ (unit B) (empty B) (strictAt σ etaAx.body.2) =
      equal (Abs (Comb (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) t) (.var .zero))) t := by
  intro t
  exact .trans (by kernel_rfl) (equated σ (fn (.param A₂) (.param B₂))
    (abstracted σ (.param A₂) (.param B₂) (combined σ (.param A₂) (.param B₂) (writtenBelow_eq (σ A₂) t)
      (x := .var .zero) rfl)) (written_eq t))

theorem selectAx_at (σ : Parameter ["A"] → Ty standard.H V) (θ : Supplied selectAx σ B Ω) :
    let p : T B Ω (fn (σ A₁) bool) := kernel! θ (0 : Fin 2)
    let x : T B Ω (σ A₁) := kernel! θ (1 : Fin 2)
    supply θ (unit B) (empty B) (strictAt σ selectAx.body.2) =
      «theorem» (Page.Imp (Comb p x) (Comb p (Comb (Page.Select _) p))) := by
  intro p x
  exact .trans (by kernel_rfl) (proved σ (Page.implication σ
    (combined σ (.param A₁) bool (written_eq p) (written_eq x))
    (combined σ (.param A₁) bool (written_eq p)
      (combined σ (fn (.param A₁) bool) (.param A₁) (Page.choice σ (.param A₁)) (written_eq p)))))

theorem infinityAx_at (σ : Parameter [] → Ty standard.H V) (θ : Supplied infinityAx σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ infinityAx.body.2) = «theorem» infinite := by
  let f {Γ} : T B (Page.Ind :: Page.Ind :: fn Page.Ind Page.Ind :: Γ) (fn Page.Ind Page.Ind) := .var (.succ (.succ .zero))
  exact .trans (by kernel_rfl) (proved σ (Page.existential σ (fn Page.Ind Page.Ind) (Page.conjunction σ
    (Page.universal σ Page.Ind (Page.universal σ Page.Ind (Page.implication σ
      (Page.equality σ Page.Ind
        (combined σ Page.Ind Page.Ind (f := f) (x := .var (.succ .zero)) rfl rfl)
        (combined σ Page.Ind Page.Ind (f := f) (x := .var .zero) rfl rfl))
      (Page.equality σ Page.Ind (s := .var (.succ .zero)) (t := .var .zero) rfl rfl))))
    (Page.negation σ (Page.universal σ Page.Ind (Page.existential σ Page.Ind
      (Page.equality σ Page.Ind (s := .var (.succ .zero)) rfl
        (combined σ Page.Ind Page.Ind (f := f) (x := .var .zero) rfl rfl))))))))
end

/-! ## All of them -/

section
variable {V : Type} {B : Frame (Constructor.signature (Terms standard) V)}

/-- A predicate on sequents of the page that contains the nine definitions of the connectives. -/
structure Definitions (D : Query (Judged standard) B → Prop) : Prop where
  eq : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (s t : T B Ω a),
    D ⟨Ω, hs, equal (Page.Eq s t) (Comb (Comb (Equal a) s) t)⟩
  truth : ∀ {Ω} (hs : Facts (Judged standard) B Ω), D ⟨Ω, hs, equal Page.T Page.unfoldTruth⟩
  and : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p q : T B Ω bool),
    D ⟨Ω, hs, equal (Page.And p q) (Page.unfoldAnd p q)⟩
  imp : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p q : T B Ω bool),
    D ⟨Ω, hs, equal (Page.Imp p q) (Page.unfoldImp p q)⟩
  all : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (p : T B (a :: Ω) bool),
    D ⟨Ω, hs, equal (Page.Forall p) (Page.unfoldForall p)⟩
  ex : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (p : T B (a :: Ω) bool),
    D ⟨Ω, hs, equal (Page.Exists p) (Page.unfoldExists p)⟩
  or : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p q : T B Ω bool),
    D ⟨Ω, hs, equal (Page.Or p q) (Page.unfoldOr p q)⟩
  falsity : ∀ {Ω} (hs : Facts (Judged standard) B Ω), D ⟨Ω, hs, equal Page.F Page.unfoldFalse⟩
  not : ∀ {Ω} (hs : Facts (Judged standard) B Ω) (p : T B Ω bool),
    D ⟨Ω, hs, equal (Page.Not p) (Page.unfoldNot p)⟩

/-- A predicate on sequents of the page that contains the three axioms. -/
structure Axioms (D : Query (Judged standard) B → Prop) : Prop where
  eta : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a b} (t : T B Ω (fn a b)),
    D ⟨Ω, hs, equal (Abs (Comb (weaken (S := ParametricSource.ParameterTerms (Terms standard) B) t) (.var .zero))) t⟩
  select : ∀ {Ω} (hs : Facts (Judged standard) B Ω) {a} (p : T B Ω (fn a bool)) (x : T B Ω a),
    D ⟨Ω, hs, «theorem» (Page.Imp (Comb p x) (Comb p (Comb (Page.Select a) p)))⟩
  infinity : ∀ {Ω} (hs : Facts (Judged standard) B Ω), D ⟨Ω, hs, «theorem» infinite⟩

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query (Judged standard) B → Prop}

/-- An inference without premises holds when its conclusion does. -/
theorem stated {r : Reading (signature standard)} {Ω : List (Ty standard.H V)} (hs : Facts (Judged standard) B Ω)
    (σ : Parameter r.names → Ty standard.H V) (θ : Supplied r σ B Ω) (none : r.body.1 = [])
    {j : J B Ω} (same : supply θ (unit B) (empty B) (strictAt σ r.body.2) = j) :
    ((∀ p ∈ r.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ r.body.2)⟩) ↔ D ⟨Ω, hs, j⟩ := by
  rw [none]
  exact (imp_congr_left forall_nil).trans ((forall_prop_of_true trivial).trans (conclusion_strict σ θ hs _ same))

/-- **Being closed under the page's further inferences** is containing the nine definitions and the three axioms,
stated for terms. -/
theorem further_iff : (∀ r ∈ further, r.Holds B C D) ↔ Definitions D ∧ Axioms D := by
  simp only [further, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨{
      eq := fun hs a s t => (stated (r := eqDef) hs _ _ rfl
        (eqDef_at (sortsAt ["A"] [a] rfl) (two (kernel! s) (kernel! t)))).mp (h0 _ _ _ hs)
      truth := fun hs => (stated (r := truthDef) hs _ _ rfl
        (truthDef_at (sortsAt [] [] rfl) (FamilyFormation.zero))).mp (h1 _ _ _ hs)
      and := fun hs p q => (stated (r := andDef) hs _ _ rfl
        (andDef_at (sortsAt [] [] rfl) (two (kernel! p) (kernel! q)))).mp (h2 _ _ _ hs)
      imp := fun hs p q => (stated (r := impDef) hs _ _ rfl
        (impDef_at (sortsAt [] [] rfl) (two (kernel! p) (kernel! q)))).mp (h3 _ _ _ hs)
      all := fun hs a p => (stated (r := forallDef) hs _ _ rfl
        (forallDef_at (sortsAt ["A"] [a] rfl) (one (kernel! p)))).mp (h4 _ _ _ hs)
      ex := fun hs a p => (stated (r := existsDef) hs _ _ rfl
        (existsDef_at (sortsAt ["A"] [a] rfl) (one (kernel! p)))).mp (h5 _ _ _ hs)
      or := fun hs p q => (stated (r := orDef) hs _ _ rfl
        (orDef_at (sortsAt [] [] rfl) (two (kernel! p) (kernel! q)))).mp (h6 _ _ _ hs)
      falsity := fun hs => (stated (r := falsityDef) hs _ _ rfl
        (falsityDef_at (sortsAt [] [] rfl) (FamilyFormation.zero))).mp (h7 _ _ _ hs)
      not := fun hs p => (stated (r := notDef) hs _ _ rfl
        (notDef_at (sortsAt [] [] rfl) (one (kernel! p)))).mp (h8 _ _ _ hs) }, {
      eta := fun hs a b t => (stated (r := etaAx) hs _ _ rfl
        (etaAx_at (sortsAt ["A", "B"] [a, b] rfl) (one (kernel! t)))).mp (h9 _ _ _ hs)
      select := fun hs a p x => (stated (r := selectAx) hs _ _ rfl
        (selectAx_at (sortsAt ["A"] [a] rfl) (two (kernel! p) (kernel! x)))).mp (h10 _ _ _ hs)
      infinity := fun hs => (stated (r := infinityAx) hs _ _ rfl
        (infinityAx_at (sortsAt [] [] rfl) (FamilyFormation.zero))).mp (h11 _ _ _ hs) }⟩
  · rintro ⟨definitions, axioms⟩
    exact ⟨fun _ σ θ hs => (stated hs σ θ rfl (eqDef_at σ θ)).mpr (definitions.eq hs _ _),
      fun _ σ θ hs => (stated hs σ θ rfl (truthDef_at σ θ)).mpr (definitions.truth hs),
      fun _ σ θ hs => (stated hs σ θ rfl (andDef_at σ θ)).mpr (definitions.and hs _ _),
      fun _ σ θ hs => (stated hs σ θ rfl (impDef_at σ θ)).mpr (definitions.imp hs _ _),
      fun _ σ θ hs => (stated hs σ θ rfl (forallDef_at σ θ)).mpr (definitions.all hs _),
      fun _ σ θ hs => (stated hs σ θ rfl (existsDef_at σ θ)).mpr (definitions.ex hs _),
      fun _ σ θ hs => (stated hs σ θ rfl (orDef_at σ θ)).mpr (definitions.or hs _ _),
      fun _ σ θ hs => (stated hs σ θ rfl (falsityDef_at σ θ)).mpr (definitions.falsity hs),
      fun _ σ θ hs => (stated hs σ θ rfl (notDef_at σ θ)).mpr (definitions.not hs _),
      fun _ σ θ hs => (stated hs σ θ rfl (etaAx_at σ θ)).mpr (axioms.eta hs _),
      fun _ σ θ hs => (stated hs σ θ rfl (selectAx_at σ θ)).mpr (axioms.select hs _ _),
      fun _ σ θ hs => (stated hs σ θ rfl (infinityAx_at σ θ)).mpr (axioms.infinity hs)⟩
end

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
