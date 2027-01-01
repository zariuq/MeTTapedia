module

public import Mettapedia.GSLT.Compilation.RootRewritesOnTheStep
public import Mettapedia.GSLT.Compilation.Hosting.Measures
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.Branching

/-!
# Flat root rewriting, hosted strictly

`RootRewritesOnTheStep.compile` sends a language whose rewrites are premise-free, first-order, closed and act at the
root to one rule per rewrite, which takes the row of the term and makes the row of the result. The source is the
language's one-step reduction by the engine (`RootRewritesOnTheStep.sourceSystem`, `ContextualStep.Step` at
`engineBasePremises`); where it agrees with the sorted step of `ModuleProgram.correct`, and where it does not, is in
`Hosting.SourceSemantics`. The hostings here are theorems about two targets: rewriting of bags of rows by the compiled
rules (`Machines.rewriting`), and the step of the compiled program at one frame (`Machines.stepSystem ℕ`, the
successor relation of `RuleSyntax.step` over rows with unknowns). The second is reached from the first by
`Machines.Branching.liftWeak`.

* **Strict** (`rowsWeak`, `stepWeak`, `stepWeak_strict`): a `Representation.Hosting.WeakCorrespondence` with potential
  zero. Every firing from a state that hosts a term is one source step to a state that hosts its result
  (`firing_observed`), and every source step is one firing (`step_fired`). The existing
  `RootRewritesOnTheStep.stepCorrespondence` has the same relation (`stepWeak_related_iff`).
* **Footprint** (`footprint_eq_present`): at a state that hosts a term, the state has one row, and every admitted
  firing takes it and reads nothing, so its footprint is the whole configuration. This is the footprint a root
  machine should have: a configuration is one term, and a root rewrite replaces all of it, so the source has no two
  steps that could happen side by side. On the step at one frame, any two admitted firings at a hosting state
  conflict: neither is admitted after the other (`firings_conflict`), as the two root rewrites of `Choose(x, y)`
  exclude each other (`RootRewritesOnTheStep.Controls.choice_step_iff`).
* **No residue** (`no_residue`): no proper part of the bag that hosts a term hosts it.
* **Equations refused** (`compile_refuses_equations`, `compile_equationFree`): a language with an authored equation
  or an algebra declaration is refused by `RootRewritesOnTheStep.Refusal.staticEquations`, and an accepted one has
  neither. Control: `Controls.choiceSwap_refused`.

The hosting relation is inhabited at every term (`stepWeak_rowState`); the strictness measure has its negative control
in `Hosting.Measures` (`StrictControls.strict_controls`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.FlatRoot

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.Machines.Branching (liftWeak bagOf_eq)
open RootRewritesOnTheStep

/-! ## Lifting keeps strictness -/

section Lift

variable {source : GSLT} {rules : List SRule}

/-- **Lifting a strict correspondence to the step keeps it strict**: the potential of the lift is the potential at
the bag a state reads as. -/
theorem strict_liftWeak (fragment : ∀ r ∈ rules, RangeRestrictedPositive r)
    {C : WeakCorrespondence source (rewriting rules)} (strict : Strict C) : Strict (liftWeak fragment C) := by
  rintro a s ⟨M, related, reads⟩
  show C.potential a (Branching.bagOf s) = 0
  rw [bagOf_eq reads]
  exact strict related

end Lift

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {schemas : List (Tm × Tm)}

/-! ## The rows layer -/

/-- **A term, hosted by the one-row bag of its row**, for rewriting of bags by the compiled rules: one source step
for one rewrite, both ways, with no silent rewrite. -/
def rowsWeak (relEnv : RelationEnv) (compiled : compile language = .ok schemas) :
    WeakCorrespondence (sourceSystem relEnv language) (rewriting (rootRules schemas)) :=
  strictOfEmbedding (fun a => ({encode a} : Multiset Expr))
    (fun {_ _} same => encode_injective (Multiset.singleton_inj.mp same))
    (by
      intro a M' stepped
      obtain ⟨e', rooted, rfl⟩ := (rewrites_rootRules_iff schemas (encode a) M').mp stepped
      obtain ⟨b, sourceStep, rfl⟩ := rootStep_image (relEnv := relEnv) compiled rooted
      exact ⟨b, sourceStep, rfl⟩)
    (fun {_ _} stepped =>
      (rewrites_rootRules_iff schemas _ _).mpr ⟨_, rootStep_of_step compiled stepped, rfl⟩)

theorem rowsWeak_strict (compiled : compile language = .ok schemas) : Strict (rowsWeak relEnv compiled) :=
  fun _ _ _ => rfl

/-! ## On the step of the compiled program -/

/-- **A term, hosted by the states of the step that read as the one-row bag of its row.** -/
noncomputable def stepWeak (relEnv : RelationEnv) (compiled : compile language = .ok schemas) :
    WeakCorrespondence (sourceSystem relEnv language) (stepSystem ℕ (rootRules schemas)) :=
  liftWeak (rootRules_fragment (compile_closed compiled)) (rowsWeak relEnv compiled)

/-- **The hosting on the step is strict.** -/
theorem stepWeak_strict (compiled : compile language = .ok schemas) : Strict (stepWeak relEnv compiled) :=
  strict_liftWeak _ (rowsWeak_strict compiled)

theorem stepWeak_related_iff (compiled : compile language = .ok schemas) {a : Pattern} {s : SState ℕ} :
    (stepWeak relEnv compiled).related a s ↔ ReadsBag s {encode a} := by
  constructor
  · rintro ⟨M, isRow, reads⟩
    have same : @Eq (Multiset Expr) M {encode a} := isRow
    rw [same] at reads
    exact reads
  · intro reads
    exact ⟨({encode a} : Multiset Expr), rfl, reads⟩

/-- **The relation is the one of the existing correspondence**, so that correspondence is the operational
correspondence of a strict one. -/
theorem stepWeak_related_iff_existing (compiled : compile language = .ok schemas) {a : Pattern} {s : SState ℕ} :
    (stepWeak relEnv compiled).related a s ↔
      (RootRewritesOnTheStep.stepCorrespondence (O := ℕ) relEnv compiled).related a s := by
  rw [stepWeak_related_iff compiled]
  constructor
  · intro reads
    exact ⟨encode a, rfl, ({encode a} : Multiset Expr), rfl, reads⟩
  · rintro ⟨row, isRow, bag, isBag, reads⟩
    have rowIs : @Eq Expr row (encode a) := isRow
    subst rowIs
    have bagIs : @Eq (Multiset Expr) bag {encode a} := isBag
    subst bagIs
    exact reads

/-- **The hosting relation holds at every term**: the one-row state of its row. -/
theorem stepWeak_rowState (compiled : compile language = .ok schemas) (a : Pattern) :
    (stepWeak relEnv compiled).related a (rowState (encode a)) :=
  (stepWeak_related_iff compiled).mpr (rowState_reads (encode a))

/-- **Every firing from a hosting state is one source step**, to a state that hosts its result. -/
theorem firing_observed (compiled : compile language = .ok schemas) {a : Pattern} {s s' : SState ℕ}
    (related : (stepWeak relEnv compiled).related a s) (stepped : (stepSystem ℕ (rootRules schemas)).Step s s') :
    ∃ b, Step (engineBasePremises relEnv) language a b ∧ (stepWeak relEnv compiled).related b s' := by
  obtain ⟨b, sourceStep, related', -⟩ := (stepWeak_strict compiled).observed related stepped
  exact ⟨b, sourceStep, related'⟩

/-- **Every source step is one firing** from every hosting state. -/
theorem step_fired (compiled : compile language = .ok schemas) {a b : Pattern} {s : SState ℕ}
    (related : (stepWeak relEnv compiled).related a s) (stepped : Step (engineBasePremises relEnv) language a b) :
    ∃ s', (stepSystem ℕ (rootRules schemas)).Step s s' ∧ (stepWeak relEnv compiled).related b s' := by
  obtain ⟨s', step, related', -⟩ := (stepWeak_strict compiled).forward_one related stepped
  exact ⟨s', step, related'⟩

/-! ## Footprint -/

/-- An admitted firing of a one-row rule takes one occurrence and reads none. -/
theorem taken_single {s : SState ℕ} (g : Firing ℕ E (RuleSyntax.Program.ofList (rootRules schemas)) s.frame)
    (admitted : (schematicStep ℕ (rootRules schemas)).Admits (s := s) g) :
    ∃ o, g.selection.taken = [o] ∧ g.selection.read = [] ∧ o ∈ s.present := by
  obtain ⟨-, ⟨-, -, takeLength, readLength, -, -⟩, enabled, -⟩ := (admits_iff g).mp admitted
  have member : g.rule ∈ rootRules schemas := RuleSyntax.Program.mem_ofList.mp g.member
  obtain ⟨p, -, ruleIs⟩ := List.mem_map.mp member
  rw [← ruleIs] at takeLength readLength
  obtain ⟨o, takenIs⟩ : ∃ o, g.selection.taken = [o] :=
    List.length_eq_one_iff.mp (show g.selection.taken.length = 1 from takeLength.symm)
  have readIs : g.selection.read = [] :=
    List.length_eq_zero_iff.mp (show g.selection.read.length = 0 from readLength.symm)
  refine ⟨o, takenIs, readIs, enabled.taken_subset ?_⟩
  show o ∈ g.selection.taken.toFinset
  rw [takenIs]
  exact List.mem_toFinset.mpr (List.mem_singleton_self o)

/-- **A state that hosts a term has one row.** -/
theorem card_present (compiled : compile language = .ok schemas) {a : Pattern} {s : SState ℕ}
    (related : (stepWeak relEnv compiled).related a s) : s.present.card = 1 := by
  obtain ⟨rows, -, bagIs⟩ := (stepWeak_related_iff compiled).mp related
  have counted := congrArg Multiset.card bagIs
  rw [Multiset.card_map, Multiset.card_singleton] at counted
  exact counted

/-- **The footprint of every admitted firing at a hosting state is the whole configuration**, its one row. -/
theorem footprint_eq_present (compiled : compile language = .ok schemas) {a : Pattern} {s : SState ℕ}
    (related : (stepWeak relEnv compiled).related a s) (g : Firing ℕ E (RuleSyntax.Program.ofList (rootRules schemas)) s.frame)
    (admitted : (schematicStep ℕ (rootRules schemas)).Admits (s := s) g) :
    footprint (schematicStep ℕ (rootRules schemas)).toStep g = s.present ∧ s.present.card = 1 := by
  have one := card_present compiled related
  obtain ⟨o, takenIs, readIs, present⟩ := taken_single g admitted
  obtain ⟨only, presentIs⟩ := Finset.card_eq_one.mp one
  have isOnly : o = only := Finset.mem_singleton.mp (presentIs ▸ present)
  refine ⟨?_, one⟩
  ext q
  rw [mem_footprint, presentIs, Finset.mem_singleton]
  show q ∈ g.selection.taken ∨ q ∈ g.selection.read ↔ q = only
  rw [takenIs, readIs, isOnly]
  simp

/-- **Two firings at a hosting state conflict**: neither is admitted after the other, since both take the one row. -/
theorem firings_conflict (compiled : compile language = .ok schemas) {a : Pattern} {s : SState ℕ}
    (related : (stepWeak relEnv compiled).related a s) (f g : Firing ℕ E (RuleSyntax.Program.ofList (rootRules schemas)) s.frame)
    (admittedF : (schematicStep ℕ (rootRules schemas)).Admits (s := s) f)
    (admittedG : (schematicStep ℕ (rootRules schemas)).Admits (s := s) g) :
    ¬ AdmittedAfter (s := s) (schematicStep ℕ (rootRules schemas)).toStep f g := by
  obtain ⟨o, takenF, -, presentF⟩ := taken_single f admittedF
  obtain ⟨o', takenG, -, presentG⟩ := taken_single g admittedG
  obtain ⟨only, presentIs⟩ := Finset.card_eq_one.mp (card_present compiled related)
  have same : o' = o :=
    (Finset.mem_singleton.mp (presentIs ▸ presentG)).trans (Finset.mem_singleton.mp (presentIs ▸ presentF)).symm
  refine not_admittedAfter_of_taken _ (o := o) ?_ ((mem_footprint _).mpr (.inl ?_))
  · show o ∈ f.selection.taken
    rw [takenF]
    exact List.mem_singleton_self o
  · show o ∈ g.selection.taken
    rw [takenG, same]
    exact List.mem_singleton_self o

/-! ## Residue and equations -/

/-- **No proper part of the bag that hosts a term hosts it.** -/
theorem no_residue (compiled : compile language = .ok schemas) {a : Pattern} {M : Multiset Expr}
    (related : (rowsWeak relEnv compiled).related a M) :
    ¬ HoldsResidue (rowsWeak relEnv compiled).related (fun x y : Multiset Expr => x < y) a M := by
  rintro ⟨part, smaller, hosts⟩
  have partIs : @Eq (Multiset Expr) part {encode a} := hosts
  have wholeIs : @Eq (Multiset Expr) M {encode a} := related
  have smaller' : @LT.lt (Multiset Expr) _ part M := smaller
  rw [partIs, wholeIs] at smaller'
  exact lt_irrefl _ smaller'

/-- **A language with an authored equation is refused**, by the existing refusal. -/
theorem compile_refuses_equations {language : LanguageDef.Source} (equations : language.equations ≠ []) :
    compile language = .error .staticEquations := by
  have notEmpty : language.equations.isEmpty = false := by
    cases isIs : language.equations with
    | nil => exact absurd isIs equations
    | cons _ _ => rfl
  simp [compile, notEmpty]

/-- **An accepted language has no authored equation and no algebra declaration.** -/
theorem compile_equationFree {language : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : compile language = .ok schemas) :
    language.equations = [] ∧ language.hasAlgebraDeclarations = false := by
  unfold compile at compiled
  split at compiled
  · rename_i accepted
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at accepted
    exact accepted
  · cases compiled

/-! ## Controls -/

namespace Controls

open RootRewritesOnTheStep.Controls (choice choice_compiles chooseFirst chooseSecond)

/-- `Choose(x, y) = Choose(y, x)`. -/
def swap : Equation where
  name := "choose-swap"
  typeContext := [("x", .base "Term"), ("y", .base "Term")]
  premises := []
  left := .apply "Choose" [.fvar "x", .fvar "y"]
  right := .apply "Choose" [.fvar "y", .fvar "x"]

/-- The choice language with the equation that makes `Choose` commutative. -/
def choiceSwap : LanguageDef.Source := { choice with equations := [swap] }

/-- **Control: with the equation the language is refused**; without it, it compiles. -/
theorem choiceSwap_refused :
    compile choiceSwap = .error .staticEquations ∧ ∃ schemas, compile choice = .ok schemas :=
  ⟨compile_refuses_equations (by simp [choiceSwap]), choice_compiles⟩

/-- **Control: the hosting of the choice language is strict, and the two choices from one hosting state are two
firings that conflict.** -/
theorem choice_hosted (relEnv : RelationEnv) :
    ∃ schemas, ∃ compiled : compile choice = .ok schemas, Strict (stepWeak relEnv compiled) ∧
      ∀ (first second : Pattern) (s : SState ℕ),
        (stepWeak relEnv compiled).related (.apply "Choose" [first, second]) s →
        ∀ f g : Firing ℕ E (RuleSyntax.Program.ofList (rootRules schemas)) s.frame,
          (schematicStep ℕ (rootRules schemas)).Admits (s := s) f →
          (schematicStep ℕ (rootRules schemas)).Admits (s := s) g →
          ¬ AdmittedAfter (s := s) (schematicStep ℕ (rootRules schemas)).toStep f g := by
  obtain ⟨schemas, compiled⟩ := choice_compiles
  exact ⟨schemas, compiled, stepWeak_strict compiled,
    fun _ _ _ related f g admittedF admittedG => firings_conflict compiled related f g admittedF admittedG⟩

end Controls

#print axioms strict_liftWeak
#print axioms stepWeak_strict
#print axioms stepWeak_related_iff_existing
#print axioms firing_observed
#print axioms step_fired
#print axioms footprint_eq_present
#print axioms firings_conflict
#print axioms no_residue
#print axioms compile_refuses_equations
#print axioms compile_equationFree
#print axioms Controls.choiceSwap_refused
#print axioms Controls.choice_hosted

end Mettapedia.GSLT.Compilation.Hosting.FlatRoot
