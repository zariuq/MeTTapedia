module

public import Mettapedia.GSLT.Compilation.Correctness.IdentityPremises
public import Mettapedia.GSLT.Compilation.Correctness.IndCompilation
public import Mettapedia.GSLT.Compilation.Correctness.ScopedObservations
public import Mettapedia.GSLT.LanguageDef.CalculusExtension
public import Mettapedia.GSLT.LanguageDef.InferenceNewJudgmentConservativity

/-!
# Authored judgment layers and the scoped language underneath

The existing coGSLT of calculus declarations elaborates and validates a
document relative to an object language. After successful admission its
rules are compiled once, with explicit substitution and unused-binder
conditions interpreted by identity judgments. A failed admission has no
program. For every admitted document, successful calls agree exactly with
the author's proof checker.

The underlying language keeps all its rewrites and conditional equations.
A typing question can observe the result of a scoped execution. Such a
question is a semantic predicate precisely when it respects the compiled
equation generators in context. Preservation of types under reduction
remains a property to prove for a particular calculus.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSchema)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.LanguageDef (ValidatedCalculusLanguageDef ValidatedCalculusLanguageExtension)
open Mettapedia.GSLT.LanguageDef.InferenceChecker (Derivation DerivationList checkRaw
  checkRaw_soundness checkRaw_erase)
open Mettapedia.GSLT.LanguageDef.CalculusExtension (AdmittedCalculusAt calculusAdmissionLayer
  proofSearchRealization proofSearchRealization_adequate admit? admitted_erase_eq
  admit?_eq_map_admitCalculus?)
open Mettapedia.GSLT.LanguageDef.InferenceExtension (CalculusSyntax calculusSyntaxGSLT)
open Mettapedia.GSLT.LanguageDef.Extension (CoGSLTLayer)
open Mettapedia.GSLT.Core.ConservativeExtension (CoreLanguage Extension)
open IdentityPremises (Readable presentation lift label label_surjective)
open RawPatterns (objectJudgment? objectFrame)
open IndExecution (Language)

abbrev Program := Presentation IdentityPremises.arity

/-- An authored goal must itself read as an object judgment. -/
def Answer (p : Program) (x : Pattern) : Prop :=
  ∃ j, objectJudgment? x = some j ∧ (p.firings label).calls.leastModel (lift j) ()

def compile (D : ValidatedCalculusLanguageDef) : Program :=
  presentation D.val.rules (IdentityPremises.readable_of_validated D)

theorem answers_iff (D : ValidatedCalculusLanguageDef) (x : Pattern) :
    Answer (compile D) x ↔ Nonempty (Derivation D x) :=
  (IdentityPremises.validated_specialization D x).symm

theorem replay_iff (D : ValidatedCalculusLanguageDef) (x : Pattern) :
    Answer (compile D) x ↔ ∃ p, checkRaw D x p = true := by
  rw [answers_iff]
  exact ⟨fun ⟨d⟩ => ⟨_, checkRaw_erase d⟩, fun ⟨_, checked⟩ => checkRaw_soundness checked⟩

/-- Elaboration, contextual admission and Transform compilation in the
original coGSLT interface. -/
def realization : CoGSLTLayer.Realization calculusAdmissionLayer
    (fun _ => Program) (fun _ => Pattern → Prop) where
  compile L c := compile (AdmittedCalculusAt.checked L c)
  observeSource L c x := Nonempty (Derivation (AdmittedCalculusAt.checked L c) x)
  observeArtifact _ p := Answer p
  adequate L c := funext fun x => propext (answers_iff (AdmittedCalculusAt.checked L c) x)

/-- The declarations and their programs may live in different
universes, since a program carries a type of sites. -/
def read? (L : Syntax.LanguageDef.Source) (d : CalculusSyntax) : Option Program :=
  (calculusAdmissionLayer.elaborate L d).map (realization.compile L)

theorem read_eq (L : Syntax.LanguageDef.Source) (d : CalculusSyntax) :
    read? L d = (admit? L d).map compile := by
  rw [admit?_eq_map_admitCalculus?, Option.map_map]
  rfl

theorem accepted_iff (L : Syntax.LanguageDef.Source) (d : CalculusSyntax) (x : Pattern) :
    (∃ p, read? L d = some p ∧ Answer p x) ↔
      ∃ D, admit? L d = some D ∧ ∃ proof, checkRaw D x proof = true := by
  rw [read_eq]
  constructor
  · rintro ⟨p, h, yes⟩
    obtain ⟨D, accepted, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨D, accepted, (replay_iff D x).mp yes⟩
  · rintro ⟨D, accepted, proof⟩
    exact ⟨compile D, by rw [accepted]; rfl, (replay_iff D x).mpr proof⟩

/-- A change of declaration presentation, by equations and any number
of authoring rewrites, leaves the entire compiled layer unchanged. -/
theorem read_congr (L : Syntax.LanguageDef.Source) {a b : CalculusSyntax}
    (path : calculusSyntaxGSLT.closure.Step a b) : read? L a = read? L b := by
  obtain ⟨c, run, e⟩ := path
  have same := GSLT.MultiStep.rec (S := calculusSyntaxGSLT)
    (motive := fun s t _ => admit? L s = admit? L t)
    (fun _ => rfl)
    (fun step _ ih => (LanguageDef.CalculusExtension.admit?_eq_of_rewrite L step).trans ih) run
  rw [read_eq, read_eq, same, LanguageDef.CalculusExtension.admit?_eq_of_equation L e]

/-- An ordered list of goals has a Transform answer for each occurrence
exactly when the proof-search GSLT reaches its empty goal list. -/
theorem goals_iff (L : Syntax.LanguageDef.Source) (c : AdmittedCalculusAt L) (goals : List Pattern) :
    (∀ x ∈ goals, Answer (compile (c.checked L)) x) ↔
      proofSearchRealization.compile L c goals := by
  rw [proofSearchRealization_adequate]
  constructor
  · intro h
    exact Extensions.derivationList_of_forall _ (fun x mem => (answers_iff _ _).mp (h x mem))
  · rintro ⟨d⟩
    induction goals with
    | nil => simp
    | cons x xs ih =>
      cases d with
      | cons hx hs =>
        rw [List.forall_mem_cons]
        exact ⟨(answers_iff _ _).mpr ⟨hx⟩, ih hs⟩

section Restriction

variable {base larger : CoreLanguage}

/-- An extension's changes of base do not require solving its side
conditions, even if those conditions have cyclic dependencies. -/
def fromExtension (e : Extension base) (h : ∀ r ∈ e.newRules, Readable r) : Program :=
  presentation _ h

theorem derives_iff (e : Extension base) (h : ∀ r ∈ e.newRules, Readable r) (x : Pattern) :
    Answer (fromExtension e h) x ↔ Extensions.Derives e.newRules x :=
  (IdentityPremises.specialization h x).symm

/-- Restriction changes the freshness proof, preserving the old answers. -/
theorem restriction_iff (inc : base.Includes larger) (e : Extension larger)
    (h : ∀ r ∈ e.newRules, Readable r) (x : Pattern) :
    Answer (fromExtension (e.restrict inc) h) x ↔ Extensions.Derives e.newRules x :=
  derives_iff (e.restrict inc) h x

end Restriction

section Guidance

variable (A : Language) (D : ValidatedCalculusLanguageDef)
  (J : Pattern → Pattern)

/-- A judgment on a result is an observation of the raw compiler. -/
def accepts (x : Pattern) : Prop := Answer (compile D) (J x)

/-- A typing judgment descends to an equation-class observation exactly
when its truth respects each compiled equation in context. -/
theorem invariant_iff :
    EquationInvariant (ScopedObservations.steps A) (accepts D J) ↔
      ∀ k (c : Mettapedia.OSLF.MeTTaIL.DerivedContexts.OneHoleContext) x y,
        ConditionalExecution.root (ConditionalExecution.layer A.stage.compile k)
          A.stage.compile x y →
        (Nonempty (Derivation D (J (c.fill x))) ↔ Nonempty (Derivation D (J (c.fill y)))) := by
  rw [ScopedObservations.contextual_iff]
  simp only [accepts, answers_iff]

/-- Search over raw paths for a result satisfying the judgment. The
hypothesis on equations is needed only for a semantic observation. -/
theorem reachable (P : EquationPredicate A.stage.source)
    (reads : ∀ x : Pattern, P.val x ↔ Nonempty (Derivation D (J x))) (x : Pattern) :
    (semanticReach A.stage.source P).val x ↔
      ∃ y, A.stage.Run A.select x y ∧ accepts D J y := by
  rw [← ScopedObservations.may_iff A, ScopedObservations.may_run]
  exact exists_congr fun y => and_congr_right fun _ =>
    (reads y).trans (answers_iff _ _).symm

/-- A subject-reduction law can be checked on the actual one-contraction
graph. Neither declaration admission nor plain reachability implies it. -/
theorem preservation_iff :
    (∀ x y, A.stage.source.Step x y → Nonempty (Derivation D (J x)) →
      Nonempty (Derivation D (J y))) ↔
    (∀ x y, (ScopedObservations.steps A).Step x y → accepts D J x → accepts D J y) := by
  simp only [accepts, answers_iff]
  exact ⟨fun h x y s => h x y ((ScopedObservations.outgoing_iff A x y).mp s),
    fun h x y s => h x y ((ScopedObservations.outgoing_iff A x y).mpr s)⟩

/-- Compile a declaration over its actual source language, run the
scoped machine, and ask the resulting judgment layer about an output.
The right-hand witness is an ordinary source path and a replayable
proof. The stability premise can be discharged by `invariant_iff`. -/
theorem authored_result {d : CalculusSyntax}
    (admitted : admit? A.stage.language d = some D)
    (stable : EquationInvariant (ScopedObservations.steps A) (accepts D J)) (x : Pattern) :
    D.val.toSource = A.stage.language ∧ read? A.stage.language d = some (compile D) ∧
    ((∃ y, A.stage.Run A.select x y ∧ Answer (compile D) (J y)) ↔
      ∃ z, A.stage.source.MultiStep x z ∧ ∃ proof, checkRaw D (J z) proof = true) := by
  refine ⟨admitted_erase_eq admitted, by rw [read_eq, admitted]; rfl, ?_⟩
  let P := (ScopedObservations.compile A).toOperational.equationMap.pullback
    ⟨accepts D J, stable⟩
  exact (reachable A D J P (fun z => answers_iff D (J z)) x).symm.trans
    (exists_congr fun z => and_congr_right fun _ => replay_iff D (J z))

end Guidance

end Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions
