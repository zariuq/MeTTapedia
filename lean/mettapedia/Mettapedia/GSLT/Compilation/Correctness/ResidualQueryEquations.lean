module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualDeclaredMatches

/-!
# Conditional equations after residual lowering

A core equation has a declaration. When its sides are read by ordinary
matching they are binder-free at arity zero, so both orientations keep
their capture positions. In every other case the declared matcher reads
its occurrence spines. This is why the result below does not require the
raw capture sites of a generated query to equal the source sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

open ContextualStep Match
open Mettapedia.GSLT.LanguageDef (ValidatedLanguageDef)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.EquationPremiseStability (derivedInstance_forward_of_same_grammar)

private theorem plain_of_core {l : LanguageDef.Source} (ok : isResolved l) {e : Equation}
    (member : e ∈ l.equations) (raw : readsRaw e) : keepsPlace e := by
  simp only [isResolved,Bool.and_eq_true,List.all_eq_true] at ok
  have checked := ok.2 e member
  cases b : e.bindings with
  | none => simp [coreEquation,coreRule,b] at checked
  | some spec =>
    simp only [readsRaw,b,Option.isNone_some, Bool.false_or,Bool.and_eq_true] at raw
    exact keepsPlace_of_binderFree raw.1.1 raw.1.2 raw.2

private theorem valid_core {l : LanguageDef.Source} (ok : isResolved l) : l.validate = [] := by
  simp only [isResolved,Bool.and_eq_true,List.isEmpty_iff] at ok
  exact ok.1.1

variable (env : Engine.RelationEnv) {l : LanguageDef.Source} (ok : isResolved l)

include ok in
theorem instanceAt_iff (fuel : Nat) (s t : Pattern) :
    EquationInstanceAt (base (width l) env) (language (width l) l) fuel s t ↔
      EquationInstanceAt (engineBasePremises env) l fuel s t := by
  have tests (e : Equation) (member : e ∈ l.equations) :=
    premisesAt env l fuel (ps := e.premises) (fun _ hp =>
      separated (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,member,hp⟩)))
  have written (e : Equation) (member : e ∈ l.equations) :
      law (width l) e ∈ (language (width l) l).equations := List.mem_map_of_mem member
  have backwards {e : Equation} (member : e ∈ (language (width l) l).equations) :
      ∃ source ∈ l.equations, law (width l) source = e := List.mem_map.mp member
  constructor
  · intro step
    cases step with
    | forward m raw matched ps result _ =>
      obtain ⟨e,member,rfl⟩ := backwards m
      exact .forward member raw matched ((tests e member _ _).mp ps) result (plain_of_core ok member raw)
    | reverse m raw matched ps result _ =>
      obtain ⟨e,member,rfl⟩ := backwards m
      exact .reverse member raw matched ((tests e member _ _).mp ps) result (plain_of_core ok member raw)
    | moving m moved read _ _ _ =>
      exact False.elim (Bool.eq_false_iff.mp moved
        (plain_of_core (core_language _ ok) m (ReferenceStep.readsRaw_of_readsOriented read)))
    | declared m notRaw holds =>
      obtain ⟨e,member,rfl⟩ := backwards m
      exact .declared member notRaw ((declared env l fuel member _ _ _ _).mp holds)
  · intro step
    cases step with
    | forward m raw matched ps result _ =>
      exact .forward (written _ m) raw matched ((tests _ m _ _).mpr ps) result
        (plain_of_core (core_language _ ok) (written _ m) raw)
    | reverse m raw matched ps result _ =>
      exact .reverse (written _ m) raw matched ((tests _ m _ _).mpr ps) result
        (plain_of_core (core_language _ ok) (written _ m) raw)
    | moving m moved read _ _ _ =>
      exact False.elim (Bool.eq_false_iff.mp moved
        (plain_of_core ok m (ReferenceStep.readsRaw_of_readsOriented read)))
    | declared m notRaw holds =>
      exact .declared (written _ m) notRaw ((declared env l fuel m _ _ _ _).mpr holds)

include ok in
theorem equationGenerator_iff (s t : Pattern) :
    EquationGenerator (base (width l) env) (language (width l) l) s t ↔
      EquationGenerator (engineBasePremises env) l s t := by
  let src : ValidatedLanguageDef := ⟨l,valid_core ok⟩
  let dst : ValidatedLanguageDef := ⟨language (width l) l,valid _ (valid_core ok)⟩
  refine or_congr (exists_congr fun fuel => instanceAt_iff env ok fuel s t) ?_
  exact ⟨derivedInstance_forward_of_same_grammar dst src rfl rfl,
    derivedInstance_forward_of_same_grammar src dst rfl rfl⟩

include ok in
theorem equationEquiv_eq :
    EquationEquiv (base (width l) env) (language (width l) l) =
      EquationEquiv (engineBasePremises env) l := by
  apply congrArg Relation.EqvGen
  funext x y
  apply propext
  constructor
  · intro h
    cases h with
    | inContext ctx witness => exact .inContext ctx ((equationGenerator_iff env ok _ _).mp witness)
  · intro h
    cases h with
    | inContext ctx witness => exact .inContext ctx ((equationGenerator_iff env ok _ _).mpr witness)

theorem modulo_iff (source : CoreLanguageDef) (s t : Pattern) :
    StepModuloEquations (base source.namespaceWidth env) source.language s t ↔
      StepModuloEquations (engineBasePremises env) source.presentation s t := by
  induction source using CoreLanguageDef.induction with
  | step l h =>
    rw [CoreLanguageDef.presentation_ofResolved]
    rw [CoreLanguageDef.language_ofResolved]
    simp only [StepModuloEquations,CoreLanguageDef.ofResolved,equationEquiv_eq env h,step_iff]

#print axioms instanceAt_iff
#print axioms equationGenerator_iff
#print axioms equationEquiv_eq
#print axioms modulo_iff

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
