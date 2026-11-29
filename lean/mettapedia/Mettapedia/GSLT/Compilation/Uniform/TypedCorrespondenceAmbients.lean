import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi
import Mettapedia.GSLT.Compilation.Uniform.SortedStepSources

/-!
# The compiled step at the processes: mobile ambients

The mobile ambients with restriction (`AmbientNu`) and with communication besides (`AmbientComm`) move ambients by the
capabilities `In`, `Out` and `Open`, communicate names and capabilities (`CommName`, `CommCap`, in `AmbientComm`
only), and step under a parallel composition, a restriction and an ambient (`ParCong`, `ResCong`, `AmbCong`). Each
presentation is read from its authored `.module` source, the sorts of its variables inferred (`ambientComm_inferred`,
`ambientNu_inferred`), and typed at `Proc` by the checker's verdicts alone, as ρ, π and CCS are
(`TypedCorrespondenceProcessCalculi.typesRedexesAt_proc`).

* **The instances.** Both calculi type their redexes at the processes (`ambientComm_typesRedexesAt`,
  `ambientNu_typesRedexesAt`): every rule is typed at `Proc`, each congruence steps from a variable declared a process,
  `ResCong`'s premise under the restriction's binder, and each left side is constructor-headed or a bag.
* **The compiled step.** The compiler refuses the authored presentations at their first equation with named binders,
  `RestrictionExchange`, which is typed only once the names are erased (`ambientComm_refused`, `ambientNu_refused`). The
  canonical presentation, the one the compiler reads (`EquationRules.compile`), compiles with its equations, and its
  rules are the authored ones (`ambientComm_canonical_rewrites`). So from every process in a context with no variable
  of a collection type, the compiled program of the canonical presentation derives exactly the reference steps of the
  authored presentation, to processes (`ambientComm_compiled`, `ambientNu_compiled`).
* **The step at `Proc` relates processes.** A sorted step at `Proc` from a data term starts at a process, and on data
  the sorted step at `Proc` is the reference step from processes (`ambientComm_sortedStep_iff_step`,
  `ambientNu_sortedStep_iff_step`, by `SortedStepSources.typesRedexesAt_sortedStep_iff_step`).
* **Positive.** `ν x. {open x. 0, x[0]}` steps by `ResCong` through `Open` to `ν x. {0, 0}`; the step is sorted at
  `Proc`, and the compiled program derives it (`open_steps`).
* **Negative: a source with a binder name.** `ν x. …` written with the display name `x` on its binder is no object term
  of any sort, yet the matcher reads no display name, so its sorted step at `Proc` exists (`named_sortedStep`).
* **Negative: a source with an open tail.** `{open #0. 0, #0[0] | r}` is no object term of any sort, yet `Open` matches
  it as the bag without its tail, so its sorted step at `Proc` under the binder exists (`tail_sortedStep`). So the
  source of a sorted step need not be an object term of its sort when it is not data.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../artifacts/oslf-languages/AmbientComm.module"
#module_file "../../../../artifacts/oslf-languages/AmbientNu.module"

namespace Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step ReferenceProfile contextualStep_iff_step)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open DemandTransformation (Derives)
open DemandRules (premiseRelations stepRelation)
open EquationRules (clausesOf clausesOf_spec)
open OrderedMatching (isData)
open Mettapedia.GSLT.LanguageDef.SortedRewritingControls (base_sorted)
open TypedCorrespondenceModules (procSort nameSort ruleScope)
open TypedCorrespondenceProcessCalculi (typesRedexesAt_proc ruleClauses_of_rewrites compiled_at_proc)
open SortedStepSources (engineBasePremises_extending)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## Mobile ambients with communication -/

def ambientComm : LanguageDef := module_language_view% MobileAmbientsComm.language.toOption

theorem ambientComm_loaded : MobileAmbientsComm.language.toOption = some ambientComm := by decide +kernel

theorem ambientComm_valid : ambientComm.validate = [] := by decide_cbv

theorem ambientComm_choice : CollectionChoiceDeterministic ambientComm :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem ambientComm_aligned : ReferenceProfile ambientComm := by
  unfold ReferenceProfile
  decide +kernel

/-- **The inferred sorts**: the bag rests `inner` and `rest`, declared nowhere, are bags of processes, and the
congruences' `S` and `T`, declared nowhere, are processes. -/
theorem ambientComm_inferred :
    ambientComm.rewrites.map (·.typeContext) =
      [[("n", nameSort), ("m", nameSort), ("p", procSort), ("s", procSort),
          ("inner", .collection .hashBag procSort), ("rest", .collection .hashBag procSort)],
        [("n", nameSort), ("m", nameSort), ("p", procSort), ("inner", .collection .hashBag procSort),
          ("rest", .collection .hashBag procSort)],
        [("n", nameSort), ("p", procSort), ("q", procSort), ("rest", .collection .hashBag procSort)],
        [("body", procSort), ("n", nameSort), ("rest", .collection .hashBag procSort)],
        [("body", procSort), ("m", .base "Cap"), ("rest", .collection .hashBag procSort)],
        [("S", procSort), ("rest", .collection .hashBag procSort), ("T", procSort)],
        [("S", procSort), ("T", procSort)],
        [("n", nameSort), ("S", procSort), ("T", procSort)]] := by
  decide +kernel

/-- **Mobile ambients with communication type their redexes at the processes**: `In`, `Open`, `CommName`, `CommCap`
and `ParCong` are bags typed at `Proc`, `Out` and `AmbCong` are headed by the ambient and `ResCong` by the restriction,
its premise typed under the restriction's binder. -/
theorem ambientComm_typesRedexesAt :
    TypesRedexesAt [] ambientComm FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) procSort :=
  typesRedexesAt_proc ambientComm_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

/-- **The compiler refuses the authored presentation** at its first equation with named binders, `RestrictionExchange`,
`ν x0. ν x1. P = ν x1. ν x0. P`: an equation's sides are typed with canonical binders only. -/
theorem ambientComm_refused :
    clausesOf ambientComm [] = .error (.equationUntyped "RestrictionExchange@0") :=
  EquationRules.Controls.eq_error_of_refusalOf (by decide +kernel)

/-- The canonical presentation of mobile ambients with communication: the authored one, its binders' names erased. -/
def ambientCommCanonical : LanguageDef := module_language_view% (some ambientComm.eraseBinderMetadata)

theorem ambientComm_canonical : ambientComm.eraseBinderMetadata = ambientCommCanonical := by decide_cbv

/-- The canonical presentation has the authored rules. -/
theorem ambientComm_canonical_rewrites : ambientCommCanonical.rewrites = ambientComm.rewrites := by decide +kernel

/-- **The compiled step of mobile ambients with communication on processes** is the reference step of the authored
presentation, to processes, in every context with no variable of a collection type. The program is compiled from the
canonical presentation, equations included, as the compiler compiles it. -/
theorem ambientComm_compiled : ∃ program, clausesOf ambientComm.eraseBinderMetadata [] = .ok program ∧
    ∀ {bound : List TypeExpr} {s : Pattern}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      OpenPatternWellSorted ambientComm FreeTypeContext.empty bound procSort s → ∀ w : Expr,
        (Derives (premiseRelations RelationEnv.empty ambientComm) program stepRelation (encode s) w ↔
          ∃ t, w = encode t ∧ Step RelationEnv.empty ambientComm s t ∧
            OpenPatternWellSorted ambientComm FreeTypeContext.empty bound procSort t) := by
  rw [ambientComm_canonical]
  have compiles : (clausesOf ambientCommCanonical []).isOk = true := by decide +kernel
  obtain ⟨program, computed⟩ : ∃ program, clausesOf ambientCommCanonical [] = .ok program := by
    cases outcome : clausesOf ambientCommCanonical [] with
    | ok program => exact ⟨program, rfl⟩
    | error _ => rw [outcome] at compiles; cases compiles
  exact ⟨program, computed, fun inContext sourceObject w =>
    compiled_at_proc ambientComm_valid ambientComm_choice ambientComm_aligned ambientComm_typesRedexesAt
      (ruleClauses_of_rewrites (clausesOf_spec computed).1 ambientComm_canonical_rewrites) inContext sourceObject w⟩

/-- **On data, the sorted step of mobile ambients with communication at `Proc` is the reference step from
processes**, in every context with no variable of a collection type. -/
theorem ambientComm_sortedStep_iff_step {bound : List TypeExpr} {s t : Pattern}
    (inContext : bound ∈ collectionFreeContexts FreeTypeContext.empty) (data : isData s = true) :
    SortedStep (engineBasePremises RelationEnv.empty) ambientComm FreeTypeContext.empty bound procSort s t ↔
      OpenPatternWellSorted ambientComm FreeTypeContext.empty bound procSort s ∧
        Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises RelationEnv.empty) ambientComm s t :=
  SortedStepSources.typesRedexesAt_sortedStep_iff_step ambientComm_typesRedexesAt ambientComm_valid ambientComm_choice (base_sorted ambientComm _)
    (engineBasePremises_extending _ _) (by decide +kernel) inContext data

/-! ## Mobile ambients with restriction -/

def ambientNu : LanguageDef := module_language_view% MobileAmbientsNu.language.toOption

theorem ambientNu_loaded : MobileAmbientsNu.language.toOption = some ambientNu := by decide +kernel

theorem ambientNu_valid : ambientNu.validate = [] := by decide_cbv

theorem ambientNu_choice : CollectionChoiceDeterministic ambientNu :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem ambientNu_aligned : ReferenceProfile ambientNu := by
  unfold ReferenceProfile
  decide +kernel

/-- **The inferred sorts**: the bag rests are bags of processes, and the congruences' `S` and `T` are processes. -/
theorem ambientNu_inferred :
    ambientNu.rewrites.map (·.typeContext) =
      [[("n", nameSort), ("m", nameSort), ("p", procSort), ("s", procSort),
          ("inner", .collection .hashBag procSort), ("rest", .collection .hashBag procSort)],
        [("n", nameSort), ("m", nameSort), ("p", procSort), ("inner", .collection .hashBag procSort),
          ("rest", .collection .hashBag procSort)],
        [("n", nameSort), ("p", procSort), ("q", procSort), ("rest", .collection .hashBag procSort)],
        [("S", procSort), ("rest", .collection .hashBag procSort), ("T", procSort)],
        [("S", procSort), ("T", procSort)],
        [("n", nameSort), ("S", procSort), ("T", procSort)]] := by
  decide +kernel

/-- **Mobile ambients with restriction type their redexes at the processes**: `In`, `Open` and `ParCong` are bags
typed at `Proc`, `Out` and `AmbCong` are headed by the ambient and `ResCong` by the restriction. -/
theorem ambientNu_typesRedexesAt :
    TypesRedexesAt [] ambientNu FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) procSort :=
  typesRedexesAt_proc ambientNu_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

/-- **The compiler refuses the authored presentation**, at `RestrictionExchange`, as for the calculus with
communication. -/
theorem ambientNu_refused :
    clausesOf ambientNu [] = .error (.equationUntyped "RestrictionExchange@0") :=
  EquationRules.Controls.eq_error_of_refusalOf (by decide +kernel)

/-- The canonical presentation of mobile ambients with restriction: the authored one, its binders' names erased. -/
def ambientNuCanonical : LanguageDef := module_language_view% (some ambientNu.eraseBinderMetadata)

theorem ambientNu_canonical : ambientNu.eraseBinderMetadata = ambientNuCanonical := by decide_cbv

/-- The canonical presentation has the authored rules. -/
theorem ambientNu_canonical_rewrites : ambientNuCanonical.rewrites = ambientNu.rewrites := by decide +kernel

/-- **The compiled step of mobile ambients with restriction on processes** is the reference step of the authored
presentation, to processes, in every context with no variable of a collection type, the program compiled from the
canonical presentation. -/
theorem ambientNu_compiled : ∃ program, clausesOf ambientNu.eraseBinderMetadata [] = .ok program ∧
    ∀ {bound : List TypeExpr} {s : Pattern}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      OpenPatternWellSorted ambientNu FreeTypeContext.empty bound procSort s → ∀ w : Expr,
        (Derives (premiseRelations RelationEnv.empty ambientNu) program stepRelation (encode s) w ↔
          ∃ t, w = encode t ∧ Step RelationEnv.empty ambientNu s t ∧
            OpenPatternWellSorted ambientNu FreeTypeContext.empty bound procSort t) := by
  rw [ambientNu_canonical]
  have compiles : (clausesOf ambientNuCanonical []).isOk = true := by decide +kernel
  obtain ⟨program, computed⟩ : ∃ program, clausesOf ambientNuCanonical [] = .ok program := by
    cases outcome : clausesOf ambientNuCanonical [] with
    | ok program => exact ⟨program, rfl⟩
    | error _ => rw [outcome] at compiles; cases compiles
  exact ⟨program, computed, fun inContext sourceObject w =>
    compiled_at_proc ambientNu_valid ambientNu_choice ambientNu_aligned ambientNu_typesRedexesAt
      (ruleClauses_of_rewrites (clausesOf_spec computed).1 ambientNu_canonical_rewrites) inContext sourceObject w⟩

/-- **On data, the sorted step of mobile ambients with restriction at `Proc` is the reference step from processes**,
in every context with no variable of a collection type. -/
theorem ambientNu_sortedStep_iff_step {bound : List TypeExpr} {s t : Pattern}
    (inContext : bound ∈ collectionFreeContexts FreeTypeContext.empty) (data : isData s = true) :
    SortedStep (engineBasePremises RelationEnv.empty) ambientNu FreeTypeContext.empty bound procSort s t ↔
      OpenPatternWellSorted ambientNu FreeTypeContext.empty bound procSort s ∧
        Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises RelationEnv.empty) ambientNu s t :=
  SortedStepSources.typesRedexesAt_sortedStep_iff_step ambientNu_typesRedexesAt ambientNu_valid ambientNu_choice (base_sorted ambientNu _)
    (engineBasePremises_extending _ _) (by decide +kernel) inContext data

/-! ## Controls: opening an ambient under a restriction -/

/-- `{open #0. 0, #0[0]}`: opening the ambient named by the innermost binder, beside it. -/
def openBody : Pattern :=
  .collection .hashBag [.apply "AOpen" [.bvar 0, .apply "AZero" []], .apply "AAmb" [.bvar 0, .apply "AZero" []]] none

/-- `{0, 0}`. -/
def openedBody : Pattern := .collection .hashBag [.apply "AZero" [], .apply "AZero" []] none

/-- `ν x. {open x. 0, x[0]}`, the binder carrying `binder` as its display name. -/
def openProcess (binder : Option String) : Pattern := .apply "ANu" [.lambda binder openBody]

/-- `ν x. {0, 0}`. -/
def openedProcess : Pattern := .apply "ANu" [.lambda none openedBody]

/-- `{open #0. 0, #0[0] | r}`: the bag of `openBody` with the open tail `r`. -/
def tailBody : Pattern :=
  .collection .hashBag [.apply "AOpen" [.bvar 0, .apply "AZero" []], .apply "AAmb" [.bvar 0, .apply "AZero" []]]
    (some "r")

/-- The context of one name, the binder of a restriction. -/
theorem nameContext : [nameSort] ∈ collectionFreeContexts FreeTypeContext.empty :=
  collectionFreeContexts_append (binders := [nameSort])
    (fun _ inside => by rw [List.mem_singleton.mp inside]; rfl) [] nil_mem_collectionFreeContexts_empty

/-- `Open` from `{open #0. 0, #0[0]}` to `{0, 0}`, sorted at `Proc` under one name. -/
theorem openBody_sortedStepAt :
    SortedStepAt (engineBasePremises RelationEnv.empty) ambientComm FreeTypeContext.empty 1 [nameSort] procSort
      openBody openedBody := by
  obtain ⟨_, sort, rules⟩ := ambientComm_typesRedexesAt
  exact stepAt_sortedStepAt ambientComm_valid ambientComm_choice (base_sorted ambientComm _) rules nameContext sort
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (mem_rewriteAt_iff_stepAt.mp (by decide +kernel))

/-- **Positive: opening an ambient under a restriction.** `ν x. {open x. 0, x[0]}` is a process; its reference step
fires `ResCong` through `Open` inside, to `ν x. {0, 0}`; the step is sorted at `Proc`, and the compiled program of the
canonical presentation derives it. -/
theorem open_steps :
    OpenPatternWellSorted ambientComm FreeTypeContext.empty [] procSort (openProcess none) ∧
      Step RelationEnv.empty ambientComm (openProcess none) openedProcess ∧
      SortedStep (engineBasePremises RelationEnv.empty) ambientComm FreeTypeContext.empty [] procSort
        (openProcess none) openedProcess ∧
      ∃ program, clausesOf ambientComm.eraseBinderMetadata [] = .ok program ∧
        Derives (premiseRelations RelationEnv.empty ambientComm) program stepRelation (encode (openProcess none))
          (encode openedProcess) := by
  have object : OpenPatternWellSorted ambientComm FreeTypeContext.empty [] procSort (openProcess none) :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have contextual : Mettapedia.OSLF.MeTTaIL.ContextualStep.Step (engineBasePremises RelationEnv.empty) ambientComm
      (openProcess none) openedProcess :=
    ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩
  have stepped := (contextualStep_iff_step RelationEnv.empty ambientComm ambientComm_aligned).mp contextual
  obtain ⟨program, computed, compiled⟩ := ambientComm_compiled
  refine ⟨object, stepped,
    (ambientComm_typesRedexesAt.step_iff_sortedStep ambientComm_valid ambientComm_choice (base_sorted ambientComm _)
      nil_mem_collectionFreeContexts_empty object).mp contextual,
    program, computed, (compiled nil_mem_collectionFreeContexts_empty object _).mpr ⟨_, rfl, stepped, ?_⟩⟩
  exact checkOpenPatternWellSorted_sound (by decide +kernel)

/-- `ResCong : if S ~> T then ν.S ~> ν.T`, elaborated. -/
def resCong : RewriteRule := ambientComm.rewrites[6]'(by decide +kernel)

theorem resCong_premises : resCong.premises = [.congruence (.fvar "S") (.fvar "T")] := by decide +kernel

/-- **Negative: a source with a binder name.** `ν x. {open x. 0, x[0]}`, its binder carrying the display name `x`, is
not data and no object term of any sort: object terms carry no binder names. The matcher reads no display name, so
`ResCong` matches it, its premise steps the body by `Open`, and the step is sorted at `Proc`. So a sorted step need not
start at an object term of its sort when its source is not data. -/
theorem named_sortedStep :
    isData (openProcess (some "x")) = false ∧
      (∀ type, ¬ OpenPatternWellSorted ambientComm FreeTypeContext.empty [] type (openProcess (some "x"))) ∧
      SortedStep (engineBasePremises RelationEnv.empty) ambientComm FreeTypeContext.empty [] procSort
        (openProcess (some "x")) openedProcess := by
  have bodyStep : SortedStepAt (engineBasePremises RelationEnv.empty) ambientComm FreeTypeContext.empty 1 [nameSort]
      procSort (applyBindings [("S", openBody)] (.fvar "S")) openedBody := by
    rw [show applyBindings [("S", openBody)] (.fvar "S") = openBody by decide +kernel]
    exact openBody_sortedStepAt
  have premises : SortedPremisesAt (engineBasePremises RelationEnv.empty) ambientComm FreeTypeContext.empty 1
      [("S", openBody)] resCong.premises [("T", openedBody), ("S", openBody)] := by
    rw [resCong_premises]
    exact .cons (.congruence (premiseBindings := [("T", openedBody)]) bodyStep (by decide +kernel)
      (by decide +kernel)) (.nil _)
  refine ⟨by decide, fun _ object => absurd object.2.1 (by decide), 2,
    .rule (rule := resCong) (scope := ruleScope ambientComm resCong procSort) (List.getElem_mem _)
      (by decide +kernel) premises (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
      (by decide +kernel)⟩

/-- `Open : {open n. p, n[q], ...rest} ~> {p, q, ...rest}`, elaborated. -/
def openRule : RewriteRule := ambientComm.rewrites[2]'(by decide +kernel)

theorem openRule_premises : openRule.premises = [] := by decide +kernel

/-- The bindings `Open` matches `{open #0. 0, #0[0] | r}` at, its tail unread. -/
def tailBindings : Bindings :=
  [("q", .apply "AZero" []), ("rest", .collection .hashBag [] none), ("p", .apply "AZero" []), ("n", .bvar 0)]

/-- **Negative: a source with an open tail.** `{open #0. 0, #0[0] | r}` is not data and no object term of any sort
under the binder of a name: object terms have no open tails. The matcher reads no tail of the term it matches, so
`Open` matches it as `{open #0. 0, #0[0]}`, and the step to `{0, 0}` is sorted at `Proc`. -/
theorem tail_sortedStep :
    isData tailBody = false ∧
      (∀ type, ¬ OpenPatternWellSorted ambientComm FreeTypeContext.empty [nameSort] type tailBody) ∧
      SortedStep (engineBasePremises RelationEnv.empty) ambientComm FreeTypeContext.empty [nameSort] procSort
        tailBody openedBody := by
  have premises : SortedPremisesAt (engineBasePremises RelationEnv.empty) ambientComm FreeTypeContext.empty 0
      tailBindings openRule.premises tailBindings := by
    rw [openRule_premises]
    exact .nil _
  exact ⟨by decide, fun _ object => absurd object.2.2.1 (by decide), 1,
    .rule (rule := openRule) (scope := ruleScope ambientComm openRule procSort) (List.getElem_mem _)
      (by decide +kernel) premises (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
      (by decide +kernel)⟩

end Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.ambientComm_typesRedexesAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.ambientComm_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.ambientComm_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.ambientComm_sortedStep_iff_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.ambientNu_typesRedexesAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.ambientNu_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.ambientNu_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.ambientNu_sortedStep_iff_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.open_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.named_sortedStep
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients.tail_sortedStep
