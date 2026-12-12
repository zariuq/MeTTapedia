module

public import Mettapedia.GSLT.Compilation.Correctness.SubstitutionReading

/-!
# Side conditions are metavariable substitutions

The authored rule checker runs two kinds of side condition over the arguments of a rule instance. An explicit
substitution asks that the result argument be the body argument with its innermost bound variable replaced by
the replacement argument. An unused binder's elimination asks that the body argument be the result argument
under one more binder, which it does not use. In the signature of a rule's formals both are terms: the result
is the body plugged by the replacement, `inst body replacement`, and the body is the result weakened.

Side conditions in solved form (`Solved`) are therefore one assignment of the formals to themselves,
`solution`: a solved formal goes to its term, every other formal to itself. Composed with the solution, any
assignment of the formals writes back arguments on which every side condition holds
(`sideConditions_hold_solved`). Conversely, where the side conditions hold, the composite of the assignment
valid arguments give writes back those same arguments (`lookup_solved_assignmentOf`). No side condition is
evaluated: substitution and weakening are the signature's own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RawPatterns

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSideCondition RuleSchema)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVar dropBVar?)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment Judgment generator)
open Mettapedia.GSLT.LanguageDef.InferenceChecker

/-! ## Side conditions in solved form -/

/-- **What a side condition solves a formal as**: a body plugged by a replacement, or an inner formal under one
more, unused, binder. -/
inductive Solution where
  | plug (body replacement : String)
  | weaken (inner : String)
  deriving DecidableEq

/-- The formal a side condition solves, by name, with its solution. Formals are read by position. -/
def solves (formals : List (String × Nat)) : RuleSideCondition → Option (String × Solution)
  | .explicitSubstitution _ body replacement result =>
      match formals[body]?, formals[replacement]?, formals[result]? with
      | some (bodyName, _), some (replacementName, _), some (resultName, _) =>
          some (resultName, .plug bodyName replacementName)
      | _, _, _ => none
  | .unusedBinderElimination _ body result =>
      match formals[body]?, formals[result]? with
      | some (bodyName, _), some (resultName, _) => some (bodyName, .weaken resultName)
      | _, _ => none

/-- The formals a side condition reads, by name. -/
def reads (formals : List (String × Nat)) : RuleSideCondition → List String
  | .explicitSubstitution _ body replacement _ =>
      (formals[body]?.map Prod.fst).toList ++ (formals[replacement]?.map Prod.fst).toList
  | .unusedBinderElimination _ _ result => (formals[result]?.map Prod.fst).toList

/-- **The solution of a formal**: what the first side condition solving it says. -/
def solutionOf (formals : List (String × Nat)) (conditions : List RuleSideCondition) (name : String) :
    Option Solution :=
  conditions.findSome? fun condition =>
    (solves formals condition).bind fun entry => if entry.1 = name then some entry.2 else none

/-- **Solvable side conditions**: side conditions solving one formal agree, and no side condition reads a solved
formal. -/
structure Solvable (formals : List (String × Nat)) (conditions : List RuleSideCondition) : Prop where
  agree : ∀ condition ∈ conditions, ∀ entry ∈ (solves formals condition).toList,
    solutionOf formals conditions entry.1 = some entry.2
  free : ∀ condition ∈ conditions, ∀ name ∈ reads formals condition, solutionOf formals conditions name = none

/-- **Side conditions in solved form**: solvable, over formals with distinct names, and each declared at the
depths its operation needs. The authored rule checker validates the last two (`solved_of_isValidIn`). -/
structure Solved (formals : List (String × Nat)) (conditions : List RuleSideCondition) : Prop extends
    Solvable formals conditions where
  distinct : (formals.map Prod.fst).Nodup
  valid : ∀ condition ∈ conditions, RuleSideCondition.isValidFor formals condition = true

/-- No side conditions are solvable. -/
theorem solvable_nil {formals : List (String × Nat)} : Solvable formals [] :=
  ⟨(fun _ member => nomatch member), (fun _ member => nomatch member)⟩

/-- No side conditions, over formals with distinct names, are in solved form. -/
theorem solved_nil {formals : List (String × Nat)} (distinct : (formals.map Prod.fst).Nodup) :
    Solved formals [] :=
  ⟨solvable_nil, distinct, (fun _ member => nomatch member)⟩

/-- Erasing duplicates never lengthens a list. -/
theorem eraseDups_length_le : ∀ (values : List String), values.eraseDups.length ≤ values.length := by
  intro values
  induction hsize : values.length using Nat.strong_induction_on generalizing values with
  | ind size ih =>
      cases values with
      | nil => simp
      | cons value values =>
          simp only [List.eraseDups_cons, List.length_cons] at hsize ⊢
          have filtered := List.length_filter_le (fun other => !other == value) values
          have inner := ih _ (by omega) (values := values.filter fun other => !other == value) rfl
          omega

/-- **A list whose duplicate erasure keeps its length has no duplicates**: the check the authored rule checker
makes of a rule's formal names. -/
theorem nodup_of_eraseDups_length : ∀ {values : List String}, values.eraseDups.length = values.length →
    values.Nodup := by
  intro values
  induction hsize : values.length using Nat.strong_induction_on generalizing values with
  | ind size ih =>
      intro same
      cases values with
      | nil => exact List.nodup_nil
      | cons value values =>
          simp only [List.eraseDups_cons, List.length_cons] at same hsize
          have filtered := List.length_filter_le (fun other => !other == value) values
          have bound := eraseDups_length_le (values.filter fun other => !other == value)
          have keeps : (values.filter fun other => !other == value).length = values.length := by omega
          have kept := List.length_filter_eq_length_iff.mp keeps
          have whole : (values.filter fun other => !other == value) = values := List.filter_eq_self.mpr kept
          refine List.nodup_cons.mpr ⟨fun member => ?_, ?_⟩
          · have refused := kept value member
            simp at refused
          · have inner := ih _ (by omega) (values := values.filter fun other => !other == value) rfl (by omega)
            rwa [whole] at inner

/-- **A rule the authored checker validates has its side conditions in solved form once they are
solvable**: the checker already checks distinct formal names and the depths of each side condition. -/
theorem solved_of_isValidIn {definition : Mettapedia.GSLT.LanguageDef.CalculusLanguageDef} {rule : RuleSchema}
    (valid : RuleSchema.isValidIn definition rule = true)
    (solvable : Solvable rule.metavariables rule.sideConditions) :
    Solved rule.metavariables rule.sideConditions := by
  simp only [RuleSchema.isValidIn, Bool.and_eq_true] at valid
  obtain ⟨locallyValid, _, sides⟩ := valid
  simp only [RuleSchema.isLocallyValid, Bool.and_eq_true, beq_iff_eq, and_assoc] at locallyValid
  exact ⟨solvable, nodup_of_eraseDups_length locallyValid.2.2.1, List.all_eq_true.mp sides⟩

/-! ## The solution, as an assignment -/

/-- The solution of one formal, given what solves it. -/
def solveFormal (formals : List (String × Nat)) (name : String) :
    (depth : Nat) → (name, depth) ∈ formals → Option Solution →
      Term (Sig (formalArity formals)) (List.replicate depth .pattern) .pattern
  | depth, inside, none => generator (formalArity formals) ⟨(name, depth), inside⟩
  | depth, inside, some (.plug body replacement) =>
      if hb : (body, depth + 1) ∈ formals then
        if hr : (replacement, depth) ∈ formals then
          inst (generator (formalArity formals) ⟨(body, depth + 1), hb⟩)
            (generator (formalArity formals) ⟨(replacement, depth), hr⟩)
        else generator (formalArity formals) ⟨(name, depth), inside⟩
      else generator (formalArity formals) ⟨(name, depth), inside⟩
  | 0, inside, some (.weaken _) => generator (formalArity formals) ⟨(name, 0), inside⟩
  | depth + 1, inside, some (.weaken inner) =>
      if hi : (inner, depth) ∈ formals then weaken (generator (formalArity formals) ⟨(inner, depth), hi⟩)
      else generator (formalArity formals) ⟨(name, depth + 1), inside⟩

/-- **The solution of side conditions, as an assignment of the formals to themselves**: a formal solved as a
plugged body is that body plugged by the replacement, one solved as a weakened formal is that formal weakened,
and every other formal is itself. -/
def solution (formals : List (String × Nat)) (conditions : List RuleSideCondition) :
    Assignment (formalArity formals) (formalArity formals)
  | ⟨(name, depth), inside⟩ => solveFormal formals name depth inside (solutionOf formals conditions name)

/-- An assignment of the formals, after the solution. -/
def solved (formals : List (String × Nat)) (conditions : List RuleSideCondition)
    (τ : Assignment (formalArity formals) objects) : Assignment (formalArity formals) objects :=
  fun formal => ContextualFamily.instantiate τ (solution formals conditions formal)

variable {formals : List (String × Nat)} {conditions : List RuleSideCondition}

/-- A judgment over the formals, with the solution substituted. -/
def solveJudgment (formals : List (String × Nat)) (conditions : List RuleSideCondition)
    (judgment : Judgment judgmentArity (formalFrame formals)) : Judgment judgmentArity (formalFrame formals) :=
  Judgment.instantiate (F := formalFrame formals) (G := formalFrame formals) (solution formals conditions) judgment

/-- Instantiating a solved judgment is instantiating the judgment after the solution. -/
theorem instantiate_solveJudgment (τ : Assignment (formalArity formals) objects)
    (judgment : Judgment judgmentArity (formalFrame formals)) :
    Judgment.instantiate (G := objectFrame) τ (solveJudgment formals conditions judgment) =
      Judgment.instantiate (G := objectFrame) (solved formals conditions τ) judgment := by
  obtain ⟨head, context, arguments⟩ := judgment
  exact congrArg (fun arguments => (⟨head, context, arguments⟩ : Judgment judgmentArity objectFrame))
    (ContextualFamily.instantiateArgs_comp (solution formals conditions) τ arguments)

theorem solved_of_none (τ : Assignment (formalArity formals) objects) {name : String} {depth : Nat}
    (inside : (name, depth) ∈ formals) (found : solutionOf formals conditions name = none) :
    solved formals conditions τ ⟨(name, depth), inside⟩ = τ ⟨(name, depth), inside⟩ := by
  simp only [solved, solution, found, solveFormal, ContextualFamily.instantiate_generator]

/-- **A plugged body, written back, is the checker's substitution** of the replacement into the body. -/
theorem untranslate_solved_plug (τ : Assignment (formalArity formals) objects) {name body replacement : String}
    {depth : Nat} (inside : (name, depth) ∈ formals)
    (found : solutionOf formals conditions name = some (.plug body replacement))
    (hb : (body, depth + 1) ∈ formals) (hr : (replacement, depth) ∈ formals) :
    untranslate noWritten (solved formals conditions τ ⟨(name, depth), inside⟩) =
      instantiateBVar (untranslate noWritten (τ ⟨(replacement, depth), hr⟩))
        (untranslate noWritten (τ ⟨(body, depth + 1), hb⟩)) := by
  have unfolded : solved formals conditions τ ⟨(name, depth), inside⟩ =
      ContextualFamily.instantiate τ (inst (generator (formalArity formals) ⟨(body, depth + 1), hb⟩)
        (generator (formalArity formals) ⟨(replacement, depth), hr⟩)) := by
    simp [solved, solution, found, solveFormal, hb, hr]
  rw [unfolded, inst, ContextualFamily.instantiate_bind, ContextualFamily.instantiate_generator]
  have plugged : (fun sort index => ContextualFamily.instantiate τ
      (extend (generator (formalArity formals) ⟨(replacement, depth), hr⟩) sort index)) =
        extend (τ ⟨(replacement, depth), hr⟩) := by
    funext sort index
    cases index with
    | zero => exact ContextualFamily.instantiate_generator τ _
    | succ index => rfl
  rw [plugged]
  exact untranslate_bind_extend _ _

/-- **A weakened formal, written back, is the checker's lifting** of that formal's argument by one binder. -/
theorem untranslate_solved_weaken (τ : Assignment (formalArity formals) objects) {name inner : String}
    {depth : Nat} (inside : (name, depth + 1) ∈ formals)
    (found : solutionOf formals conditions name = some (.weaken inner)) (hi : (inner, depth) ∈ formals) :
    untranslate noWritten (solved formals conditions τ ⟨(name, depth + 1), inside⟩) =
      liftBVars 0 1 (untranslate noWritten (τ ⟨(inner, depth), hi⟩)) := by
  have unfolded : solved formals conditions τ ⟨(name, depth + 1), inside⟩ =
      ContextualFamily.instantiate τ
        (weaken (t := Kind.pattern) (generator (formalArity formals) ⟨(inner, depth), hi⟩)) := by
    simp [solved, solution, found, solveFormal, hi]
  rw [unfolded, weaken, ContextualFamily.instantiate_rename, ContextualFamily.instantiate_generator]
  exact untranslate_weaken _

/-! ## Positions and names -/

theorem getElem?_argumentsOf (τ : Assignment (formalArity formals) objects) {index : Nat}
    {formal : String × Nat} (found : formals[index]? = some formal) :
    (argumentsOf formals τ)[index]? =
      some (untranslate noWritten (τ ⟨formal, List.mem_of_getElem? found⟩)) := by
  have inside : formal ∈ formals := List.mem_of_getElem? found
  simp [argumentsOf, found, inside]

/-- With distinct names, the checker's lookup of a formal reads the argument at the formal's position. -/
theorem lookup_eq_getElem? : ∀ {formals : List (String × Nat)} {arguments : List Pattern} {index : Nat}
    {name : String} {depth : Nat}, (formals.map Prod.fst).Nodup → formals.length = arguments.length →
      formals[index]? = some (name, depth) → lookupArgumentAt? formals arguments name depth = arguments[index]?
  | [], _, _, _, _, _, _, found => by simp at found
  | _ :: _, [], _, _, _, _, lengths, _ => by simp at lengths
  | formal :: formals, argument :: arguments, 0, name, depth, _, _, found => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simp [lookupArgumentAt?]
  | formal :: formals, argument :: arguments, index + 1, name, depth, distinct, lengths, found => by
      simp only [List.getElem?_cons_succ] at found
      simp only [List.map_cons, List.nodup_cons] at distinct
      have other : formal ≠ (name, depth) := by
        intro same
        apply distinct.1
        rw [same]
        exact List.mem_map.mpr ⟨_, List.mem_of_getElem? found, rfl⟩
      simp only [lookupArgumentAt?, other, ↓reduceIte, List.getElem?_cons_succ]
      exact lookup_eq_getElem? distinct.2 (by simpa using lengths) found

/-- With distinct names, a name is declared at one depth. -/
theorem depth_eq_of_mem (distinct : (formals.map Prod.fst).Nodup) {name : String} {first second : Nat}
    (one : (name, first) ∈ formals) (two : (name, second) ∈ formals) : first = second := by
  have same := List.inj_on_of_nodup_map distinct one two rfl
  simpa using same

/-! ## Both directions -/

/-- **On the arguments an assignment writes back after the solution, every side condition holds.** -/
theorem sideConditions_hold_solved (solvedForm : Solved formals conditions)
    (τ : Assignment (formalArity formals) objects) :
    conditions.all (RuleSideCondition.holds (argumentsOf formals (solved formals conditions τ))) = true := by
  rw [List.all_eq_true]
  intro condition member
  have valid := solvedForm.valid condition member
  have agree := solvedForm.agree condition member
  have free := solvedForm.free condition member
  cases condition with
  | explicitSubstitution ambient body replacement result =>
      simp only [RuleSideCondition.isValidFor] at valid
      cases hb : formals[body]? with
      | none => simp [hb] at valid
      | some bodyFormal =>
      cases hr : formals[replacement]? with
      | none => simp [hb, hr] at valid
      | some replacementFormal =>
      cases hres : formals[result]? with
      | none => simp [hb, hr, hres] at valid
      | some resultFormal =>
      obtain ⟨bodyName, bodyDepth⟩ := bodyFormal
      obtain ⟨replacementName, replacementDepth⟩ := replacementFormal
      obtain ⟨resultName, resultDepth⟩ := resultFormal
      simp only [hb, hr, hres, Bool.and_eq_true, beq_iff_eq, and_assoc] at valid
      obtain ⟨rfl, rfl, rfl⟩ := valid
      have solvedAs : solutionOf formals conditions resultName = some (.plug bodyName replacementName) :=
        agree (resultName, .plug bodyName replacementName) (by simp [solves, hb, hr, hres])
      have bodyFree : solutionOf formals conditions bodyName = none := free _ (by simp [reads, hb, hr])
      have replacementFree : solutionOf formals conditions replacementName = none :=
        free _ (by simp [reads, hb, hr])
      have inB := List.mem_of_getElem? hb
      have inR := List.mem_of_getElem? hr
      have inRes := List.mem_of_getElem? hres
      simp [RuleSideCondition.holds, getElem?_argumentsOf _ hb, getElem?_argumentsOf _ hr,
        getElem?_argumentsOf _ hres, solved_of_none τ inB bodyFree, solved_of_none τ inR replacementFree,
        untranslate_solved_plug τ inRes solvedAs inB inR]
  | unusedBinderElimination ambient body result =>
      simp only [RuleSideCondition.isValidFor] at valid
      cases hb : formals[body]? with
      | none => simp [hb] at valid
      | some bodyFormal =>
      cases hres : formals[result]? with
      | none => simp [hb, hres] at valid
      | some resultFormal =>
      obtain ⟨bodyName, bodyDepth⟩ := bodyFormal
      obtain ⟨resultName, resultDepth⟩ := resultFormal
      simp only [hb, hres, Bool.and_eq_true, beq_iff_eq] at valid
      obtain ⟨rfl, rfl⟩ := valid
      have solvedAs : solutionOf formals conditions bodyName = some (.weaken resultName) :=
        agree (bodyName, .weaken resultName) (by simp [solves, hb, hres])
      have resultFree : solutionOf formals conditions resultName = none := free _ (by simp [reads, hres])
      have inB := List.mem_of_getElem? hb
      have inRes := List.mem_of_getElem? hres
      simp [RuleSideCondition.holds, getElem?_argumentsOf _ hb, getElem?_argumentsOf _ hres,
        untranslate_solved_weaken τ inB solvedAs inRes, solved_of_none τ inRes resultFree,
        dropBVar?_eq_some_iff]

/-- **Where the side conditions hold, the solution writes back the arguments themselves**: after the solution,
the assignment valid arguments give looks up, at every formal, the argument there. -/
theorem lookup_solved_assignmentOf (solvedForm : Solved formals conditions) {arguments : List Pattern}
    (valid : argumentsValidAt formals arguments = true)
    (hold : conditions.all (RuleSideCondition.holds arguments) = true) (name : String) (depth : Nat) :
    lookupArgumentAt? formals (argumentsOf formals (solved formals conditions (assignmentOf formals arguments)))
        name depth = lookupArgumentAt? formals arguments name depth := by
  by_cases inside : (name, depth) ∈ formals
  swap
  · rw [lookup_eq_none inside, lookup_eq_none inside]
  rw [lookup_argumentsOf formals _ inside]
  have lengths := argumentsValidAt_length valid
  have own : ∀ {other : String} {otherDepth : Nat} (member : (other, otherDepth) ∈ formals),
      some (untranslate noWritten (assignmentOf formals arguments ⟨(other, otherDepth), member⟩)) =
        lookupArgumentAt? formals arguments other otherDepth := fun member => by
    rw [← lookup_argumentsOf formals _ member]
    exact lookup_argumentsOf_assignmentOf formals valid _ _
  cases found : solutionOf formals conditions name with
  | none =>
      rw [solved_of_none _ inside found]
      exact own inside
  | some solved' =>
      obtain ⟨condition, member, solves'⟩ := List.exists_of_findSome?_eq_some found
      have holdsHere := List.all_eq_true.mp hold condition member
      have validHere := solvedForm.valid condition member
      cases condition with
      | explicitSubstitution ambient body replacement result =>
          simp only [RuleSideCondition.isValidFor] at validHere
          cases hb : formals[body]? with
          | none => simp [hb] at validHere
          | some bodyFormal =>
          cases hr : formals[replacement]? with
          | none => simp [hb, hr] at validHere
          | some replacementFormal =>
          cases hres : formals[result]? with
          | none => simp [hb, hr, hres] at validHere
          | some resultFormal =>
          obtain ⟨bodyName, bodyDepth⟩ := bodyFormal
          obtain ⟨replacementName, replacementDepth⟩ := replacementFormal
          obtain ⟨resultName, resultDepth⟩ := resultFormal
          simp only [hb, hr, hres, Bool.and_eq_true, beq_iff_eq, and_assoc] at validHere
          obtain ⟨rfl, rfl, rfl⟩ := validHere
          simp only [solves, hb, hr, hres, Option.bind_some] at solves'
          by_cases same : resultName = name
          swap
          · simp [same] at solves'
          subst same
          simp only [ite_true, Option.some.injEq] at solves'
          subst solves'
          have inB := List.mem_of_getElem? hb
          have inR := List.mem_of_getElem? hr
          have inRes := List.mem_of_getElem? hres
          obtain rfl := depth_eq_of_mem solvedForm.distinct inside inRes
          rw [untranslate_solved_plug _ inside found inB inR]
          have bodyRead := (own inB).trans (lookup_eq_getElem? solvedForm.distinct lengths hb)
          have replacementRead := (own inR).trans (lookup_eq_getElem? solvedForm.distinct lengths hr)
          rw [lookup_eq_getElem? solvedForm.distinct lengths hres]
          simp only [RuleSideCondition.holds, ← bodyRead, ← replacementRead] at holdsHere
          cases hz : arguments[result]? with
          | none => simp [hz] at holdsHere
          | some z =>
              simp only [hz, decide_eq_true_eq] at holdsHere
              rw [holdsHere]
      | unusedBinderElimination ambient body result =>
          simp only [RuleSideCondition.isValidFor] at validHere
          cases hb : formals[body]? with
          | none => simp [hb] at validHere
          | some bodyFormal =>
          cases hres : formals[result]? with
          | none => simp [hb, hres] at validHere
          | some resultFormal =>
          obtain ⟨bodyName, bodyDepth⟩ := bodyFormal
          obtain ⟨resultName, resultDepth⟩ := resultFormal
          simp only [hb, hres, Bool.and_eq_true, beq_iff_eq] at validHere
          obtain ⟨rfl, rfl⟩ := validHere
          simp only [solves, hb, hres, Option.bind_some] at solves'
          by_cases same : bodyName = name
          swap
          · simp [same] at solves'
          subst same
          simp only [ite_true, Option.some.injEq] at solves'
          subst solves'
          have inB := List.mem_of_getElem? hb
          have inRes := List.mem_of_getElem? hres
          obtain rfl := depth_eq_of_mem solvedForm.distinct inside inB
          rw [untranslate_solved_weaken _ inside found inRes]
          have resultRead := (own inRes).trans (lookup_eq_getElem? solvedForm.distinct lengths hres)
          rw [lookup_eq_getElem? solvedForm.distinct lengths hb]
          simp only [RuleSideCondition.holds, ← resultRead] at holdsHere
          cases hz : arguments[body]? with
          | none => simp [hz] at holdsHere
          | some z =>
              simp only [hz, decide_eq_true_eq, dropBVar?_eq_some_iff] at holdsHere
              rw [holdsHere]

#print axioms sideConditions_hold_solved
#print axioms lookup_solved_assignmentOf

end Mettapedia.GSLT.Compilation.Correctness.RawPatterns
