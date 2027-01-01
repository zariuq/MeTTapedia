module

public import Mettapedia.GSLT.Compilation.Hosting.DemandRoute

/-!
# The compiler, rule by rule

The uniform compiler (`EquationRules.clausesOf`) moves a run along one relation, `EquationRules.moveRelation`, by two
clauses: the move by a step (`stepMoveClause`), which asks the step relation at the term of the place, and the move by
an equation step (`equationMoveClause`). So every move of its run is asked (`DemandRun.compile_asksFirst`), and the
demand route seeds the move relation at every term.

**Unfolding** the move by a step through a clause of the step relation (`placedClause`) gives the clause at a place,
whose context and sort are two unknowns apart from the clause's own: one move clause per rule. Unfolding keeps the least
model: every instance of an unfolded clause is an instance of the move by a step whose question the rule's clause
answers (`placed_derivable`), and adding derivable clauses to a program adds no derivation (`derives_append`).

The **run rule by rule** (`perRuleRules`) holds the compiled clauses, the unfolded ones and, unless the language is
equation-free, the move by an equation step (`hostedClauses`); it hosts exactly these at the current row and seeds
nothing (`Premises.PerRule.composedRules`). The compiled move clauses stay in its program and never fire.

* **Correct**: the hosted clauses cover the moves (`perRule_covers`), so every presentation the compiler accepts is
  hosted in the may sense by its run rule by rule (`compileAt_perRule_may`), as by its demand route
  (`DemandRoute.compileAt_may`).
* **One firing per rule that asks nothing** (`perRule_direct`): a clause of the step relation that asks no question
  moves the image of a term at a place to the image of its successor in one firing.
* **Quiet where no rule applies** (`perRule_quiet`): in an equation-free language, the image of a term that no clause of
  the step relation matches has no firing. The seed of the demand route fires at every image
  (`DemandRoute.atRow_fires`).
* **Negative control** (`stepMove_starts`): the move by a step, hosted as it is, starts an instance at the image of
  every place, whether or not a rule applies there; it is a seed of the whole step relation in another form.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting (MayHosting)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (Relations RuleWithCondition Condition programSystem relationGraph rows specialized)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Uniform.EquationRules (moveRelation stepMoveClause equationMoveClause moveClauses
  placeTerm inst_placeTerm)
open DemandRules (premiseRelations)
open QueryPremises (DataRows)
open TypedEquations (ObjectMove)
open Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule (conditionsOf Covers composedRules startRule start_mem
  direct_moves image_quiet goals_hold conditions_hold)
open Mettapedia.GSLT.Compilation.Hosting.DemandRoute (composedMay)

variable {R : Relations}

/-! ## Adding derivable clauses -/

variable (R) in
/-- **A clause is derivable in a program** when each of its instances whose goals hold in the program's least model is
in that least model. -/
def Derivable (program : List Clause) (d : Clause) : Prop :=
  ∀ θ : ℕ → Expr, (∀ g ∈ d.body, goalHolds R (Derives R program) θ g) →
    Derives R program d.relation (inst θ d.input) (inst θ d.output)

theorem derivesAt_append_left {program extra : List Clause} :
    ∀ {depth relation : ℕ} {x y : Expr}, DerivesAt R program depth relation x y →
      DerivesAt R (program ++ extra) depth relation x y
  | 0, _, _, _, derived => derived.elim
  | _ + 1, _, _, _, derived => by
      obtain ⟨c, member, relationIs, θ, inputIs, outputIs, goals⟩ := derived
      exact ⟨c, List.mem_append_left _ member, relationIs, θ, inputIs, outputIs,
        fun g inside => goalHolds_mono (fun _ _ _ held => derivesAt_append_left held) (goals g inside)⟩

theorem derives_of_extended {program extra : List Clause} (derivable : ∀ d ∈ extra, Derivable R program d) :
    ∀ {depth relation : ℕ} {x y : Expr}, DerivesAt R (program ++ extra) depth relation x y →
      Derives R program relation x y
  | 0, _, _, _, derived => derived.elim
  | _ + 1, _, _, _, derived => by
      obtain ⟨c, member, rfl, θ, rfl, rfl, goals⟩ := derived
      have goals' : ∀ g ∈ c.body, goalHolds R (Derives R program) θ g := fun g inside =>
        goalHolds_mono (fun _ _ _ held => derives_of_extended derivable held) (goals g inside)
      rcases List.mem_append.mp member with inProgram | inExtra
      · exact derives_of_clause inProgram θ goals'
      · exact derivable c inExtra θ goals'

/-- **Adding derivable clauses keeps the least model.** -/
theorem derives_append {program extra : List Clause} (derivable : ∀ d ∈ extra, Derivable R program d)
    {relation : ℕ} {x y : Expr} : Derives R (program ++ extra) relation x y ↔ Derives R program relation x y :=
  ⟨fun ⟨_, derived⟩ => derives_of_extended derivable derived,
    fun ⟨depth, derived⟩ => ⟨depth, derivesAt_append_left derived⟩⟩

/-! ## Unfolding the move by a step -/

/-- The unknowns a clause mentions. -/
def clauseUnknowns (c : Clause) : List ℕ := unknowns c.input ++ unknowns c.output ++ c.body.flatMap goalUnknowns

/-- An unknown greater than every unknown of a clause. -/
def apart (c : Clause) : ℕ := (clauseUnknowns c).sum + 1

theorem lt_apart {c : Clause} {x : ℕ} (inside : x ∈ clauseUnknowns c) : x < apart c :=
  Nat.lt_succ_of_le (List.le_sum_of_mem inside)

/-- **A clause of the step relation, unfolded into the move**: the clause at a place, whose context and sort are the
two unknowns `apart c` and `apart c + 1`. -/
def placedClause (c : Clause) : Clause :=
  { relation := moveRelation,
    input := placeTerm (.var (apart c)) (.var (apart c + 1)) c.input,
    output := placeTerm (.var (apart c)) (.var (apart c + 1)) c.output,
    body := c.body }

/-- The values of an unfolded clause's unknowns: the clause's own, and the context and sort at the two apart. -/
def placedValues (c : Clause) (θ : ℕ → Expr) (context sort : Expr) : ℕ → Expr :=
  fun x => if x = apart c then context else if x = apart c + 1 then sort else θ x

theorem placedValues_agree {c : Clause} {θ : ℕ → Expr} {context sort : Expr} {x : ℕ}
    (inside : x ∈ clauseUnknowns c) : placedValues c θ context sort x = θ x := by
  have small := lt_apart inside
  simp [placedValues, show x ≠ apart c by omega, show x ≠ apart c + 1 by omega]

theorem inst_placed_input (c : Clause) (θ : ℕ → Expr) (context sort : Expr) :
    inst (placedValues c θ context sort) (placedClause c).input = .app context (.app sort (inst θ c.input)) := by
  simp only [placedClause, inst_placeTerm, inst_unknown]
  rw [inst_agree c.input fun x inside => placedValues_agree (List.mem_append_left _ (List.mem_append_left _ inside))]
  simp [placedValues]

theorem inst_placed_output (c : Clause) (θ : ℕ → Expr) (context sort : Expr) :
    inst (placedValues c θ context sort) (placedClause c).output = .app context (.app sort (inst θ c.output)) := by
  simp only [placedClause, inst_placeTerm, inst_unknown]
  rw [inst_agree c.output fun x inside => placedValues_agree (List.mem_append_left _ (List.mem_append_right _ inside))]
  simp [placedValues]

theorem placed_goals {c : Clause} {θ : ℕ → Expr} {context sort : Expr} {derived : ℕ → Expr → Expr → Prop}
    {g : Goal} (inside : g ∈ c.body) :
    goalHolds R derived (placedValues c θ context sort) g ↔ goalHolds R derived θ g := by
  have agree : ∀ x ∈ goalUnknowns g, placedValues c θ context sort x = θ x := fun x inX =>
    placedValues_agree (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, inside, inX⟩))
  exact ⟨goalHolds_congr g agree, goalHolds_congr g fun x inX => (agree x inX).symm⟩

/-- The values of the unknowns of the move by a step: the context, the sort, and the two ends of a step. -/
def moveValues (context sort x y : Expr) : ℕ → Expr
  | 0 => context
  | 1 => sort
  | 2 => x
  | _ => y

/-- **An unfolded clause is derivable** in a program that holds the clause and the move by a step. -/
theorem placed_derivable {program : List Clause} {c : Clause} (member : c ∈ program)
    (isStep : c.relation = DemandRules.stepRelation) (moveIn : stepMoveClause ∈ program) :
    Derivable R program (placedClause c) := by
  intro θ goals
  have stepped : Derives R program DemandRules.stepRelation (inst θ c.input) (inst θ c.output) :=
    isStep ▸ derives_of_clause member θ goals
  have moved := derives_of_clause moveIn
    (moveValues (θ (apart c)) (θ (apart c + 1)) (inst θ c.input) (inst θ c.output))
    (by simpa [stepMoveClause, goalHolds, moveValues] using stepped)
  simpa [placedClause, stepMoveClause, moveValues] using moved

theorem boundAt_placed (c : Clause) (passed : ℕ) :
    boundAt (placedClause c) passed = apart c :: (apart c + 1) :: boundAt c passed := by
  simp [boundAt, placedClause, unknowns]

/-- **An unfolded clause of a moded clause is moded**: the context and sort are bound by its input. -/
theorem placed_moded {c : Clause} (moded : Moded c) : Moded (placedClause c) := by
  refine ⟨fun passed g found x inInputs => ?_, fun x inOutput => ?_⟩
  · rw [boundAt_placed]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (moded.1 passed g found x inInputs))
  · rw [boundAt_placed]
    have inOutput' : x = apart c ∨ x = apart c + 1 ∨ x ∈ unknowns c.output := by
      simpa [placedClause, unknowns] using inOutput
    rcases inOutput' with rfl | rfl | inside
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (moded.2 x inside))

/-! ## The run rule by rule -/

/-- **The clauses hosted rule by rule**: each clause of the step relation unfolded into the move, and the move by an
equation step unless the language is equation-free. -/
def hostedClauses (language : LanguageDef.Source) (program : List Clause) : List Clause :=
  (program.filter fun c => c.relation == DemandRules.stepRelation).map placedClause ++
    if language.isEquationFree then [] else [equationMoveClause]

/-- The program of the run rule by rule: the compiled clauses, then the hosted ones. -/
def perRuleProgram (language : LanguageDef.Source) (program : List Clause) : List Clause :=
  program ++ hostedClauses language program

/-- The indices of the hosted clauses in the program of the run rule by rule. -/
def hostedIndices (language : LanguageDef.Source) (program : List Clause) : List ℕ :=
  List.range' program.length (hostedClauses language program).length

/-- **The run rule by rule**: the hosted clauses at the current row, nothing seeded. -/
def perRuleRules (language : LanguageDef.Source) (program : List Clause) : List (RuleWithCondition ℕ Tm) :=
  composedRules (perRuleProgram language program) [] (hostedIndices language program)

section Hosted

variable {language : LanguageDef.Source} {program : List Clause}

theorem mem_hostedClauses {d : Clause} :
    d ∈ hostedClauses language program ↔
      (∃ c ∈ program, c.relation = DemandRules.stepRelation ∧ placedClause c = d) ∨
        (language.isEquationFree = false ∧ d = equationMoveClause) := by
  unfold hostedClauses
  cases language.isEquationFree <;> simp [and_assoc]

theorem placed_mem {c : Clause} (member : c ∈ program) (isStep : c.relation = DemandRules.stepRelation) :
    placedClause c ∈ hostedClauses language program :=
  mem_hostedClauses.mpr (.inl ⟨c, member, isStep, rfl⟩)

theorem equation_mem (free : language.isEquationFree = false) :
    equationMoveClause ∈ hostedClauses language program :=
  mem_hostedClauses.mpr (.inr ⟨free, rfl⟩)

/-- A hosted clause is at one of the hosted indices. -/
theorem hosted_found {d : Clause} (inside : d ∈ hostedClauses language program) :
    ∃ index ∈ hostedIndices language program, (perRuleProgram language program)[index]? = some d := by
  obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp inside
  have small : j < (hostedClauses language program).length := (List.getElem?_eq_some_iff.mp found).1
  refine ⟨program.length + j, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [perRuleProgram, List.getElem?_append_right (by omega)]
  simpa using found

/-- The clause at a hosted index is a hosted clause. -/
theorem found_hosted {index : ℕ} (inTop : index ∈ hostedIndices language program) {c : Clause}
    (found : (perRuleProgram language program)[index]? = some c) : c ∈ hostedClauses language program := by
  rw [perRuleProgram, List.getElem?_append_right (List.mem_range'_1.mp inTop).1] at found
  exact List.mem_of_getElem? found

end Hosted

section Compiled

variable {language : LanguageDef.Source} {supply : List String} {program : List Clause}

/-- **An equation-free language has no equation step.** -/
theorem no_equation_step (computed : EquationRules.clausesOf language supply = .ok program)
    (free : language.isEquationFree = true) {x y : Expr} :
    ¬ Derives R program EquationRules.equationRelation x y := by
  intro derived
  obtain ⟨c, member, isEquation, -⟩ := derives_cases derived
  have equationsEmpty : language.equations = [] := by
    unfold LanguageDef.Source.isEquationFree at free
    cases hEmpty : language.equations with
    | nil => rfl
    | cons e es => simp [hEmpty] at free
  rcases (EquationRules.clausesOf_spec computed).2.1.onlyThese c member (.inl isEquation) with
    (⟨e, eIn, -⟩ | ⟨-, notFree⟩) | ⟨-, notFree⟩
  · rw [equationsEmpty] at eIn
    exact absurd eIn List.not_mem_nil
  · simp [free] at notFree
  · simp [free] at notFree

/-- Every hosted clause is derivable in the compiled program. -/
theorem hosted_derivable (computed : EquationRules.clausesOf language supply = .ok program) :
    ∀ d ∈ hostedClauses language program, Derivable R program d := by
  have spec := (EquationRules.clausesOf_spec computed).2.1
  intro d inside
  rcases mem_hostedClauses.mp inside with ⟨c, member, isStep, rfl⟩ | ⟨-, rfl⟩
  · exact placed_derivable member isStep (spec.moves _ (by simp [moveClauses]))
  · exact fun θ goals => derives_of_clause (spec.moves _ (by simp [moveClauses])) θ goals

/-- **The run rule by rule derives what the compiled program derives.** -/
theorem perRule_derives (computed : EquationRules.clausesOf language supply = .ok program) {relation : ℕ}
    {x y : Expr} : Derives R (perRuleProgram language program) relation x y ↔ Derives R program relation x y :=
  derives_append (hosted_derivable computed)

theorem perRule_moves (computed : EquationRules.clausesOf language supply = .ok program) {moves : List ℕ}
    {x y : Expr} : Moves R (perRuleProgram language program) moves x y ↔ Moves R program moves x y :=
  ⟨fun ⟨relation, inMoves, derived⟩ => ⟨relation, inMoves, (perRule_derives computed).mp derived⟩,
    fun ⟨relation, inMoves, derived⟩ => ⟨relation, inMoves, (perRule_derives computed).mpr derived⟩⟩

theorem perRule_moded (computed : EquationRules.clausesOf language supply = .ok program) :
    ∀ c ∈ perRuleProgram language program, Moded c := by
  have moded := (EquationRules.clausesOf_spec computed).2.2.2
  have spec := (EquationRules.clausesOf_spec computed).2.1
  intro c inside
  rcases List.mem_append.mp inside with inProgram | hosted
  · exact moded c inProgram
  · rcases mem_hostedClauses.mp hosted with ⟨c', member, -, rfl⟩ | ⟨-, rfl⟩
    · exact placed_moded (moded c' member)
    · exact moded _ (spec.moves _ (by simp [moveClauses]))

/-- **The hosted clauses cover the moves**: every move of the compiled program is an instance of an unfolded clause or
of the hosted move by an equation step, whose goals hold. -/
theorem perRule_covers (computed : EquationRules.clausesOf language supply = .ok program) :
    Covers R (perRuleProgram language program) EquationRules.moves [] (hostedIndices language program) := by
  have spec := (EquationRules.clausesOf_spec computed).2.1
  have back : ∀ {relation : ℕ} {x y : Expr}, Derives R program relation x y →
      Derives R (perRuleProgram language program) relation x y := fun held => (perRule_derives computed).mpr held
  refine ⟨fun _ inside => absurd inside List.not_mem_nil, fun index inTop c found => ?_,
    fun relation inMoves => .inr fun x y derived => ?_⟩
  · have isMove : c.relation = moveRelation := by
      rcases mem_hostedClauses.mp (found_hosted inTop found) with ⟨c', -, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    rw [isMove]
    exact List.mem_singleton_self _
  · obtain rfl : relation = moveRelation := List.mem_singleton.mp inMoves
    obtain ⟨c, member, relationIs, θ, rfl, rfl, goals⟩ := derives_cases ((perRule_derives computed).mp derived)
    have isMoveClause : c = stepMoveClause ∨ c = equationMoveClause := by
      simpa [moveClauses] using spec.onlyMoves c member relationIs
    rcases isMoveClause with rfl | rfl
    · have stepped : Derives R program DemandRules.stepRelation (θ 2) (θ 3) := goals _ List.mem_cons_self
      obtain ⟨c', member', isStep, θ', inputIs, outputIs, goals'⟩ := derives_cases stepped
      obtain ⟨index, inTop, found⟩ := hosted_found (language := language) (placed_mem member' isStep)
      refine ⟨index, inTop, _, found, placedValues c' θ' (θ 0) (θ 1), ?_, ?_, fun g inside => ?_⟩
      · rw [inst_placed_input, inputIs]
        simp [stepMoveClause]
      · rw [inst_placed_output, outputIs]
        simp [stepMoveClause]
      · exact goalHolds_mono (fun _ _ _ held => back held) ((placed_goals (c := c') inside).mpr (goals' g inside))
    · cases free : language.isEquationFree
      · obtain ⟨index, inTop, found⟩ := hosted_found (program := program) (equation_mem free)
        exact ⟨index, inTop, _, found, θ, rfl, rfl,
          fun g inside => goalHolds_mono (fun _ _ _ held => back held) (goals g inside)⟩
      · exact absurd (goals _ List.mem_cons_self) (no_equation_step computed free)

end Compiled

/-! ## Every presentation the compiler accepts -/

section Compiler

variable {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
  {policy : ApplicationPolicy} {out : ModuleProgram.Output type} {O : Type} [DecidableEq O] [Infinite O]

/-- **Every presentation the compiler accepts is hosted in the may sense by its run rule by rule**, at its sort and in
every context with no variable of a collection type: the object terms of the sort with the moves of the sorted GSLT, a
state representing the term at whose row it is. -/
def compileAt_perRule_may (emitted : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language)
    {bound : List TypeExpr} (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty) :
    MayHosting
      (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
        (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
      (programSystem O (specialized rows (relationGraph (premiseRelations env out.entry.language.eraseBinderMetadata))
        {ρ | ρ ∈ perRuleRules out.entry.language.eraseBinderMetadata out.clauses})) :=
  have computed := ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2
  composedMay (place := fun s => EquationRules.placeRow bound type s.1) (perRule_moded computed)
    (perRule_covers computed) (fun _ _ same => Subtype.ext (EquationRules.placeRow_inj same).2.2)
    (fun a w => (perRule_moves computed).trans (by
      obtain ⟨⟨program, computed', -, runs⟩, -⟩ := ModuleProgram.correct emitted env envRows data
      obtain rfl := Except.ok.inj (computed'.symm.trans computed)
      exact (runs legal).1 a w))

end Compiler

/-! ## Measures -/

/-- **One firing per rule that asks nothing**: a clause of the step relation that asks no question moves the image of a
term at a place to the image of its successor in one firing. -/
theorem perRule_direct {language : LanguageDef.Source} {program : List Clause} {c : Clause} (member : c ∈ program)
    (isStep : c.relation = DemandRules.stepRelation) {conditions : List (Condition ℕ Tm)}
    (asks : conditionsOf c.body = some conditions) {θ : ℕ → Expr}
    (holds : ∀ k ∈ conditions, R k.name (k.arguments.map (inst θ)) (inst θ k.value)) (context sort : Expr) :
    (bagSystem R (perRuleRules language program)).Step
      ({current (.app context (.app sort (inst θ c.input)))} : Multiset Expr)
      ({current (.app context (.app sort (inst θ c.output)))} : Multiset Expr) := by
  obtain ⟨index, inTop, found⟩ := hosted_found (language := language) (placed_mem member isStep)
  have holds' := conditions_hold (R := R) (c := placedClause c) (θ := placedValues c θ context sort)
    (derived := fun _ _ _ => True) asks
    (fun g inside => (placed_goals (c := c) inside).mpr
      (goals_hold (c := c) (derived := fun _ _ _ => True) asks holds g inside))
  have fired := direct_moves (R := R) (seeded := []) inTop found (c := placedClause c) asks holds'
  rwa [inst_placed_input, inst_placed_output] at fired

/-- **Quiet where no rule applies**: in an equation-free language, the image of a term at a place that no clause of the
step relation matches has no firing. -/
theorem perRule_quiet {language : LanguageDef.Source} {program : List Clause} (free : language.isEquationFree = true)
    {context sort x : Expr}
    (unmatched : ∀ c ∈ program, c.relation = DemandRules.stepRelation → ∀ θ : ℕ → Expr, inst θ c.input ≠ x)
    (next : Multiset Expr) :
    ¬ (bagSystem R (perRuleRules language program)).Step ({current (.app context (.app sort x))} : Multiset Expr)
      next :=
  image_quiet (fun index inTop c found θ inputIs => by
    rcases mem_hostedClauses.mp (found_hosted inTop found) with ⟨c', member, isStep, rfl⟩ | ⟨notFree, -⟩
    · simp only [placedClause, inst_placeTerm, inst_unknown, Expr.app.injEq] at inputIs
      exact unmatched c' member isStep θ inputIs.2.2
    · simp [free] at notFree) next

/-- **Negative control: the move by a step, hosted as it is, starts everywhere.** Hosted at the current row without
unfolding, the move by a step asks the step relation, so it starts an instance at the image of every place, whether or
not a rule applies there. -/
theorem stepMove_starts {program : List Clause} {seeded top : List ℕ} {index : ℕ} (inTop : index ∈ top)
    (found : program[index]? = some stepMoveClause) (context sort x : Expr) :
    ∃ next, (bagSystem R (composedRules program seeded top)).Step
      ({current (.app context (.app sort x))} : Multiset Expr) next :=
  ⟨_, startRule index stepMoveClause, start_mem inTop found rfl,
    readRule_fires (R := R) (θ := moveValues context sort x x) (read := [currentRow stepMoveClause.input])
      (produce := [supplementaryRow index 0 (valuesTerm (boundAt stepMoveClause 0))]) (conditions := [])
      (fun q inside => by
        rw [List.mem_singleton.mp inside]
        simp [stepMoveClause, moveValues])
      (fun _ inside => absurd inside List.not_mem_nil)⟩

end Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler

#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler.perRule_covers
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler.compileAt_perRule_may
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler.perRule_direct
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler.perRule_quiet
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler.stepMove_starts
