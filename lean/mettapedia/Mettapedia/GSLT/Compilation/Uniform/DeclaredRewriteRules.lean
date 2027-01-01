module

public import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public import Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances

/-! # Forward declared rewrite clauses

A root rule may read its left-hand side by ordinary matching while its right
side permutes the binders supplied to a metavariable. The declared triple
emits that forward renaming at the step relation. Capturing rules in the
same table use their ordinary clauses. This entry handles premise-free,
equation-free presentations and requires each ordinary output to have no
collection splices.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteRules
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel matchPattern_iff_matchRel matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (inst)
open RootRewritesOnTheStep (encode encode_injective)
open DemandTransformation (Clause DerivesAt Derives Moded goalHolds)
open DemandRules (stepRelation tripleClause premiseRelations)
open StepPremises (TripleShape kindedRests)
open OrderedMatching (isData names)
open QueryPremises (DataRows)
open DeclaredTriples (declaredReads declaredTriple)

inductive Reading (rule : RewriteRule) (c : Clause) : Prop where
  | capture (checked : DemandRules.ruleClause rule = .ok c) (empty : rule.premises = [])
      (rests : kindedRests rule.right = []) : Reading rule c
  | declared (spec : RuleBindingSpec) (decl : rule.bindings = some spec)
      (direct : DirectLeftMatching.admits rule = true) (different : readsByCapture rule = false)
      (reads : declaredReads rule spec = true) (lowered : declaredTriple stepRelation rule spec = some c) :
      Reading rule c

def lower? (rule : RewriteRule) : Option Clause :=
  if StepPremises.captureReadable rule then
    if rule.premises.isEmpty && (kindedRests rule.right).isEmpty then
      (DemandRules.ruleClause rule).toOption else none
  else match rule.bindings with
    | none => none
    | some spec =>
      if DirectLeftMatching.admits rule && !readsByCapture rule && declaredReads rule spec then
        declaredTriple stepRelation rule spec else none

theorem lower_spec {r : RewriteRule} {c : Clause} (ok : lower? r = some c) : Reading r c := by
  unfold lower? at ok
  split at ok
  · split at ok
    · obtain ⟨ps,rests⟩ := Bool.and_eq_true_iff.mp ‹_ && _ = true›
      cases h : DemandRules.ruleClause r with
      | error e => simp [h,Except.toOption] at ok
      | ok x => simp [h,Except.toOption] at ok; subst c; exact .capture h (List.isEmpty_iff.mp ps) (List.isEmpty_iff.mp rests)
    · contradiction
  · cases h : r.bindings with
    | none => simp [h] at ok
    | some spec =>
      by_cases good : (DirectLeftMatching.admits r && !readsByCapture r && declaredReads r spec) = true
      · obtain ⟨⟨direct,different⟩,reads⟩ := (by simpa only [Bool.and_eq_true] using good :
          (DirectLeftMatching.admits r = true ∧ (!readsByCapture r) = true) ∧ declaredReads r spec = true)
        exact .declared spec h direct (by simpa using different) reads (by simpa only [h,
          good, ↓reduceIte] using ok)
      · simp only [h, good, ↓reduceIte, reduceCtorEq] at ok

theorem Reading.relation {r c} (h : Reading r c) : c.relation = stepRelation := by
  cases h with
  | capture checked _ _ => exact DemandRules.readTriple_relation (DemandRules.ruleClause_spec checked).2.2
  | declared _ _ _ _ _ lowered => exact DeclaredTriples.declaredTriple_relation lowered

def helpers : List Clause :=
  EquationRules.collectionClauses ++ ScopeClauses.scopeClauses ++ ScopeClauses.lowerClauses ++
    RenamingClauses.renamingClauses ++ [EquationRules.stepMoveClause]

private def ExactRows (table : List Clause) (select : Nat → Bool) (rows : List Clause) :=
  (∀ c ∈ rows, c ∈ table) ∧ (∀ c ∈ table, select c.relation = true → c ∈ rows)

private theorem selected {roots : List Clause} (rootHeads : ∀ c ∈ roots, c.relation = stepRelation)
    (select : Nat → Bool) (separate : select stepRelation = false) {rows : List Clause}
    (inventory : helpers.filter (fun c => select c.relation) = rows) :
    ExactRows (roots ++ helpers) select rows := by
  rw [←inventory]
  exact ⟨fun c inside => List.mem_append_right _ (List.mem_filter.mp inside).1,fun c inside kept => by
    rcases List.mem_append.mp inside with root | helper
    · simp [rootHeads _ root, separate] at kept
    · exact List.mem_filter.mpr ⟨helper, kept⟩⟩

open CollectionMatching (CollectionProgram pickRelation wrapRelation insertRelation unwrapRelation
  pickClauses wrapClauses insertClauses unwrapClauses)

private theorem collections {roots : List Clause} (hs : ∀ c ∈ roots, c.relation = stepRelation) :
    CollectionProgram (roots ++ helpers) := by
  have p := selected hs (· == pickRelation) rfl (rows := pickClauses) rfl
  have w := selected hs (· == wrapRelation) rfl (rows := wrapClauses) rfl
  have i := selected hs (· == insertRelation) rfl (rows := insertClauses) rfl
  have u := selected hs (· == unwrapRelation) rfl (rows := unwrapClauses) rfl
  exact ⟨p.1,w.1,i.1,u.1,fun c mem eq => p.2 c mem (by simp [eq]),fun c mem eq => w.2 c mem (by simp [eq]),
    fun c mem eq => i.2 c mem (by simp [eq]),fun c mem eq => u.2 c mem (by simp [eq])⟩

private theorem scope {roots : List Clause} (hs : ∀ c ∈ roots, c.relation = stepRelation) :
    ScopeClauses.ScopeProgram (roots ++ helpers) := by
  let sel := fun r => decide (ScopeClauses.atMostRelation ≤ r ∧ r ≤ ScopeClauses.instantiateListRelation)
  have keep := selected hs sel rfl (rows := ScopeClauses.scopeClauses) rfl
  exact ⟨keep.1,fun c inside lo hi => keep.2 c inside (decide_eq_true ⟨lo,hi⟩)⟩

private theorem lowers {roots : List Clause} (hs : ∀ c ∈ roots, c.relation = stepRelation) :
    ScopeClauses.LowerProgram (roots ++ helpers) := by
  let sel := fun r => decide (ScopeClauses.subtractRelation ≤ r ∧ r ≤ ScopeClauses.lowerListRelation)
  have keep := selected hs sel rfl (rows := ScopeClauses.lowerClauses) rfl
  exact ⟨scope hs, keep.1, fun c inside lo hi => keep.2 c inside (decide_eq_true ⟨lo, hi⟩)⟩

private theorem renames {roots : List Clause} (hs : ∀ c ∈ roots, c.relation = stepRelation) :
    RenamingClauses.RenamingProgram (roots ++ helpers) := by
  let sel := fun r => decide (RenamingClauses.renameRelation ≤ r ∧ r ≤ RenamingClauses.preimageIndexRelation)
  have keep := selected hs sel rfl (rows := RenamingClauses.renamingClauses) rfl
  exact ⟨scope hs,keep.1,fun c inside lo hi => keep.2 c inside (decide_eq_true ⟨lo,hi⟩)⟩

private theorem helper_separate : ∀ c ∈ helpers, c.relation ≠ stepRelation ∧ c.relation ≠ DemandRules.forAllRelation := by
  decide +kernel

private theorem members {rules : List RewriteRule} {roots : List Clause} (mapped : rules.mapM lower? = some roots) :
    (∀ rule ∈ rules, ∃ c ∈ roots, Reading rule c) ∧ (∀ c ∈ roots, ∃ rule ∈ rules, Reading rule c) := by
  induction rules generalizing roots with
  | nil => simp at mapped; subst roots; simp
  | cons r rs ih =>
    cases h : lower? r with
    | none => simp [List.mapM_cons,h] at mapped
    | some c =>
      cases h' : rs.mapM lower? with
      | none => simp [List.mapM_cons,h,h'] at mapped
      | some cs =>
        simp only [List.mapM_cons,h,h'] at mapped
        change some (c :: cs) = some roots at mapped
        cases mapped
        obtain ⟨there, back⟩ := ih h'
        constructor
        · intro rule inside
          rcases List.mem_cons.mp inside with eq | later
          · exact ⟨c,List.mem_cons_self,eq ▸ lower_spec h⟩
          · obtain ⟨v,mv,d⟩ := there _ later
            exact ⟨v,List.mem_cons_of_mem _ mv,d⟩
        · intro clause inside
          rcases List.mem_cons.mp inside with eq | later
          · exact ⟨r,List.mem_cons_self,eq ▸ lower_spec h⟩
          · obtain ⟨v,mv,d⟩ := back _ later
            exact ⟨v,List.mem_cons_of_mem _ mv,d⟩

/-- All roots are directional. The installed renaming helper relations do
not emit an inverse root step. -/
def compile? (language : LanguageDef.Source) : Option (List Clause) :=
  if language.isEquationFree then (language.rewrites.mapM lower?).map (· ++ helpers) else none

structure Installed (language : LanguageDef.Source) (program : List Clause) : Prop where
  collection : CollectionProgram program
  build : Instantiation.BuildClauses program
  renameRows : RenamingClauses.RenamingProgram program
  quantified : DemandRules.ForAllClauses program
  rules : ∀ rule ∈ language.rewrites, ∃ c ∈ program, Reading rule c
  onlyRules : ∀ c ∈ program, c.relation = stepRelation → ∃ rule ∈ language.rewrites, Reading rule c
  moded : ∀ c ∈ program, Moded c

private theorem helper_moded : ∀ c ∈ helpers, Moded c := by
  intro c h
  simp only [helpers, List.mem_append, List.mem_singleton] at h
  rcases h with (((inside | inside) | inside) | inside) | rfl
  · exact EquationRules.collectionClauses_moded c inside
  · exact ScopeClauses.scopeClauses_moded c inside
  · exact ScopeClauses.lowerClauses_moded c inside
  · exact RenamingClauses.renamingClauses_moded c inside
  · exact EquationRules.moveClauses_moded _ List.mem_cons_self

theorem installed {language : LanguageDef.Source} {program} (accepted : compile? language = some program) :
    Installed language program := by
  unfold compile? at accepted
  split at accepted
  · obtain ⟨roots,mapped,rfl⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨inRoots,fromRoots⟩ := members mapped
    have heads : ∀ c ∈ roots, c.relation = stepRelation := by
      intro c inside
      obtain ⟨_,_,read⟩ := fromRoots c inside
      exact read.relation
    let col := collections heads
    refine ⟨col, ⟨lowers heads,col.unwraps,col.onlyUnwraps⟩,renames heads,⟨?_⟩,?_,?_,?_⟩
    · intro c member h
      rcases List.mem_append.mp member with top | aux
      · have := heads c top
        simp_all [stepRelation, DemandRules.forAllRelation]
      · exact absurd h (helper_separate _ aux).2
    · intro r hr
      obtain ⟨c,member,read⟩ := inRoots r hr
      exact ⟨c,List.mem_append_left _ member,read⟩
    · intro c member isStep
      rcases List.mem_append.mp member with top | aux
      · exact fromRoots c top
      · exact absurd isStep (helper_separate _ aux).1
    · intro c member
      rcases List.mem_append.mp member with top | aux
      · obtain ⟨_,_,read⟩ := fromRoots c top
        cases read with
        | capture checked _ _ =>
          obtain ⟨_,shape,lowered⟩ := DemandRules.ruleClause_spec checked
          exact DemandRules.readTriple_moded shape lowered
        | declared _ _ _ _ reads lowered => exact DeclaredTriples.declaredTriple_moded reads lowered
      · exact helper_moded _ aux
  · contradiction

private theorem declared_reduct {rule : RewriteRule} {spec : RuleBindingSpec}
    (decl : rule.bindings = some spec) (different : readsByCapture rule = false)
    (reads : declaredReads rule spec = true) (b : Bindings) :
    ruleReduct? rule b = Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.declaredReduct? rule spec
      (captureSitesOf rule.left []) (Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.support
        (captureSitesOf rule.left []) b) b := by
  rw [ruleReduct?_of_declared decl different]
  simp only [captureSites, (DeclaredTriples.declaredReads_parts reads).1]

private theorem soundAt {language : LanguageDef.Source} {env : RelationEnv} {program : List Clause}
    (rows : Installed language program) :
    ∀ (n : Nat) {s : Pattern} {w : Expr}, DerivesAt (premiseRelations env language) program n
      stepRelation (encode s) w → ∃ t, w = encode t ∧ Fixed.Step env language s t
  | 0, _, _, h => h.elim
  | n+1, s, w, h => by
    obtain ⟨c,member,rel,θ,input,output,goals⟩ := h
    obtain ⟨rule,ruleIn,read⟩ := rows.onlyRules c member rel
    obtain ⟨index,found⟩ := List.mem_iff_getElem?.mp ruleIn
    cases read with
    | capture checked _ _ =>
      obtain ⟨capture,shape,lowered⟩ := DemandRules.ruleClause_spec checked
      obtain ⟨t,code,b,final,ws,matched,passed,reduct,_⟩ :=
        DemandRules.readTriple_sound rows.collection rows.build rows.quantified shape
          (StepPremises.restsAtCapture_of_captureReadable capture) lowered
          (fun _ _ _ asked => ⟨n,asked⟩) (DemandRules.derivesAt_unfolds n)
          (fun _ _ asked => soundAt rows n asked) input goals
      exact ⟨t,output.symm.trans code,_,.rule found
        (by rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, StepPremises.matchRule_of_captureReadable capture]; exact matched)
        passed ((StepPremises.ruleReduct?_of_captureReadable capture final).trans reduct)⟩
    | declared spec decl direct different reads lowered =>
      obtain ⟨t,code,b,matched,built⟩ := DeclaredTripleInstances.declaredTriple_sound
        rows.collection rows.build rows.renameRows reads lowered input
        fun g inside => DemandTransformation.goalHolds_mono (fun _ _ _ h => ⟨n,h⟩) (goals g inside)
      have passed : Fixed.PremisesValid env language (captureSites rule) b rule.premises [] b := by
        rw [(DeclaredTriples.declaredReads_parts reads).1]; exact .nil _
      exact ⟨t,output.symm.trans code,_,.rule found
        (by rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, DirectLeftMatching.matchRule_eq_matchPattern direct]; exact matchPattern_iff_matchRel.mpr matched)
        passed ((declared_reduct decl different reads b).trans built)⟩

private theorem complete {language : LanguageDef.Source} {env : RelationEnv} {program s t}
    (rows : Installed language program) (dataRows : DataRows env language) (data : isData s = true)
    (step : Fixed.Step env language s t) :
    Derives (premiseRelations env language) program stepRelation (encode s) (encode t) := by
  obtain ⟨_,valid⟩ := step
  cases valid with
  | rule found matched passed reduced =>
    rename_i index rule initial final ws
    have member := List.mem_iff_getElem?.mpr ⟨index,found⟩
    obtain ⟨c,cMember,read⟩ := rows.rules rule member
    have cHead := read.relation
    suffices ∃ θ, inst θ c.input = encode s ∧ inst θ c.output = encode t ∧
        ∀ g ∈ c.body, goalHolds (premiseRelations env language)
          (Derives (premiseRelations env language) program) θ g by
      obtain ⟨θ,input,output,goals⟩ := this
      simpa only [cHead,input,output] using DemandTransformation.derives_of_clause cMember θ goals
    cases read with
    | capture checked empty rests =>
      obtain ⟨capture,shape,lowered⟩ := DemandRules.ruleClause_spec checked
      rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, StepPremises.matchRule_of_captureReadable capture] at matched
      rw [StepPremises.ruleReduct?_of_captureReadable capture] at reduced
      have openRows : StepPremises.OpenRows env language (names rule.left) rule.premises := by
        apply StepPremises.openRows_of_closed; simp [empty, StepPremises.openQueries]
      have present : DemandRules.QuantifiedPresent program (DemandRules.premisesQuantified
          (MatchesAndInstances.vectorRests rule.left) (captureSites rule) (names rule.left) rule.premises) := by
        simp [empty,DemandRules.premisesQuantified,DemandRules.QuantifiedPresent]
      have noWitness : ws = [] := by
        rw [empty] at passed
        cases passed; rfl
      subst ws
      exact DemandRules.readTriple_complete rows.collection rows.build rows.quantified dataRows shape
        (StepPremises.restsAtCapture_of_captureReadable capture) openRows
        present lowered (S := fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) data
        (fun _ h => by simp at h) matched passed (by simp [rests, MatchesAndInstances.BagSettled])
        reduced
    | declared spec decl direct different reads lowered =>
      rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, DirectLeftMatching.matchRule_eq_matchPattern direct] at matched
      rw [(DeclaredTriples.declaredReads_parts reads).1] at passed
      cases passed
      exact DeclaredTripleInstances.declaredTriple_complete rows.collection rows.build rows.renameRows reads lowered
        data (matchPattern_sound matched) ((declared_reduct decl different reads initial).symm.trans reduced)

private theorem empty_premise_inclusion (env : RelationEnv) (language : LanguageDef.Source) {f xs y}
    (answered : premiseRelations RelationEnv.empty language f xs y) : premiseRelations env language f xs y := by
  rcases answered with ⟨rel,request,row,funEq,argsEq,outEq,inRows⟩ | fresh
  · exact Or.inl ⟨rel,request,row,funEq,argsEq,outEq,List.mem_append_left _ (by
      simpa only [QueryPremises.queryRows, RelationEnv.empty, List.append_nil] using inRows)⟩
  · exact Or.inr fresh

private theorem from_empty_table (env : RelationEnv) (language : LanguageDef.Source) (program : List Clause) :
    ∀ n r x y, DerivesAt (premiseRelations RelationEnv.empty language) program n r x y →
      DerivesAt (premiseRelations env language) program n r x y
  | 0, _, _, _, h => h.elim
  | n+1, _, _, _, h => by
    obtain ⟨c,member,which,θ,input,output,goals⟩ := h
    refine ⟨c,member,which,θ,input,output,fun g inside => ?_⟩
    cases g with
    | query condition => exact empty_premise_inclusion env language (goals _ inside)
    | ask rel a b => exact from_empty_table env language program n _ _ _ (goals _ inside)

private theorem empty_reference {language : LanguageDef.Source} {env : RelationEnv} {program s t}
    (rows : Installed language program) (step : Fixed.Step env language s t) : Fixed.Step RelationEnv.empty language s t := by
  obtain ⟨_,valid⟩ := step
  cases valid with
  | rule found matched passed reduced =>
    rename_i index rule initial final ws
    obtain ⟨_,_,read⟩ := rows.rules rule (List.mem_iff_getElem?.mpr ⟨index,found⟩)
    have empty : rule.premises = [] := by
      cases read with
      | capture _ empty _ => exact empty
      | declared _ _ _ _ rd _ => exact (DeclaredTriples.declaredReads_parts rd).1
    rw [empty] at passed; cases passed
    exact ⟨_,.rule found matched (by rw [empty]; exact .nil _) reduced⟩

/-- Exactly one directional source step on data, for any external relation
environment. No admitted rule consults the environment. -/
theorem derives_step_iff {language : LanguageDef.Source} {env : RelationEnv} {program s t}
    (accepted : compile? language = some program) (data : isData s = true) :
    Derives (premiseRelations env language) program stepRelation (encode s) (encode t) ↔ Fixed.Step env language s t := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨u,wire,step⟩ := soundAt (installed accepted) n h
    exact encode_injective wire ▸ step
  · intro step
    obtain ⟨n,h⟩ := complete (installed accepted) (EquationRules.Controls.empty_dataRows language) data
      (empty_reference (installed accepted) step)
    exact ⟨n,from_empty_table env language program n _ _ _ h⟩

theorem typed_step_iff {language : LanguageDef.Source} {env : RelationEnv} {program s t}
    {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr}
    (accepted : compile? language = some program)
    (typed : OpenPatternWellSorted language free bound type s) :
    Derives (premiseRelations env language) program stepRelation (encode s) (encode t) ↔ Fixed.Step env language s t :=
  derives_step_iff accepted (TypedCorrespondence.isData_of_wellSorted typed)

open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt)
open OrderedMatching (isDataList DataOn)

mutual
  private theorem rename_data (f : Nat → Nat) (k : Nat) :
      ∀ p : Pattern, isData (renameAmbientBVarsAt f k p) = isData p
    | .bvar i => by simp only [renameAmbientBVarsAt]; split <;> rfl
    | .fvar _ => by simp only [renameAmbientBVarsAt]
    | .apply _ xs => by simpa only [renameAmbientBVarsAt,isData] using rename_list_data f k xs
    | .lambda _ body => by simp only [renameAmbientBVarsAt,isData,rename_data f (k+1) body]
    | .multiLambda n _ body => by simp only [renameAmbientBVarsAt,isData,rename_data f (k+n) body]
    | .subst body v => by simp only [renameAmbientBVarsAt,isData,rename_data f (k+1) body,rename_data f k v]
    | .collection _ xs _ => by simp only [renameAmbientBVarsAt,isData,rename_list_data f k xs]
  private theorem rename_list_data (f : Nat → Nat) (k : Nat) :
      ∀ xs : List Pattern, isDataList (xs.map (renameAmbientBVarsAt f k)) = isDataList xs
    | [] => rfl
    | x :: xs => by simp only [List.map_cons,isDataList,rename_data f k x,rename_list_data f k xs]
end

private theorem extended_data {initial : Bindings} (data : DataOn initial) (renamed) :
    DataOn (DeclaredTripleInstances.occurrenceInstances initial renamed ++ initial) := by
  intro name value found
  rw [List.find?_append] at found
  cases h : (DeclaredTripleInstances.occurrenceInstances initial renamed).find? (·.1 == name) with
  | none => exact data name value (by simpa only [h,Option.none_or] using found)
  | some entry =>
    have eq : entry = (name,value) := by simpa only [h,Option.some_or,Option.some.injEq] using found
    subst entry
    obtain ⟨occ,_,pair⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have result := congrArg Prod.snd pair
    change renameAmbientBVarsAt occ.2.apply 0
      (Mettapedia.OSLF.Framework.PredFiniteSufficient.lookupOrFvar initial occ.1.name) = value at result
    rw [←result,rename_data]
    exact Instantiation.lookupOrFvar_data data _

/-- Each reference successor of data is data. The declared case reconstructs
the occurrence-specific copies of matched terms and checks the scope-correct
instantiation of the renamed result. -/
theorem step_preserves_data {language : LanguageDef.Source} {env : RelationEnv} {program s t}
    (accepted : compile? language = some program) (data : isData s = true) (step : Fixed.Step env language s t) :
    isData t = true := by
  obtain ⟨_,valid⟩ := step
  cases valid with
  | rule found matched passed reduced =>
    rename_i index rule initial final ws
    obtain ⟨_,_,read⟩ := (installed accepted).rules rule (List.mem_iff_getElem?.mpr ⟨index,found⟩)
    cases read with
    | capture checked empty rests =>
      obtain ⟨capture,shape,_⟩ := DemandRules.ruleClause_spec checked
      rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, StepPremises.matchRule_of_captureReadable capture] at matched
      rw [empty] at passed; cases passed
      rw [StepPremises.ruleReduct?_of_captureReadable capture] at reduced
      have values : OrderedMatching.DataOn initial := fun name value found =>
        ((StepPremises.reading_facts (StepPremises.captureReading_keeps rule.left) rule.left s [] 0 initial
          matched).2 name value (List.mem_of_find?_eq_some found)).2 data
      have covered : MatchesAndInstances.BagSettled initial (kindedRests rule.right) := by simp [rests,MatchesAndInstances.BagSettled]
      obtain ⟨vs,bs⟩ := StepPremises.bagSettled_kindedRests.mp covered
      exact Instantiation.moved_instance_data values _ _ _ shape.rightCanonical vs bs reduced
    | declared spec decl direct different reads lowered =>
      obtain ⟨empty,_,_,_,_,canonical,_,_,renamed,hm⟩ := DeclaredTriples.declaredReads_parts reads
      rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, DirectLeftMatching.matchRule_eq_matchPattern direct] at matched
      rw [empty] at passed; cases passed
      have matchRel := matchPattern_sound matched
      rw [declared_reduct decl different reads,
          DeclaredTripleInstances.declaredReduct?_occurrenceInstances reads hm matchRel,Option.some.injEq] at reduced
      subst t
      have values := extended_data (MatchesAndInstances.match_data rule.left data matchRel) renamed
      obtain ⟨vs,bs⟩ := DeclaredTripleInstances.produced_settled reads
        (DeclaredTripleInstances.occurrenceInstances initial renamed ++ initial)
      exact Instantiation.scoped_data values _ _ _
        ((DeclaredTriples.rewriteOccurrences_canonical ..).trans canonical) vs bs

open EquationRules (moveRelation stepMoveClause placeRow inst_placeTerm)
open TypingClauses (contextRow typeRow)

private theorem onlyMove {language : LanguageDef.Source} {program} (accepted : compile? language = some program) :
    stepMoveClause ∈ program ∧ ∀ c ∈ program, c.relation = moveRelation → c = stepMoveClause := by
  unfold compile? at accepted
  split at accepted
  · obtain ⟨roots,mapped,rfl⟩ := Option.map_eq_some_iff.mp accepted
    have heads : ∀ c ∈ roots, c.relation = stepRelation := by
      intro c inside
      obtain ⟨_,_,read⟩ := (members mapped).2 c inside
      exact read.relation
    have keep := selected heads (· == moveRelation) rfl (rows := [stepMoveClause]) rfl
    exact ⟨keep.1 _ List.mem_cons_self, fun c inside eq => List.mem_singleton.mp (keep.2 c inside (by simp [eq]))⟩
  · contradiction

/-- All moves between place rows preserve the binder context and sort of
the input row. Their term components make one forward reference step. -/
theorem move_iff {language : LanguageDef.Source} {env : RelationEnv} {program : List Clause}
    (accepted : compile? language = some program) (bound : List TypeExpr)
    (type : TypeExpr) {s t : Pattern} (data : isData s = true) :
    Derives (premiseRelations env language) program moveRelation (placeRow bound type s) (placeRow bound type t) ↔
      Fixed.Step env language s t := by
  rw [← derives_step_iff accepted data]
  obtain ⟨hasMove,unique⟩ := onlyMove accepted
  constructor
  · intro derived
    obtain ⟨c,member,isMove,θ,input,output,goals⟩ := DemandTransformation.derives_cases derived
    obtain rfl := unique c member isMove
    have hit := goals _ List.mem_cons_self
    simp only [stepMoveClause,placeRow,inst_placeTerm,DemandTransformation.inst_unknown,Expr.app.injEq,
      goalHolds] at input output hit
    rwa [input.2.2,output.2.2] at hit
  · intro stepped
    have clause := DemandTransformation.derives_of_clause hasMove
      (DemandTransformation.pick [contextRow bound,typeRow type,encode s,encode t]) (fun g inside => by
        simp only [stepMoveClause,List.mem_singleton] at inside
        subst g
        simpa [goalHolds,DemandTransformation.pick] using stepped)
    simpa [stepMoveClause,DemandTransformation.pick,placeRow] using clause

/-- Even an arbitrary target row of an actual move is a term at the input
place. This stronger soundness statement also covers intermediate rows. -/
theorem move_decodes {language : LanguageDef.Source} {env : RelationEnv} {program : List Clause}
    (accepted : compile? language = some program) (bound : List TypeExpr) (type : TypeExpr)
    {s : Pattern} {wire : Expr} (move : DemandTransformation.Moves (premiseRelations env language)
      program EquationRules.moves (placeRow bound type s) wire) :
    ∃ t, wire = placeRow bound type t ∧ Fixed.Step env language s t := by
  obtain ⟨r,selected,⟨n,derived⟩⟩ := move
  obtain rfl : r = moveRelation := List.mem_singleton.mp selected
  cases n with
  | zero => exact derived.elim
  | succ n =>
    obtain ⟨c,member,isMove,θ,input,output,goals⟩ := derived
    obtain rfl := (onlyMove accepted).2 c member isMove
    have asked := goals _ List.mem_cons_self
    simp only [stepMoveClause,placeRow,inst_placeTerm,DemandTransformation.inst_unknown,Expr.app.injEq,
      goalHolds] at input output asked
    rw [input.2.2] at asked
    obtain ⟨t,reduced,step⟩ := soundAt (installed accepted) n asked
    exact ⟨t,by rw [←output,input.1,input.2.1,reduced]; rfl,step⟩

theorem moded {language : LanguageDef.Source} {program} (accepted : compile? language = some program) :
    ∀ c ∈ program, Moded c := (installed accepted).moded

/-- A public ordinary-module output for a declared base sort. This adapter
is selected when the canonical source contains a genuine declared output
and passes the forward compiler's own fragment checks. -/
def compileAt? (entry : ModuleProgram.Entry) (type : TypeExpr) : Option (ModuleProgram.Output type) :=
  let lang := entry.language.eraseBinderMetadata
  match type with
  | .base name =>
    if lang.validate.isEmpty && lang.typeNames.contains name &&
        lang.rewrites.any (fun r => r.bindings.isSome && !readsByCapture r) then
      (compile? lang).map fun clauses => ⟨entry,clauses⟩
    else none
  | _ => none

theorem compileAt_spec {entry : ModuleProgram.Entry} {type : TypeExpr} {out : ModuleProgram.Output type}
    (emitted : compileAt? entry type = some out) :
    out.entry = entry ∧ compile? entry.language.eraseBinderMetadata = some out.clauses := by
  unfold compileAt? at emitted
  split at emitted <;> try contradiction
  dsimp only at emitted
  split at emitted
  · obtain ⟨clauses,compiled,rfl⟩ := Option.map_eq_some_iff.mp emitted
    exact ⟨rfl,compiled⟩
  · contradiction

/-- At every budget the standard demand runner is sound. Every reference
successor of the typed input appears in the runner at some finite budget. -/
theorem eventual_move_iff {entry : ModuleProgram.Entry} {type : TypeExpr} {out : ModuleProgram.Output type}
    (emitted : compileAt? entry type = some out) (env : RelationEnv)
    (bound : List TypeExpr)
    {free : FreeTypeContext} {s t : Pattern}
    (typed : OpenPatternWellSorted entry.language.eraseBinderMetadata free bound type s) :
    (∃ budget, out.askMove env bound s t budget = .yes) ↔ Fixed.Step env entry.language.eraseBinderMetadata s t := by
  obtain ⟨he,accepted⟩ := compileAt_spec emitted
  have observed (budget : Nat) :
      out.askMove env bound s t budget = .yes ↔ placeRow bound type t ∈ DemandRunner.successors
        (DemandPremises.source env entry.language.eraseBinderMetadata) out.clauses EquationRules.moves
        (placeRow bound type s) budget := by
    rw [ModuleProgram.Output.askMove,DemandMembershipVerdict.yes_iff,DemandRunner.successors,DemandRunner.mem_outputs_iff,he]
    simp [EquationRules.moves,DemandRunner.runQuery]
  let source := DemandPremises.source env entry.language.eraseBinderMetadata
  have exactMove := move_iff (env := env) (s := s) (t := t) accepted bound type (TypedCorrespondence.isData_of_wellSorted typed)
  constructor
  · rintro ⟨budget,yes⟩
    obtain ⟨rel,mem,h⟩ := DemandRunner.moves_sound source (installed accepted).moded ((observed budget).mp yes)
    obtain rfl := List.mem_singleton.mp mem
    exact exactMove.mp h
  · intro step
    obtain ⟨budget,later⟩ := DemandRunner.moves_eventually_listed source (installed accepted).moded
      (moves := EquationRules.moves) ⟨moveRelation,List.mem_cons_self,exactMove.mpr step⟩
    exact ⟨budget,(observed budget).mpr (later budget le_rfl)⟩

theorem move_no_sound {entry : ModuleProgram.Entry} {type : TypeExpr} {out : ModuleProgram.Output type}
    (emitted : compileAt? entry type = some out) (env : RelationEnv)
    (bound : List TypeExpr)
    {free : FreeTypeContext} {s t : Pattern}
    (typed : OpenPatternWellSorted entry.language.eraseBinderMetadata free bound type s)
    {fuel : Nat} (negative : out.askMove env bound s t fuel = .no) :
    ¬ Fixed.Step env entry.language.eraseBinderMetadata s t := by
  obtain ⟨he,accepted⟩ := compileAt_spec emitted
  intro step
  unfold ModuleProgram.Output.askMove at negative
  rw [he] at negative
  obtain ⟨rows,done,absent⟩ := (DemandMembershipVerdict.no_iff ..).mp negative
  have move := (move_iff accepted bound type (TypedCorrespondence.isData_of_wellSorted typed)).mpr step
  have present := (DemandRunner.completed_moves_iff (DemandPremises.source env entry.language.eraseBinderMetadata)
    (installed accepted).moded (moves := EquationRules.moves) done).mpr ⟨moveRelation,List.mem_cons_self,move⟩
  obtain ⟨r,selected,mem⟩ := DemandRunner.mem_outputs_iff.mp present
  obtain rfl : r = moveRelation := List.mem_singleton.mp selected
  exact absent ⟨_,List.mem_singleton_self _,mem⟩

/-- The actual Transform rules returned by the module output implement the
row transition system, under the same operational correspondence as ordinary
uniform clause programs. -/
noncomputable def transformCorrespondence {O : Type} [DecidableEq O] [Infinite O]
    {entry : ModuleProgram.Entry} {type : TypeExpr} {out : ModuleProgram.Output type}
    (emitted : compileAt? entry type = some out) (env : RelationEnv) :=
  DemandTransformation.stepCorrespondence (O := O) (premiseRelations env entry.language.eraseBinderMetadata)
    out.clauses (installed (compileAt_spec emitted).2).moded EquationRules.moves

end Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteRules
