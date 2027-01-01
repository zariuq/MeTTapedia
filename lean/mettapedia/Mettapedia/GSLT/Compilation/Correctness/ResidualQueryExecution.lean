module

public import Mettapedia.OSLF.MeTTaIL.OrderedQueries
public import Mettapedia.OSLF.MeTTaIL.ContextualStep
public import Mettapedia.GSLT.Compilation.Correctness.NameApartness

/-!
# Executing the lowered tests through the generic relation interface

A generated query is an input. Instantiate its subject first and use
one already-bound slot in a private query frame. The successful tuple
then has exactly one match, without exposing message contents to the
pattern matcher or introducing any output binding. The outer environment
is returned unchanged. Ordinary relations still use their original
provider, bindings, and full ordered list of alternatives.

The executable comparison concerns ContextualStep at every fuel.
The binder-sensitive presentation uses its own compiled reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction

open Match ContextualStep OrderedQueries

/-- The guarded operand has already been resolved at this invocation.
The provider may return the input once, and can never add a field. -/
def table (operand : Pattern) : Engine.RelationEnv where
  tuples _ request := match request with
    | [t] => if NameApartness.permits t operand then [request] else []
    | _ => []

/-- A private slot binding protects the whole supplied value, including
an open variable or a bag with several indistinguishable matches. -/
def query (l : LanguageDef.Source) (bs : Bindings) (label : String) (v operand : Pattern) : List Bindings :=
  (Engine.relationQueryStep (table operand) l [("input",v)] label [.fvar "input"]).map (fun _ => bs)

theorem query_exact (l : LanguageDef.Source) (bs : Bindings) (label : String) (v operand : Pattern) :
    query l bs label v operand = if NameApartness.permits v operand then [bs] else [] := by
  have builtin : Engine.builtinRelationTuples l label [v] = [] := by
    simp [Engine.builtinRelationTuples]
  have supplied : applyBindings [("input",v)] (.fvar "input") = v := by
    simp [applyBindings]
  simp only [query, Engine.relationQueryStep, List.map_cons, List.map_nil, supplied,
    builtin, List.nil_append, table]
  split
  · simp [Engine.matchRelationArgs, Engine.matchRelationArgument, Bindings.lookup, mergeBindings]
  · rfl

/-- A generated address is interpreted at the caller's current frame.
An unsuccessful subject or operand read is a failed guard. -/
def check (scope : Option ReferenceStep.Frame) (l : LanguageDef.Source) (bs : Bindings)
    (label name : String) (subject : Pattern) : List Bindings :=
  match ReferenceStep.Guard.subject scope bs subject, ReferenceStep.Guard.nameAt scope bs name with
  | some t, some x => query l bs label t x
  | _, _ => []

theorem check_exact (scope : Option ReferenceStep.Frame) (env : Engine.RelationEnv)
    (l source : LanguageDef.Source) (bs : Bindings) (label : String) (c : FreshnessCondition) :
    check scope l bs label c.varName c.term =
      ReferenceStep.Guard.observe scope env source bs (.freshness c) := by
  rw [NameApartness.observe]
  unfold check
  cases ReferenceStep.Guard.subject scope bs c.term <;>
    cases ReferenceStep.Guard.nameAt scope bs c.varName <;> simp [query_exact]

/-- Relation dispatcher on the ordinary five-field language. The
generated namespace is private to this language instance. -/
def base (k : Nat) (env : Engine.RelationEnv) : BasePremiseEvaluator :=
  fun l bs p => match p with
    | .relationQuery label args =>
      match Call.decode k label args with
      | some (.table name fields) => Engine.relationQueryStep env l bs name fields
      | some (.input x subject) => check none l bs label x subject
      | none => []
    | _ => []

variable {l : LanguageDef.Source} {k : Nat} {p : Premise} {ps : List Premise}
  {env : Engine.RelationEnv}

theorem premise (recursive : Pattern → List Pattern) (bs : Bindings) (safe : avoids k p) :
    premiseStepUsing (base k env) (language k l) recursive bs (lower k p) =
      premiseStepUsing (engineBasePremises env) l recursive bs p := by
  induction p generalizing bs with
  | congruence | scopedStep => rfl
  | relationQuery label args =>
    have short := safe (label,args.length) List.mem_cons_self
    change read? k label = none at short
    simp only [lower, premiseStepUsing, base, Call.decode_table short, engineBasePremises,
      Engine.premiseStepWithEnv]
    rfl
  | freshness c =>
    simp only [lower, premiseStepUsing, base, Call.decode_input]
    exact check_exact none env _ l bs _ c
  | forAll xs x body ih =>
    simp only [lower, premiseStepUsing]
    exact congrArg (fun calls => Engine.forAllStep calls bs xs x)
      (funext fun inner => ih inner safe)

theorem premises (recursive : Pattern → List Pattern) (bs : Bindings)
    (safe : ∀ p ∈ ps, avoids k p) :
    premisesUsing (base k env) (language k l) recursive (ps.map (lower k)) bs =
      premisesUsing (engineBasePremises env) l recursive ps bs := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, premisesUsing, premisesUsing, premise recursive bs (safe p List.mem_cons_self)]
    exact List.flatMap_congr fun next _ => ih next (fun q h => safe q (List.mem_cons_of_mem _ h))

theorem apply_rule (recursive : Pattern → List Pattern) (t : Pattern)
    {r : RewriteRule} (safe : ∀ p ∈ r.premises, avoids k p) :
    applyRuleUsing (base k env) (language k l) recursive (rule k r) t =
      applyRuleUsing (engineBasePremises env) l recursive r t := by
  simp only [applyRuleUsing, ReflectiveCanonical.matchPatternForRule_eq_syntactic, rule,
    ReflectiveSubstitution.applyBindingsForRule_eq_syntactic, applyRuleBindings]
  exact List.flatMap_congr fun bs _ =>
    congrArg (List.map (fun v => applyRuleBindings r v)) (premises recursive bs safe)

/-- This is an equality of lists, including repeated answers and their
positions. It also covers recursive step premises and quantifier bodies. -/
theorem rewrite_exact (env : Engine.RelationEnv) (l : LanguageDef.Source) (fuel : Nat) :
    rewriteAt (base (width l) env) (language (width l) l) fuel =
      rewriteAt (engineBasePremises env) l fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    funext t
    rw [rewriteAt, rewriteAt, ih]
    change (l.rewrites.map (rule (width l))).flatMap _ = _
    rw [List.flatMap_map]
    exact List.flatMap_congr fun r hr => apply_rule _ _ (fun p hp =>
      separated (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hp⟩)))

theorem stepAt_iff (env : Engine.RelationEnv) (l : LanguageDef.Source) (fuel : Nat) (s t : Pattern) :
    StepAt (base (width l) env) (language (width l) l) fuel s t ↔
      StepAt (engineBasePremises env) l fuel s t := by
  rw [← mem_rewriteAt_iff_stepAt, ← mem_rewriteAt_iff_stepAt, rewrite_exact]

theorem step_iff (env : Engine.RelationEnv) (l : LanguageDef.Source) (s t : Pattern) :
    ContextualStep.Step (base (width l) env) (language (width l) l) s t ↔
      ContextualStep.Step (engineBasePremises env) l s t :=
  exists_congr fun fuel => stepAt_iff env l fuel s t

#print axioms query_exact
#print axioms check_exact
#print axioms rewrite_exact
#print axioms step_iff

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
