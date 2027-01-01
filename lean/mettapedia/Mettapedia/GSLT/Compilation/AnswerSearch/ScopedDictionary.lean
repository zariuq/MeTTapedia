module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedCode
public import Mettapedia.GSLT.Compilation.AnswerSearch.DictionaryProgram

/-!
# A fixed program with variable-size lexical inputs

Expanding the local context once per invocation gives a convenient
reference semantics. It cannot be the equation layout of a finite
program. The local hypotheses and supplied facts are instead passed
as rows of data. The recursion serving them is proved once for every
length. Only the finite list of authored rules needs a local shape
proof. A recursive call must still construct the right new context,
including every shift and local restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Page

open Hosting.Premises
open ModedInferences
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open CompletedEquations PeTTaExecution

private theorem indices {X Y : Type} (xs : List X) (f : X → Option Y) :
    (List.range xs.length).filterMap (fun i => xs[i]?.bind f) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map,
      Function.comp_def,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.bind_some,ih]

variable {K : Type} [DecidableEq K] {F : Inferences K} [∀ s, DecidableEq (F.Names s)]
variable (p : Page F) (g : Tests F)

def inputs (q : Question K) : Dictionary.Request (Term K) :=
  ⟨q.input, q.hypotheses.map (fun h => (h.input,h.output)) ++
    (p.facts q).map (fun a => (q.input,a))⟩

def authored (q : Question K) :=
  ((p.sites.map (Citation.inference (F := F))).filterMap (pick g q)).foldr Clause.alt .fail

def ruleCode : Equations (Question K) (Term K) := compile (p.authored g)

def executable := Dictionary.program p.inputs (p.ruleCode g)

private theorem hypothesis_rows (q : Question K) :
    ((List.range q.hypotheses.length).map (Citation.hypothesis (F := F))).filterMap (pick g q) =
      (q.hypotheses.filterMap (fun h => if h.input = q.input then some h.output else none)).map
        Clause.give := by
  rw [List.filterMap_map]
  let make := fun h : Hypothesis (Term K) =>
    if h.input = q.input then some (Clause.give h.output : Clause (Question K) (Term K)) else none
  change (List.range q.hypotheses.length).filterMap (fun i => q.hypotheses[i]?.bind make) = _
  rw [indices,List.map_filterMap]
  congr 1
  funext h
  by_cases same : h.input = q.input <;> simp [same,make]

theorem split_definition (q : Question K) :
    p.equations g q =
      Dictionary.expanded (Dictionary.values (p.inputs q)) (p.ruleCode g q) := by
  have added : ((p.facts q).map (Citation.fact (F := F))).filterMap (pick g q) =
      (p.facts q).map Clause.give := by
    rw [List.filterMap_map,← List.filterMap_eq_map]
    rfl
  have entry : Dictionary.values (p.inputs q) =
      (q.hypotheses.filterMap (fun h => if h.input = q.input then some h.output else none)) ++
        p.facts q := by
    simp [Dictionary.values,inputs,List.filterMap_map]
    rfl
  rw [entry,equations,ruleCode]
  unfold compile definition addresses
  simp only [List.filterMap_append,hypothesis_rows g q,added,List.foldr_append]
  let xs := (q.hypotheses.filterMap
    (fun h => if h.input = q.input then some h.output else none)) ++ p.facts q
  have peel (vs : List (Term K)) (c : Clause (Question K) (Term K)) :
      translate ((vs.map Clause.give).foldr Clause.alt c) =
        Dictionary.expanded vs (translate c) := by
    induction vs with
    | nil => rfl
    | cons a vs ih =>
      rw [List.map_cons,List.foldr_cons,translate,translate,ih]
      rfl
  simpa only [authored,xs,List.map_append,List.foldr_append] using peel xs (p.authored g q)

theorem reports (q : Question K) :
    (p.executable g).runs .written (.inr q) = (p.equations g).runs .written q := by
  rw [executable,Dictionary.lookup_preserves]
  have e := funext (p.split_definition g)
  exact congrArg (fun code => Equations.runs code .written q) e.symm

variable {L : Layout (Dictionary.Request (Term K) ⊕ Question K) (Term K)}
  {machine : SpaceSemantics.Program}

/-- Applies to arbitrary operand layouts, including those that carry
the telescope and family information needed by a recursive call. -/
theorem counts (moded : ∀ s, (F.inference s).WellModed)
    (imp : Implements L machine (p.executable g)) (inj : Function.Injective L.encode)
    {q : Question K} {before after : World} {b : Multiset (Term K)}
    (exec : ReturnsBag L machine (.inr q) before b after) (a : Term K) :
    before = after ∧ (a ∈ b ↔ ModedInferences.Derives F p.supplies q a) ∧
      Finite {t // CallReturn.Evaluation (ModedInferences.program F p.supplies) (.call q) a t} ∧
      b.count a = Nat.card {t // CallReturn.Evaluation
        (ModedInferences.program F p.supplies) (.call q) a t} := by
  obtain ⟨run,rfl⟩ := (imp.bag_iff inj b).mp exec
  change (p.executable g).Returns .written (.inr q) b at run
  rw [Equations.Returns,reports] at run
  refine ⟨rfl,p.completed g moded (o := .written) (q := q) run a,?_⟩
  rw [equations, definition_eq] at run
  exact p.count_named (o := .written) (q := q) run a

theorem executed_iff (imp : Implements L machine (p.executable g))
    (inj : Function.Injective L.encode)
    (q : Question K) (w z : World) (b : Multiset (Term K)) :
    ReturnsBag L machine (.inr q) w b z ↔ p.clauses.Ends .written q b ∧ w = z := by
  rw [imp.bag_iff inj,Equations.Returns]
  rw [reports,equations,definition_eq,compile_reports]
  rfl

/- The compact two-operand layout requires every rule to factor through
the key and the bank of rows. `ScopeCollision` exhibits its boundary. -/
/-- Only the per-site bodies must be realized. Both the context lookup
and the incoming table argument are checked by the library theorem. -/
theorem operational (moded : ∀ s, (F.inference s).WellModed)
    {encode : Term K → Atom} {rules : List (Atom × Atom)}
    (localShape : Dictionary.ImplementsRules encode p.inputs rules (p.ruleCode g))
    (inj : Function.Injective encode)
    {q : Question K} {before after : World} {b : Multiset (Term K)}
    (exec : ReturnsBag (Dictionary.layout encode p.inputs) (Dictionary.host rules)
      (.inr q) before b after) (a : Term K) :
    before = after ∧ (a ∈ b ↔ ModedInferences.Derives F p.supplies q a) ∧
      Finite {t // CallReturn.Evaluation (ModedInferences.program F p.supplies) (.call q) a t} ∧
      b.count a = Nat.card {t // CallReturn.Evaluation
        (ModedInferences.program F p.supplies) (.call q) a t} := by
  exact p.counts g moded (Dictionary.implements encode p.inputs rules inj
    (p.ruleCode g) localShape) inj exec a

/-- Conversely each completed execution of the reference clauses
can be run in the finite program without losing any occurrences. -/
theorem realized_iff {encode : Term K → Atom} {rules : List (Atom × Atom)}
    (localShape : Dictionary.ImplementsRules encode p.inputs rules (p.ruleCode g))
    (inj : Function.Injective encode)
    (q : Question K) (w z : World) (b : Multiset (Term K)) :
    ReturnsBag (Dictionary.layout encode p.inputs) (Dictionary.host rules) (.inr q) w b z ↔
      p.clauses.Ends .written q b ∧ w = z := by
  exact p.executed_iff g (Dictionary.implements encode p.inputs rules inj
    (p.ruleCode g) localShape) inj q w z b

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Page
