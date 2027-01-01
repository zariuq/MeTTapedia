module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContextsFlatRoot
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ValuePatterns
public import Mettapedia.GSLT.Compilation.Hosting.Bag
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public import Mettapedia.GSLT.Control.EvaluationMachineQueries
public import Batteries.Tactic.OpenPrivate

/-!
# Controls for evaluation contexts on the addressed step

Two languages. `calls` has the rewrites `K(x, y) ~> x` and `Loop ~> Loop`, a value `A` and a constructor `S`
that is strict in its argument; it is read call by name (`byName`: `K` has no strict position), call by value
(`byValue`: both arguments of `K` are strict) and without any declaration (`plain`). The Boolean language of the
existing controls has `And(True, y) ~> y`, `And(False, y) ~> False` and `Loop ~> Boom`, read with short-circuit and
with eager conjunction.

* `byName_byValue_differ`: on `K(A, Loop)` call by name settles to `A` and call by value to `K(A, Loop)`, and
  neither does the other.
* `short_circuit_eager_differ`: on `And(False, Loop)` short-circuit conjunction settles to `False` and eager
  conjunction to `And(False, Boom)`, and neither does the other.
* `unready_redex`: under call by value `K(A, Loop)` is a redex of `K(x, y) ~> x` that is not ready, and no
  settled step contracts it.
* `plain_unknowns`, `sorted_unknowns`, `policy_does_not_express_readiness`: the clause of `K(x, y) ~> x` has
  unknowns that range over every tree under call by name and over values under call by value; with the former it
  fires at the root of `K(A, Loop)` under every policy, which is not a step of call by value.
* `raw_firing_stops`, `no_raw_hosting`: after one firing from `K(S(Loop), A)` under call by name no clause
  fires, although the source steps on; so no weak correspondence to the firing relation without settling relates
  that term to the state that holds it. `settled_run` is the same run with settling.
* `in_place_without_spare_identity`, `root_commit_moves_the_atom`: a firing at the empty path needs no
  occurrence identity beyond the present ones, a root commit does; where both exist they hold the same atoms at
  different occurrences.
* `top_flatRoot_steps`: without a declaration, a state of the flat-root program and a state of the addressed
  program host `K(A, Loop)` and each steps to a state that hosts `A`.
* `licence_reads_siblings`, `licence_not_replacementMap`: the licence of eager conjunction permits the second
  argument beside `False` and refuses it beside `Loop`, so it is no replacement map.
* `elaboration_contracts`, `elaboration_misses`: with every value constructor declared nullary, the elaboration
  of call by value into value-headed patterns contracts `K(A, A)`, and contracts nothing at `K(A(A), A)`, which
  call by value contracts.
* `premise_excluded`, `binder_excluded`, `collection_excluded`, `equation_excluded`, `variable_left_excluded`,
  `beta_excluded`: what the class leaves out, each by a one-rule language, and the call-by-value λ-calculus.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Controls

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.GSLT.Control.AuthoredEvaluation.Examples (node conjunction)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.GSLT.Compilation.PositionedEvaluation (reaction)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (compile Refusal)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax
open RuleSyntax.Representation.Hosting (WeakCorrespondence)
open RuleSyntax.Presentation.Schematic (Tm SState)
open RuleSyntax.Machines (rootRules stepSystem)
open RuleSyntax.Metagraph (Path Edit)
open RuleSyntax.Metagraph.RulePositions (Policy probe top replacementMap)
open RuleSyntax.Metagraph.RuleDomains
open Mettapedia.GSLT.Control.AuthoredEvaluation (lazyAnd eagerAnd model lambdaLanguage)

set_option maxRecDepth 8192

/-! ## Source steps by the reference listing -/

/-- The source steps of a derived machine's language are the successors its reference listing computes. -/
theorem step_iff_listed (m : Machine) (env : RelationEnv) (t u : Pattern) :
    SourceStep env m.language m.spec t u ↔ u ∈ sourceNext env m.language m.spec t := by
  rw [← machine_source_step m env t u, ← listing_eq m env t]
  rfl

/-- **The settled successors of the state that holds a term are the states that hold its listed successors.** -/
theorem settled_listed (m : Machine) (ok : Admitted m.language) (t : Pattern) (s' : State (@Values Unit) Unit) :
    SettledStep m.spec.declaration m.language (hold {()} fun _ => t) s' ↔
      ∃ b ∈ sourceNext RelationEnv.empty m.language m.spec t, Holds s' {()} (fun _ => b) :=
  (settled_single_iff RelationEnv.empty m.spec ok (holds_hold ({()} : Finset Unit) fun _ => t)).trans
    ⟨fun ⟨b, step, holds⟩ => ⟨b, (step_iff_listed m _ t b).mp step, holds⟩,
      fun ⟨b, listed, holds⟩ => ⟨b, (step_iff_listed m _ t b).mpr listed, holds⟩⟩

theorem holds_hold_iff (x y : Pattern) :
    Holds (hold ({()} : Finset Unit) fun _ => x) {()} (fun _ => y) ↔ x = y :=
  ⟨fun holds => Holds.unique (holds_hold _ _) holds, fun same => same ▸ holds_hold _ _⟩

/-! ## The language of calls -/

def constant (label : String) : GrammarRule := { label, category := "Term", params := [], syntaxPattern := [] }

/-- `K(x, y) ~> x`. -/
def first : RewriteRule where
  name := "first"
  typeContext := [("x", .base "Term"), ("y", .base "Term")]
  premises := []
  left := .apply "K" [.fvar "x", .fvar "y"]
  right := .fvar "x"

/-- `Loop ~> Loop`. -/
def spin : RewriteRule where
  name := "spin"
  typeContext := []
  premises := []
  left := .apply "Loop" []
  right := .apply "Loop" []

/-- The language of the two rewrites, with a constant `A` and a unary constructor `S`. -/
def calls : LanguageDef.Source where
  name := "Calls"
  types := ["Term"]
  terms := [{ label := "K", category := "Term",
              params := [.simple "x" (.base "Term"), .simple "y" (.base "Term")], syntaxPattern := [] },
            { label := "S", category := "Term", params := [.simple "x" (.base "Term")], syntaxPattern := [] },
            constant "Loop", constant "A"]
  equations := []
  rewrites := [first, spin]

/-- Call by name: `K` has no strict position. -/
def byName : Spec := ⟨["A"], [⟨"S", [0]⟩]⟩

/-- Call by value: both arguments of `K` are strict, left to right. -/
def byValue : Spec := ⟨["A"], [⟨"K", [0, 1]⟩, ⟨"S", [0]⟩]⟩

/-- No values and no strict positions. -/
def plain : Spec := ⟨[], []⟩

def valueA : Pattern := .apply "A" []
def spinning : Pattern := .apply "Loop" []
def kOf (x y : Pattern) : Pattern := .apply "K" [x, y]
def sOf (x : Pattern) : Pattern := .apply "S" [x]

def nameMachine : Machine :=
  model calls byName (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def valueMachine : Machine :=
  model calls byValue (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def plainMachine : Machine :=
  model calls plain (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The language of calls is in the class.** -/
theorem calls_admitted : Admitted calls := (admitted_iff calls).mpr (by decide +kernel)

/-- **The Boolean language of the existing controls is in the class.** -/
theorem bool_admitted : Admitted lazyAnd.language := (admitted_iff _).mpr (by decide +kernel)

theorem eager_admitted : Admitted eagerAnd.language := (admitted_iff _).mpr (by decide +kernel)

theorem byName_next : sourceNext RelationEnv.empty calls byName (kOf valueA spinning) = [valueA] := by
  decide +kernel

theorem byValue_next :
    sourceNext RelationEnv.empty calls byValue (kOf valueA spinning) = [kOf valueA spinning] := by
  decide +kernel

theorem plain_next : sourceNext RelationEnv.empty calls plain (kOf valueA spinning) = [valueA] := by
  decide +kernel

theorem byName_wrapped :
    sourceNext RelationEnv.empty calls byName (kOf (sOf spinning) valueA) = [sOf spinning] := by
  decide +kernel

theorem byName_inner : sourceNext RelationEnv.empty calls byName (sOf spinning) = [sOf spinning] := by
  decide +kernel

theorem short_next :
    sourceNext RelationEnv.empty lazyAnd.language lazyAnd.spec conjunction = [node "False"] := by
  decide +kernel

theorem eager_next :
    sourceNext RelationEnv.empty eagerAnd.language eagerAnd.spec conjunction =
      [.apply "And" [node "False", node "Boom"]] := by
  decide +kernel

/-! ## Call by name and call by value -/

theorem byName_settles (s' : State (@Values Unit) Unit) :
    SettledStep byName.declaration calls (hold {()} fun _ => kOf valueA spinning) s' ↔
      Holds s' {()} (fun _ => valueA) := by
  have listed : SettledStep byName.declaration calls (hold {()} fun _ => kOf valueA spinning) s' ↔
      ∃ b ∈ sourceNext RelationEnv.empty calls byName (kOf valueA spinning), Holds s' {()} (fun _ => b) :=
    settled_listed nameMachine calls_admitted _ s'
  rw [byName_next] at listed
  simpa using listed

theorem byValue_settles (s' : State (@Values Unit) Unit) :
    SettledStep byValue.declaration calls (hold {()} fun _ => kOf valueA spinning) s' ↔
      Holds s' {()} (fun _ => kOf valueA spinning) := by
  have listed : SettledStep byValue.declaration calls (hold {()} fun _ => kOf valueA spinning) s' ↔
      ∃ b ∈ sourceNext RelationEnv.empty calls byValue (kOf valueA spinning), Holds s' {()} (fun _ => b) :=
    settled_listed valueMachine calls_admitted _ s'
  rw [byValue_next] at listed
  simpa using listed

/-- **Call by name and call by value differ on `K(A, Loop)`.** Call by name contracts the root and settles to
`A`; call by value evaluates the second argument and settles to `K(A, Loop)`; neither does the other. -/
theorem byName_byValue_differ :
    SettledStep byName.declaration calls (hold ({()} : Finset Unit) fun _ => kOf valueA spinning)
        (hold {()} fun _ => valueA) ∧
      ¬ SettledStep byValue.declaration calls (hold ({()} : Finset Unit) fun _ => kOf valueA spinning)
        (hold {()} fun _ => valueA) ∧
      SettledStep byValue.declaration calls (hold ({()} : Finset Unit) fun _ => kOf valueA spinning)
        (hold {()} fun _ => kOf valueA spinning) ∧
      ¬ SettledStep byName.declaration calls (hold ({()} : Finset Unit) fun _ => kOf valueA spinning)
        (hold {()} fun _ => kOf valueA spinning) := by
  refine ⟨(byName_settles _).mpr (holds_hold _ _), fun stepped => ?_,
    (byValue_settles _).mpr (holds_hold _ _), fun stepped => ?_⟩
  · exact absurd ((holds_hold_iff _ _).mp ((byValue_settles _).mp stepped)) (by decide +kernel)
  · exact absurd ((holds_hold_iff _ _).mp ((byName_settles _).mp stepped)) (by decide +kernel)

/-! ## Short-circuit and eager conjunction -/

theorem short_settles (s' : State (@Values Unit) Unit) :
    SettledStep lazyAnd.spec.declaration lazyAnd.language (hold {()} fun _ => conjunction) s' ↔
      Holds s' {()} (fun _ => node "False") := by
  have listed := settled_listed lazyAnd bool_admitted conjunction s'
  rw [short_next] at listed
  simpa using listed

theorem eager_settles (s' : State (@Values Unit) Unit) :
    SettledStep eagerAnd.spec.declaration eagerAnd.language (hold {()} fun _ => conjunction) s' ↔
      Holds s' {()} (fun _ => Pattern.apply "And" [node "False", node "Boom"]) := by
  have listed := settled_listed eagerAnd eager_admitted conjunction s'
  rw [eager_next] at listed
  simpa using listed

/-- **Short-circuit and eager conjunction differ on `And(False, Loop)`.** Short-circuit conjunction contracts
the root and settles to `False`; eager conjunction evaluates the second argument and settles to
`And(False, Boom)`; neither does the other. -/
theorem short_circuit_eager_differ :
    SettledStep lazyAnd.spec.declaration lazyAnd.language (hold ({()} : Finset Unit) fun _ => conjunction)
        (hold {()} fun _ => node "False") ∧
      ¬ SettledStep eagerAnd.spec.declaration eagerAnd.language (hold ({()} : Finset Unit) fun _ => conjunction)
        (hold {()} fun _ => node "False") ∧
      SettledStep eagerAnd.spec.declaration eagerAnd.language (hold ({()} : Finset Unit) fun _ => conjunction)
        (hold {()} fun _ => Pattern.apply "And" [node "False", node "Boom"]) ∧
      ¬ SettledStep lazyAnd.spec.declaration lazyAnd.language (hold ({()} : Finset Unit) fun _ => conjunction)
        (hold {()} fun _ => Pattern.apply "And" [node "False", node "Boom"]) := by
  refine ⟨(short_settles _).mpr (holds_hold _ _), fun stepped => ?_,
    (eager_settles _).mpr (holds_hold _ _), fun stepped => ?_⟩
  · exact absurd ((holds_hold_iff _ _).mp ((eager_settles _).mp stepped)) (by decide +kernel)
  · exact absurd ((holds_hold_iff _ _).mp ((short_settles _).mp stepped)) (by decide +kernel)

/-! ## A redex that is not ready -/

/-- **Under call by value `K(A, Loop)` is a redex that is not ready.** The rule `K(x, y) ~> x` contracts it to
`A` at the root; its second argument is no value; no settled step yields `A`. -/
theorem unready_redex :
    Root RelationEnv.empty calls byValue (kOf valueA spinning) valueA ∧
      ¬ byValue.declaration.Ready (kOf valueA spinning) ∧
      ∀ s' : State (@Values Unit) Unit,
        SettledStep byValue.declaration calls (hold {()} fun _ => kOf valueA spinning) s' →
          ¬ Holds s' {()} (fun _ => valueA) := by
  refine ⟨(root_iff RelationEnv.empty byValue calls_admitted _ _).mpr
      ⟨by decide +kernel, first, by simp [calls], [("x", valueA), ("y", spinning)], by decide +kernel,
        by decide +kernel⟩,
    fun ready => ?_, fun s' stepped holds => ?_⟩
  · obtain ⟨w, at', value⟩ :=
      (ready_apply byValue.declaration "K" [valueA, spinning]).mp ready 1 (by decide +kernel)
    obtain rfl : spinning = w := by simpa using at'
    exact absurd value (by decide +kernel)
  · exact absurd (Holds.unique ((byValue_settles s').mp stepped) holds) (by decide +kernel)

/-! ## A policy does not express readiness -/

/-- Under call by name the clause of `K(x, y) ~> x` has unknowns that range over every tree. -/
theorem plain_unknowns :
    schema (sortOf byName.declaration first.left) first.left =
        .node (tag "K") [unknown true [.leaf (tag "x")], unknown true [.leaf (tag "y")]] ∧
      schema (sortOf byName.declaration first.left) first.right = unknown true [.leaf (tag "x")] :=
  ⟨rfl, rfl⟩

/-- Under call by value the same clause has unknowns that range over values. -/
theorem sorted_unknowns :
    schema (sortOf byValue.declaration first.left) first.left =
        .node (tag "K") [unknown false [.leaf (tag "x")], unknown false [.leaf (tag "y")]] ∧
      schema (sortOf byValue.declaration first.left) first.right = unknown false [.leaf (tag "x")] :=
  ⟨rfl, rfl⟩

/-- **No policy expresses readiness.** With unknowns that range over every tree, the clause of `K(x, y) ~> x`
fires at the root of `K(A, Loop)` under every policy, since the root is a part under every policy, and the
successor reads as `A`. Call by value has no such step: the second argument is no value. -/
theorem policy_does_not_express_readiness (m : Policy) :
    (∃ t, Fires (E := extensions byName.declaration) (.parts m (clauses byName.declaration calls))
          (frame byName.declaration) (hold ({()} : Finset Unit) fun _ => kOf valueA spinning) t (fun _ => true) ∧
        Reads byName.declaration t {()} (fun _ => valueA)) ∧
      ¬ SourceStep RelationEnv.empty calls byValue (kOf valueA spinning) valueA := by
  constructor
  · have rooted : Root RelationEnv.empty calls byName (kOf valueA spinning) valueA :=
      (root_iff RelationEnv.empty byName calls_admitted _ _).mpr
        ⟨by decide +kernel, first, by simp [calls], [("x", valueA), ("y", spinning)], by decide +kernel,
          by decide +kernel⟩
    have ready : byName.declaration.Ready (kOf valueA spinning) :=
      (ready_apply byName.declaration "K" [valueA, spinning]).mpr fun q inStrict => by
        rw [show byName.declaration.strict "K" = [] from by decide +kernel] at inStrict
        cases inStrict
    obtain ⟨t, fires, reads⟩ := fires_of_context RelationEnv.empty byName calls_admitted m
      (holds_hold ({()} : Finset Unit) fun _ => kOf valueA spinning) (Finset.mem_singleton_self ())
      (p := []) (a' := valueA) (.root ⟨_, _, rfl, rfl, ready, rooted⟩)
    exact ⟨t, fires, reads.congr fun o _ => by cases o; exact Function.update_self ..⟩
  · intro step
    have listed : valueA ∈ sourceNext RelationEnv.empty calls byValue (kOf valueA spinning) :=
      (step_iff_listed valueMachine RelationEnv.empty _ _).mp step
    rw [byValue_next] at listed
    exact absurd listed (by decide +kernel)

/-! ## The firing relation without settling -/

/-- The substitution that sends every unknown ranging over all trees to one leaf. -/
def leafSub (d : Declaration TermView.ofPattern) (w : KolmogorovComplexity.BinString) : Sub d :=
  ⟨fun b n => match b with
    | true => .leaf w
    | false => unknown false n, fun n => sorted_unknown d n⟩

/-- The run `K(S(Loop), A) ⟶ S(Loop) ⟶ S(Loop)` of call by name. -/
theorem source_run :
    SourceStep RelationEnv.empty calls byName (kOf (sOf spinning) valueA) (sOf spinning) ∧
      SourceStep RelationEnv.empty calls byName (sOf spinning) (sOf spinning) := by
  have one : sOf spinning ∈ sourceNext RelationEnv.empty calls byName (kOf (sOf spinning) valueA) := by
    rw [byName_wrapped]
    exact List.mem_singleton_self _
  have two : sOf spinning ∈ sourceNext RelationEnv.empty calls byName (sOf spinning) := by
    rw [byName_inner]
    exact List.mem_singleton_self _
  exact ⟨(step_iff_listed nameMachine RelationEnv.empty _ _).mpr one,
    (step_iff_listed nameMachine RelationEnv.empty _ _).mpr two⟩

/-- **The successor of the one firing from `K(S(Loop), A)`**: the occurrence is labelled by an unknown that ranges
over every tree, and the knowledge equates `K` of that unknown with the term. -/
theorem first_firing {t : State (@Values Unit) Unit}
    (fired : Fired byName.declaration calls (hold {()} fun _ => kOf (sOf spinning) valueA) t) :
    ∃ (n : List Tree) (y : Tree), t.label () = unknown true n ∧
      (t.knowledge : List (Tree × Tree)) =
        [((.node (tag "K") [unknown true n, y] : Tree),
          (.node (tag "K") ([sOf spinning, valueA].map tree) : Tree))] := by
  obtain ⟨L, R, θ, o, p, part, v, member, -, found, generic, solvable, edit, -, rfl⟩ :=
    fires_inPlace (frame byName.declaration) (clause_shape _ _) fired
  obtain ⟨rule, ruleMember, -, same⟩ := member
  obtain ⟨rfl, rfl⟩ := inPlace_injective same
  cases o
  have labelIs : (hold ({()} : Finset Unit) fun _ => kOf (sOf spinning) valueA).label () =
      .node (tag "K") ([sOf spinning, valueA].map tree) := tree_apply "K" [sOf spinning, valueA]
  rw [labelIs] at found
  have whole : p = [] := by
    cases p with
    | nil => rfl
    | cons i rest =>
        have noDescent : licence byName.declaration (tag "K") ([sOf spinning, valueA].map tree) i = false := by
          rw [licence_tree, show byName.declaration.strict "K" = [] from by decide +kernel]
          rfl
        rw [probe_refused noDescent] at found
        cases found
  subst whole
  obtain rfl : (.node (tag "K") ([sOf spinning, valueA].map tree) : Tree) = part := Option.some.inj found
  have ruleIs : rule = first := by
    have inList : rule ∈ [first, spin] := ruleMember
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at inList
    rcases inList with isFirst | isSpin
    · exact isFirst
    · exfalso
      subst isSpin
      obtain ⟨b, σ₀, models⟩ := solvable
      have solved : instantiate σ₀.1 (instantiate θ.1 (.node (tag "Loop") [])) =
          instantiate σ₀.1 (.node (tag "K") ([sOf spinning, valueA].map tree)) :=
        models (_, _) (List.mem_append_right _ (List.mem_singleton_self _))
      rw [instantiate_node, instantiate_node, instantiate_node] at solved
      exact absurd (tag_injective (node_inj solved).1) (by decide)
  subst ruleIs
  have rightShape : schema (sortOf byName.declaration first.left) first.right = unknown true [.leaf (tag "x")] :=
    rfl
  have leftShape : schema (sortOf byName.declaration first.left) first.left =
      .node (tag "K") [unknown true [.leaf (tag "x")], unknown true [.leaf (tag "y")]] := rfl
  obtain ⟨n, opening⟩ : ∃ n, θ.1 true [.leaf (tag "x")] = unknown true n := by
    obtain ⟨u₁, -, -, one⟩ := generic ((frame byName.declaration).id ()) (leafSub byName.declaration [])
    obtain ⟨u₂, -, -, two⟩ := generic ((frame byName.declaration).id ()) (leafSub byName.declaration [true])
    have one' : instantiate u₁.1 (instantiate θ.1 (schema (sortOf byName.declaration first.left) first.right)) =
        instantiate (leafSub byName.declaration []).1 (schema (sortOf byName.declaration first.left) first.right) :=
      one
    have two' : instantiate u₂.1 (instantiate θ.1 (schema (sortOf byName.declaration first.left) first.right)) =
        instantiate (leafSub byName.declaration [true]).1
          (schema (sortOf byName.declaration first.left) first.right) := two
    rw [rightShape, instantiate_unknown, instantiate_unknown] at one' two'
    exact unknown_of_leaves u₁.2 one' two' (by decide)
  have written : v = unknown true n := by
    have vIs := edit_unique edit (.root _ _)
    rw [vIs]
    show instantiate θ.1 (schema (sortOf byName.declaration first.left) first.right) = _
    rw [rightShape, instantiate_unknown, opening]
  refine ⟨n, θ.1 true [.leaf (tag "y")], ?_, ?_⟩
  · rw [← written]
    show Function.update (hold ({()} : Finset Unit) fun _ => kOf (sOf spinning) valueA).label PUnit.unit v
      PUnit.unit = v
    exact Function.update_self ..
  · show ([] ++ [(instantiate θ.1 (schema (sortOf byName.declaration first.left) first.left), _)] :
      List (Tree × Tree)) = _
    rw [leftShape, instantiate_node]
    simp [opening]

/-- **From such a state no clause fires.** The only permitted part of the label is the unknown; read at a
solution of the knowledge it is `S(Loop)`, whose strict argument is no value. -/
theorem no_second_firing {t t' : State (@Values Unit) Unit} {n : List Tree} {y : Tree}
    (labelIs : t.label () = unknown true n)
    (knowledgeIs : (t.knowledge : List (Tree × Tree)) =
      [((.node (tag "K") [unknown true n, y] : Tree),
        (.node (tag "K") ([sOf spinning, valueA].map tree) : Tree))]) :
    ¬ Fired byName.declaration calls t t' := by
  intro fired
  obtain ⟨o, -, p, part, found, σ, models, b, contracts⟩ := fired_part fired
  cases o
  rw [labelIs] at found
  have partIs : part = unknown true n := by
    cases p with
    | nil => exact (Option.some.inj found).symm
    | cons i rest =>
        have refused : probe (licence byName.declaration) (.node [true] n) (i :: rest) = none := by
          simp [probe, licence_bit]
        rw [show unknown true n = .node [true] n from rfl, refused] at found
        cases found
  subst partIs
  have known : ((.node (tag "K") [unknown true n, y] : Tree),
      (.node (tag "K") ([sOf spinning, valueA].map tree) : Tree)) ∈ (t.knowledge : List (Tree × Tree)) := by
    rw [knowledgeIs]
    exact List.mem_singleton_self _
  have solved : instantiate σ.1 (.node (tag "K") [unknown true n, y]) =
      instantiate σ.1 (.node (tag "K") ([sOf spinning, valueA].map tree)) := models _ known
  rw [instantiate_node, instantiate_node] at solved
  have args := (node_inj solved).2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, instantiate_unknown, instantiate_tree] at args
  have redex : instantiate σ.1 (unknown true n) = tree (sOf spinning) := by
    rw [instantiate_unknown]
    exact args.1
  rw [redex] at contracts
  obtain ⟨r, u, same, -, ready, -⟩ :=
    (contracts_iff RelationEnv.empty byName calls_admitted (sOf spinning) b).mp contracts
  obtain rfl := tree_injective same
  obtain ⟨w, at', value⟩ := (ready_apply byName.declaration "S" [spinning]).mp ready 0 (by decide +kernel)
  obtain rfl : spinning = w := by simpa using at'
  exact absurd value (by decide +kernel)

/-- **After one firing from `K(S(Loop), A)` no clause fires**, while the source steps on (`source_run`). -/
theorem raw_firing_stops {t t' : State (@Values Unit) Unit}
    (fired : Fired byName.declaration calls (hold {()} fun _ => kOf (sOf spinning) valueA) t) :
    ¬ Fired byName.declaration calls t t' := by
  obtain ⟨n, y, labelIs, knowledgeIs⟩ := first_firing fired
  exact no_second_firing labelIs knowledgeIs

/-- The first firing exists. -/
theorem raw_fires_once :
    ∃ t, Fired byName.declaration calls (hold ({()} : Finset Unit) fun _ => kOf (sOf spinning) valueA) t := by
  obtain ⟨t, fired, -⟩ := fired_complete RelationEnv.empty byName calls_admitted
    (holds_hold ({()} : Finset Unit) fun _ => kOf (sOf spinning) valueA) (Finset.mem_singleton_self ())
    source_run.1
  exact ⟨t, fired⟩

/-- **No weak correspondence from call by name to the firing relation without settling relates
`K(S(Loop), A)` to the state that holds it.** The source makes two steps; the target makes one firing and
stops. -/
theorem no_raw_hosting :
    ¬ ∃ C : WeakCorrespondence (equalityGSLT Pattern (SourceStep RelationEnv.empty calls byName))
        (equalityGSLT (State (@Values Unit) Unit) (Fired byName.declaration calls)),
      C.related (kOf (sOf spinning) valueA) (hold {()} fun _ => kOf (sOf spinning) valueA) := by
  rintro ⟨C, related⟩
  obtain ⟨t₁, t₂, silent, fired, related₂, -⟩ := C.forward related source_run.1
  have dead : ∀ x, ¬ Fired byName.declaration calls t₂ x := by
    rcases silent.cases_head with same | ⟨mid, firstSilent, rest⟩
    · subst same
      exact fun x => raw_firing_stops fired
    · exfalso
      rcases rest.cases_head with same | ⟨next, nextSilent, -⟩
      · subst same
        exact raw_firing_stops firstSilent.1 fired
      · exact raw_firing_stops firstSilent.1 nextSilent.1
  obtain ⟨t₃, t₄, silent', fired', -, -⟩ := C.forward related₂ source_run.2
  rcases silent'.cases_head with same | ⟨next, nextSilent, -⟩
  · subst same
    exact dead _ fired'
  · exact dead _ nextSilent.1

/-- **With settling the same run is hosted**: two settled steps. -/
theorem settled_run :
    SettledStep byName.declaration calls (hold ({()} : Finset Unit) fun _ => kOf (sOf spinning) valueA)
        (hold {()} fun _ => sOf spinning) ∧
      SettledStep byName.declaration calls (hold ({()} : Finset Unit) fun _ => sOf spinning)
        (hold {()} fun _ => sOf spinning) :=
  ⟨(settled_single_iff RelationEnv.empty byName calls_admitted (holds_hold _ _)).mpr
      ⟨_, source_run.1, holds_hold _ _⟩,
    (settled_single_iff RelationEnv.empty byName calls_admitted (holds_hold _ _)).mpr
      ⟨_, source_run.2, holds_hold _ _⟩⟩

/-! ## A firing at the empty path and a root commit -/

theorem plain_lazy (c : String) : plain.declaration.strict c = [] := rfl

theorem plain_step : SourceStep RelationEnv.empty calls plain (kOf valueA spinning) valueA := by
  have listed : valueA ∈ sourceNext RelationEnv.empty calls plain (kOf valueA spinning) := by
    rw [plain_next]
    exact List.mem_singleton_self _
  exact (step_iff_listed plainMachine RelationEnv.empty _ _).mpr listed

/-- **A firing at the empty path needs no occurrence identity beyond the present ones; a root commit does.** With
one occurrence identity in all, the clause of `K(x, y) ~> x` fires on `K(A, Loop)`, and the root program of the
same rules has no commit. -/
theorem in_place_without_spare_identity :
    (∃ t, Fired plain.declaration calls (hold ({()} : Finset Unit) fun _ => kOf valueA spinning) t) ∧
      ¬ ∃ t', Fires (E := extensions plain.declaration) (.roots (cores (clauses plain.declaration calls)))
        (frame plain.declaration) (hold ({()} : Finset Unit) fun _ => kOf valueA spinning) t'
        (fun _ => true, fun _ _ _ => true) := by
  constructor
  · obtain ⟨t, fired, -⟩ := fired_complete RelationEnv.empty plain calls_admitted
      (holds_hold ({()} : Finset Unit) fun _ => kOf valueA spinning) (Finset.mem_singleton_self ()) plain_step
    exact ⟨t, fired⟩
  · rintro ⟨t', fired⟩
    obtain ⟨o', unused⟩ := roots_need_fresh (frame plain.declaration) (clause_shape _ _) fired
    exact unused (Finset.mem_singleton.mpr (Subsingleton.elim _ _))

/-- **With a spare identity both exist, with the same knowledge and the same atoms at different occurrences.** -/
theorem root_commit_moves_the_atom :
    (∃ t, Fired plain.declaration calls (hold ({0} : Finset ℕ) fun _ => kOf valueA spinning) t) ∧
      ∀ t, Fired plain.declaration calls (hold ({0} : Finset ℕ) fun _ => kOf valueA spinning) t →
        ∃ t', Fires (E := extensions plain.declaration) (.roots (cores (clauses plain.declaration calls)))
            (frame plain.declaration) (hold ({0} : Finset ℕ) fun _ => kOf valueA spinning) t'
            (fun _ => true, fun _ _ _ => true) ∧ SameContent t t' ∧ t.present ≠ t'.present := by
  constructor
  · obtain ⟨t, fired, -⟩ := fired_complete RelationEnv.empty plain calls_admitted
      (holds_hold ({0} : Finset ℕ) fun _ => kOf valueA spinning) (Finset.mem_singleton_self 0) plain_step
    exact ⟨t, fired⟩
  · intro t fired
    obtain ⟨t', rootFired, same, -⟩ :=
      fired_top_roots plain.declaration calls plain_lazy fired (o' := 1) (by simp [hold])
    exact ⟨t', rootFired, same, fired_top_ne_roots plain.declaration calls plain_lazy fired rootFired⟩

/-- **The comparison at the policy `top` is inhabited.** For the language of calls without a declaration, a state
of the flat-root program and a state of the addressed program host `K(A, Loop)`; each steps, to states that host
`A`. -/
theorem top_flatRoot_steps :
    ∃ (schemas : List (Tm × Tm)) (compiled : compile calls = .ok schemas) (s₁ s₁' : SState ℕ)
      (s₂' : State (@Values Unit) Unit),
      (FlatRoot.stepWeak RelationEnv.empty compiled).related (kOf valueA spinning) s₁ ∧
        (stepSystem ℕ (rootRules schemas)).Step s₁ s₁' ∧
        (FlatRoot.stepWeak RelationEnv.empty compiled).related valueA s₁' ∧
        SettledStep plain.declaration calls (hold ({()} : Finset Unit) fun _ => kOf valueA spinning) s₂' ∧
        Holds s₂' {()} (fun _ => valueA) := by
  obtain ⟨schemas, compiled⟩ := calls_admitted.compiled
  have hosted₁ : (FlatRoot.stepWeak RelationEnv.empty compiled).related (kOf valueA spinning)
      (Bag.rowStateAt 0 _) := (FlatRoot.stepWeak_related_iff compiled).mpr (Bag.rowStateAt_reads 0 _)
  have settled : SettledStep plain.declaration calls (hold ({()} : Finset Unit) fun _ => kOf valueA spinning)
      (hold {()} fun _ => valueA) :=
    (settled_single_iff RelationEnv.empty plain calls_admitted (holds_hold _ _)).mpr
      ⟨valueA, plain_step, holds_hold _ _⟩
  obtain ⟨b, s₁', stepped, hosted₁', holds'⟩ :=
    (top_flatRoot RelationEnv.empty compiled plain calls_admitted plain_lazy rfl hosted₁ (holds_hold _ _)).2 _
      settled
  obtain rfl : valueA = b := Holds.unique (holds_hold _ _) holds'
  exact ⟨schemas, compiled, _, s₁', _, hosted₁, stepped, hosted₁', settled, holds_hold _ _⟩

/-! ## The licence is a policy, in general no replacement map -/

/-- **The licence of eager conjunction reads a sibling**: it permits the second argument beside `False` and
refuses it beside `Loop`. -/
theorem licence_reads_siblings :
    licence eagerAnd.spec.declaration (tag "And") ([node "False", node "Loop"].map tree) 1 = true ∧
      licence eagerAnd.spec.declaration (tag "And") ([node "Loop", node "Loop"].map tree) 1 = false := by
  have order : eagerAnd.spec.declaration.strict "And" = [0, 1] := by decide +kernel
  constructor
  · rw [licence_tree, order]
    refine (reaches_iff _ _ _ _).mpr ⟨1, rfl, fun j below q' at' => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain rfl : (0 : Nat) = q' := by simpa using at'
    exact ⟨node "False", rfl, by decide +kernel⟩
  · rw [licence_tree, order]
    cases reached : reaches eagerAnd.spec.declaration ([node "Loop", node "Loop"].map tree) 1 [0, 1] with
    | false => rfl
    | true =>
        obtain ⟨i, at', earlier⟩ := (reaches_iff _ _ _ _).mp reached
        have iIs : i = 1 := by
          rcases i with _ | _ | i
          · simp at at'
          · rfl
          · simp at at'
        subst iIs
        obtain ⟨w, argument, value⟩ := earlier 0 (by omega) 0 rfl
        obtain rfl : node "Loop" = w := by simpa using argument
        exact absurd value (by decide +kernel)

/-- **The licence of eager conjunction is no replacement map**: a replacement map does not read the children. -/
theorem licence_not_replacementMap : ¬ ∃ μ, licence eagerAnd.spec.declaration = replacementMap μ := by
  rintro ⟨μ, same⟩
  have permitted := licence_reads_siblings.1
  have refused := licence_reads_siblings.2
  rw [same] at permitted refused
  exact absurd (permitted.symm.trans refused) (by decide)

/-- Positive: without strict positions the licence is the replacement map that permits nothing. -/
theorem plain_licence_replacementMap : licence plain.declaration = replacementMap (fun _ _ => false) :=
  licence_top plain.declaration plain_lazy

/-! ## The elaboration into value-headed patterns -/

/-- `K(A(A), A)`: a ready redex of call by value whose first argument is a value with one argument. -/
def wide : Pattern := kOf (.apply "A" [valueA]) valueA

/-- Positive: with every value constructor declared nullary, the strict values of `K(A, A)` have the declared
arity, and the elaborated clauses of call by value contract it to `A`. -/
theorem elaboration_contracts :
    sized byValue.declaration (fun _ => 0) (kOf valueA valueA) = true ∧
      ContractsElaborated byValue.declaration (fun _ => 0) calls (tree (kOf valueA valueA)) (tree valueA) := by
  have fits : sized byValue.declaration (fun _ => 0) (kOf valueA valueA) = true := by decide +kernel
  refine ⟨fits, (elaborated_iff (fun _ => 0) RelationEnv.empty byValue calls_admitted _ _ fits).mpr
    ⟨_, _, rfl, rfl, ?_, ?_⟩⟩
  · exact (ready_apply byValue.declaration "K" [valueA, valueA]).mpr fun q inStrict => by
      rw [show byValue.declaration.strict "K" = [0, 1] from by decide +kernel] at inStrict
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at inStrict
      rcases inStrict with rfl | rfl
      · exact ⟨valueA, rfl, by decide +kernel⟩
      · exact ⟨valueA, rfl, by decide +kernel⟩
  · exact (root_iff RelationEnv.empty byValue calls_admitted _ _).mpr
      ⟨by decide +kernel, first, by simp [calls], [("x", valueA), ("y", valueA)], by decide +kernel,
        by decide +kernel⟩

/-- Negative: the same elaboration contracts no redex whose strict value has another arity. Call by value
contracts `K(A(A), A)` to `A(A)`; no elaborated clause has it as an instance. -/
theorem elaboration_misses :
    sized byValue.declaration (fun _ => 0) wide = false ∧
      reaction byValue.declaration (Root RelationEnv.empty calls byValue) (tree wide)
        (tree (.apply "A" [valueA])) ∧
      ¬ ∃ b, ContractsElaborated byValue.declaration (fun _ => 0) calls (tree wide) b := by
  refine ⟨by decide +kernel, ⟨_, _, rfl, rfl, ?_, ?_⟩, ?_⟩
  · exact (ready_apply byValue.declaration "K" [.apply "A" [valueA], valueA]).mpr fun q inStrict => by
      rw [show byValue.declaration.strict "K" = [0, 1] from by decide +kernel] at inStrict
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at inStrict
      rcases inStrict with rfl | rfl
      · exact ⟨_, rfl, by decide +kernel⟩
      · exact ⟨_, rfl, by decide +kernel⟩
  · exact (root_iff RelationEnv.empty byValue calls_admitted _ _).mpr
      ⟨by decide +kernel, first, by simp [calls], [("x", .apply "A" [valueA]), ("y", valueA)],
        by decide +kernel, by decide +kernel⟩
  · rintro ⟨b, rule, member, -, sides, inSides, τ, met, -⟩
    obtain ⟨κ, -, rfl⟩ := List.mem_map.mp inSides
    have wideIs : tree wide = .node (tag "K") [.node (tag "A") [.node (tag "A") []], .node (tag "A") []] := by
      simp [wide, kOf, valueA, tree_apply]
    have inList : rule ∈ [first, spin] := member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at inList
    rcases inList with rfl | rfl
    · have strictIs : strictVariables byValue.declaration first.left = ["x", "y"] := by decide +kernel
      have met' : instantiate τ
          (instantiate (expand (fun _ => 0) (strictVariables byValue.declaration first.left) κ)
            (schema (sortOf byValue.declaration first.left) first.left)) = tree wide := met
      rw [sorted_unknowns.1, strictIs, instantiate_node, instantiate_node, wideIs] at met'
      have children := (node_inj met').2
      simp only [List.map_cons, List.map_nil, instantiate_unknown, List.cons.injEq, and_true] at children
      have firstChild := children.1
      rw [expand_strict (fun _ => 0) (strict := ["x", "y"]) κ (x := "x") (by simp),
        instantiate_valuePattern] at firstChild
      exact absurd (congrArg List.length (node_inj firstChild).2) (by simp)
    · have met' : instantiate τ
          (instantiate (expand (fun _ => 0) (strictVariables byValue.declaration spin.left) κ)
            (schema (sortOf byValue.declaration spin.left) spin.left)) = tree wide := met
      rw [show schema (sortOf byValue.declaration spin.left) spin.left = .node (tag "Loop") [] from rfl,
        instantiate_node, instantiate_node, wideIs] at met'
      exact absurd (tag_injective (node_inj met').1) (by decide)

/-! ## What the class leaves out -/

/-- Why the flat translation refuses a language, if it does. -/
def refusal (lang : LanguageDef.Source) : Option Refusal :=
  match compile lang with
  | .ok _ => none
  | .error reason => some reason

/-- One rule with a premise. -/
def withPremise : LanguageDef.Source := { LanguageDef.Source.empty "Premise" with
  rewrites := [{ name := "p", typeContext := [], premises := [.relationQuery "r" []],
                 left := .apply "A" [], right := .apply "B" [] }] }

/-- One rule with a binder in its left side. -/
def withBinder : LanguageDef.Source := { LanguageDef.Source.empty "Binder" with
  rewrites := [{ name := "b", typeContext := [], premises := [],
                 left := .apply "L" [.lambda none (.bvar 0)], right := .apply "B" [] }] }

/-- One rule with a collection in its left side. -/
def withCollection : LanguageDef.Source := { LanguageDef.Source.empty "Collection" with
  rewrites := [{ name := "c", typeContext := [], premises := [],
                 left := .apply "L" [.collection .hashBag [] none], right := .apply "B" [] }] }

/-- One equation and no rewrite. -/
def withEquation : LanguageDef.Source := { LanguageDef.Source.empty "Equation" with
  equations := [{ name := "e", typeContext := [], premises := [], left := .apply "A" [], right := .apply "B" [] }] }

/-- One rule whose left side is a variable. -/
def withVariableLeft : LanguageDef.Source := { LanguageDef.Source.empty "VariableLeft" with
  rewrites := [{ name := "v", typeContext := [], premises := [], left := .fvar "x", right := .apply "B" [] }] }

theorem premise_excluded : refusal withPremise = some (.premises "p") ∧ ¬ Admitted withPremise :=
  ⟨by decide +kernel, fun ok => absurd ((admitted_iff _).mp ok) (by decide +kernel)⟩

theorem binder_excluded : refusal withBinder = some (.notFirstOrder "b") ∧ ¬ Admitted withBinder :=
  ⟨by decide +kernel, fun ok => absurd ((admitted_iff _).mp ok) (by decide +kernel)⟩

theorem collection_excluded : refusal withCollection = some (.notFirstOrder "c") ∧ ¬ Admitted withCollection :=
  ⟨by decide +kernel, fun ok => absurd ((admitted_iff _).mp ok) (by decide +kernel)⟩

theorem equation_excluded : refusal withEquation = some .staticEquations ∧ ¬ Admitted withEquation :=
  ⟨by decide +kernel, fun ok => absurd ((admitted_iff _).mp ok) (by decide +kernel)⟩

/-- The flat translation accepts a rule whose left side is a variable; the class does not, since every part
would be a redex and a value test on the redex would have no constructor to read. -/
theorem variable_left_excluded : refusal withVariableLeft = none ∧ ¬ Admitted withVariableLeft :=
  ⟨by decide +kernel, fun ok => absurd ((admitted_iff _).mp ok) (by decide +kernel)⟩

/-- **The call-by-value λ-calculus of the existing controls is outside the class**: its β rule binds. -/
theorem beta_excluded : refusal lambdaLanguage = some (.notFirstOrder "Beta") ∧ ¬ Admitted lambdaLanguage :=
  ⟨by decide +kernel, fun ok => absurd ((admitted_iff _).mp ok) (by decide +kernel)⟩

#print axioms byName_byValue_differ
#print axioms short_circuit_eager_differ
#print axioms unready_redex
#print axioms policy_does_not_express_readiness
#print axioms raw_firing_stops
#print axioms no_raw_hosting
#print axioms settled_run
#print axioms in_place_without_spare_identity
#print axioms root_commit_moves_the_atom
#print axioms top_flatRoot_steps
#print axioms licence_not_replacementMap
#print axioms elaboration_contracts
#print axioms elaboration_misses
#print axioms premise_excluded
#print axioms binder_excluded
#print axioms collection_excluded
#print axioms equation_excluded
#print axioms variable_left_excluded
#print axioms beta_excluded

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Controls
