module

public import Mettapedia.GSLT.Compilation.Correctness.ConstructorBehavior

/-!
# Inductive invariants from constructor families

An upper bound on the possible successor constructors suffices to
separate two terms. Unlike a bisimulation, it need not show how to
realize any of the suggested edges. A conditional rewrite is safe to
include even when its premises cannot be decided.

The invariant is local to a language with its own equations. Applying
a language map can add a new outgoing edge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConstructorInvariants

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ConstructorBehavior
open ScopedContexts (Reading source move)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate semanticReach)

def inside (keys : List Key) (x : Pattern) : Prop :=
  ∃ k ∈ keys, head x = some k

def closedRule (keys : List Key) (r : RewriteRule) : Bool :=
  match head r.left with
  | none => false
  | some a => if a ∈ keys then (head r.right).any (· ∈ keys) else true

def closed (lang : LanguageDef.Source) (keys : List Key) := lang.rewrites.all (closedRule keys)

variable (lang : LanguageDef.Source) (env : Engine.RelationEnv) (policy : Reading)
  {keys : List Key}

theorem one (ok : closed lang keys = true) {s t : Pattern}
    (start : inside keys s) (step : StepWith (ScopedContexts.policy env lang policy) env lang s t) : inside keys t := by
  obtain ⟨a,active,input⟩ := start
  obtain ⟨w,valid⟩ := step
  have fire {r : RewriteRule} {initial final : Bindings} {i : Nat}
      (found : lang.rewrites[i]? = some r)
      (hit : initial ∈ Inputs.schematic.matchLeft r s) (built : ruleReduct? r final .schematic = some t) : inside keys t := by
    have check := List.all_eq_true.mp ok r (List.mem_of_getElem? found)
    cases lh : head r.left with
    | none => simp [closedRule,lh] at check
    | some k =>
      obtain rfl := Option.some.inj ((ConstructorBehavior.match_head_at .schematic lh hit).symm.trans input)
      cases rh : head r.right with
      | none => simp [closedRule,lh,active,rh] at check
      | some b =>
        simp [closedRule,lh,active,rh] at check
        exact ⟨b,check,reduct_head built rh⟩
  generalize ScopedContexts.policy env lang policy = reading at valid
  cases valid with
  | rule found hit _ built => exact fire found hit built
  | equationalRule found hit _ built => exact fire found hit built
  | presentedRule found hit _ built => exact fire found hit built

theorem transfer (stable : respects lang keys = true) {s t : Pattern} (eq : Equivalent env lang s t) :
    inside keys s → inside keys t := by
  rintro ⟨k,active,key⟩
  have hit : observe keys t = some k := by
    rw [← law_transfer stable eq]
    simp [observe,key,active]
  exact ⟨k,active,(Option.filter_eq_some_iff.mp hit).1⟩

theorem invariant (ok : closed lang keys = true) (stable : respects lang keys = true)
    {s t : Pattern} (start : inside keys s) (path : (source env lang policy).MultiStep s t) :
    inside keys t := by
  refine GSLT.MultiStep.rec (S := source env lang policy)
    (motive := fun a b _ => inside keys a → inside keys b)
    (fun _ x => x) ?_ path start
  intro a b c step _ ih initial
  obtain ⟨_,_,before,fire,after⟩ := step
  exact ih (transfer lang env stable after
    (one lang env policy ok (transfer lang env stable before initial) fire))

def outside (stable : respects lang keys = true) : EquationPredicate (source env lang policy) where
  val x := ¬ inside keys x
  property := by
    intro x y eq
    exact not_congr ⟨transfer lang env stable eq,transfer lang env stable ((equivalentSetoid env lang).iseqv.symm eq)⟩

theorem unreachable (ok : closed lang keys = true) (stable : respects lang keys = true)
    {s : Pattern} (start : inside keys s) :
    ¬ (semanticReach _ (outside lang env policy stable)).val s := by
  rintro ⟨t,path,miss⟩
  exact miss (invariant lang env policy ok stable start path)

theorem separates (ok : closed lang keys = true) (laws : respects lang keys = true)
    (select : Nat → Bool) {s t : Pattern} (start : inside keys s) (miss : ¬ inside keys t) :
    let lib := ScopedContexts.compile env lang
    ¬ Relation.ReflTransGen (move policy select lib) s t := by
  intro lib run
  obtain ⟨_,path,eq⟩ := (ScopedContexts.run_iff env lang policy select s t).mp run
  exact miss (transfer lang env laws eq (invariant lang env policy ok laws start path))

#print axioms separates
#print axioms unreachable

namespace Examples

open ConstructorBehavior.Examples

def inspecting := additional seed
def allowed : List Key := [("Start",1),("Seed",0)]

theorem upper_only : closed inspecting allowed = true ∧ certified inspecting allowed = false := by
  decide +kernel

theorem omits_exit : closed inspecting [("Start",1)] = false := by decide +kernel

theorem leaves_out_ready (env : Engine.RelationEnv) (policy : Reading)
    (select : Nat → Bool) (x y : Pattern) :
    let lib := ScopedContexts.compile env inspecting
    ¬ Relation.ReflTransGen (move policy select lib)
      (unary "Start" x) (unary "Ready" y) := by
  apply separates inspecting env policy upper_only.1 (by decide +kernel) select
  · exact ⟨("Start",1),by decide,rfl⟩
  · simp [inside,head,unary,allowed]

def crossing : LanguageDef.Source :=
  { growing with equations := [⟨"Exit",[("x",.base "Term")],[],
    unary "Ready" (.fvar "x"),unary "Start" (.fvar "x"),none⟩] }

theorem rewrite_only_would_miss :
    closed crossing allowed = true ∧ respects crossing allowed = false := by decide +kernel

theorem equation_path (env : Engine.RelationEnv) (policy : Reading)
    (select : Nat → Bool) :
    let lib := ScopedContexts.compile env crossing
    Relation.ReflTransGen (move policy select lib)
      (unary "Start" seed) (unary "Ready" seed) := by
  have eq : OnePass.Equivalent env crossing (unary "Start" seed) (unary "Ready" seed) := by
    refine .rel _ _ (.inContext .hole (redex := unary "Start" seed)
      (contractum := unary "Ready" seed) (.inl ?_))
    exact .reverse (equation := ⟨"Exit",[("x",.base "Term")],[],
      unary "Ready" (.fvar "x"),unary "Start" (.fvar "x"),none⟩)
      (initial := [("x",seed)]) (final := [("x",seed)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (.nil _)
  apply Relation.ReflTransGen.single
  apply Or.inr
  apply (ConditionalExecution.conversion_iff env crossing .schematic _ _).mpr
  exact literal_inclusion env crossing (by
    intro e mem
    obtain rfl := List.mem_singleton.mp mem
    rfl) eq

#print axioms leaves_out_ready
#print axioms equation_path

end Examples

end Mettapedia.GSLT.Compilation.Correctness.ConstructorInvariants
