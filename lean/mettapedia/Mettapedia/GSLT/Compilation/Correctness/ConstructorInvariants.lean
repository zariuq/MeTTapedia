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
open BehavioralSearch.Compiled
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate semanticReach)

theorem arity (sites : Pattern) (bs : Bindings) (d : Nat)
    {xs ys : List Pattern} (built : applyBindingsMovedList? sites bs d xs = some ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp [applyBindingsMovedList?_nil] at built
    simp [← built]
  | cons x xs ih =>
    rw [applyBindingsMovedList?_cons] at built
    obtain ⟨z,_,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨zs,ok,rfl⟩ := Option.map_eq_some_iff.mp rest
    exact congrArg Nat.succ (ih ok)

theorem output {r : RewriteRule} {bs : Bindings} {t : Pattern}
    (raw : r.bindings = none) (built : ruleReduct? r bs = some t)
    {b : Key} (rh : head r.right = some b) : head t = some b := by
  obtain ⟨f,xs,shape,rfl⟩ := head_eq rh
  rw [ruleReduct?_of_undeclared_moved raw,shape,applyBindingsMoved?_apply] at built
  obtain ⟨ys,ok,rfl⟩ := Option.map_eq_some_iff.mp built
  rw [head,arity _ _ _ ok]

def inside (keys : List Key) (x : Pattern) : Prop :=
  ∃ k ∈ keys, head x = some k

def closedRule (keys : List Key) (r : RewriteRule) : Bool :=
  match head r.left with
  | none => false
  | some a => if a ∈ keys then r.bindings.isNone && (head r.right).any (· ∈ keys) else true

def closed (lang : LanguageDef) (keys : List Key) := lang.rewrites.all (closedRule keys)

variable (lang : LanguageDef) (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy)
  {keys : List Key}

theorem one (ok : closed lang keys = true) {s t : Pattern}
    (start : inside keys s) (step : StepWith policy env lang s t) : inside keys t := by
  obtain ⟨a,active,input⟩ := start
  obtain ⟨w,valid⟩ := step
  have fire {r : RewriteRule} {initial final : Bindings} {i : Nat}
      (found : lang.rewrites[i]? = some r)
      (hit : initial ∈ matchRule r s) (built : ruleReduct? r final = some t) : inside keys t := by
    have check := List.all_eq_true.mp ok r (List.mem_of_getElem? found)
    cases lh : head r.left with
    | none => simp [closedRule,lh] at check
    | some k =>
      obtain rfl := Option.some.inj ((match_head lh hit).symm.trans input)
      cases rh : head r.right with
      | none => simp [closedRule,lh,active,rh] at check
      | some b =>
        simp [closedRule,lh,active,rh] at check
        exact ⟨b,check.2,output check.1 built rh⟩
  cases valid with
  | rule found hit _ built => exact fire found hit built
  | equationalRule found hit _ built => exact fire found hit built
  | presentedRule found hit _ built => exact fire found hit built

theorem transfer (stable : Stable lang env keys) {s t : Pattern} (eq : Equivalent env lang s t) :
    inside keys s → inside keys t := by
  rintro ⟨k,active,key⟩
  exact ⟨k,active,stable s t eq k active key⟩

theorem invariant (ok : closed lang keys = true) (stable : Stable lang env keys)
    {s t : Pattern} (start : inside keys s) (path : (written policy env lang).MultiStep s t) :
    inside keys t := by
  refine GSLT.MultiStep.rec (S := written policy env lang)
    (motive := fun a b _ => inside keys a → inside keys b)
    (fun _ x => x) ?_ path start
  intro a b c step _ ih initial
  obtain ⟨_,_,before,fire,after⟩ := step
  exact ih (transfer lang env stable after
    (one lang env policy ok (transfer lang env stable before initial) fire))

def outside (stable : Stable lang env keys) : EquationPredicate (written policy env lang) where
  val x := ¬ inside keys x
  property := by
    intro x y eq
    exact not_congr ⟨transfer lang env stable eq,transfer lang env stable (.symm _ _ eq)⟩

theorem unreachable (ok : closed lang keys = true) (stable : Stable lang env keys)
    {s : Pattern} (start : inside keys s) :
    ¬ (semanticReach _ (outside lang env policy stable)).val s := by
  rintro ⟨t,path,miss⟩
  exact miss (invariant lang env policy ok stable start path)

theorem separates (ok : closed lang keys = true) (laws : respects lang keys = true)
    (select : Nat → Bool) {s t : Pattern} (start : inside keys s) (miss : ¬ inside keys t) :
    let lib := PathsModulo.compile env lang
    ¬ Relation.ReflTransGen (lib.moveWith (contraction select policy lib.image)) s t := by
  let stable := respects_stable lang env laws
  intro lib run
  obtain ⟨_,path,eq⟩ := (PathsModulo.relative_reachability env lang
    (contraction_iff select policy env lang) s t).mp run
  exact miss (transfer lang env stable eq (invariant lang env policy ok stable start path))

#print axioms separates
#print axioms unreachable

namespace Examples

open ConstructorBehavior.Examples

def inspecting := additional seed
def allowed : List Key := [("Start",1),("Seed",0)]

theorem upper_only : closed inspecting allowed = true ∧ certified inspecting allowed = false := by
  decide +kernel

theorem omits_exit : closed inspecting [("Start",1)] = false := by decide +kernel

theorem leaves_out_ready (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy)
    (select : Nat → Bool) (x y : Pattern) :
    let lib := PathsModulo.compile env inspecting
    ¬ Relation.ReflTransGen (lib.moveWith (contraction select policy lib.image))
      (unary "Start" x) (unary "Ready" y) := by
  apply separates inspecting env policy upper_only.1 (by decide +kernel) select
  · exact ⟨("Start",1),by decide,rfl⟩
  · simp [inside,head,unary,allowed]

def crossing : LanguageDef :=
  { growing with equations := [⟨"Exit",[("x",.base "Term")],[],
    unary "Ready" (.fvar "x"),unary "Start" (.fvar "x"),none⟩] }

theorem rewrite_only_would_miss :
    closed crossing allowed = true ∧ respects crossing allowed = false := by decide +kernel

theorem equation_path (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy)
    (select : Nat → Bool) :
    let lib := PathsModulo.compile env crossing
    Relation.ReflTransGen (lib.moveWith (contraction select policy lib.image))
      (unary "Start" seed) (unary "Ready" seed) := by
  have eq : Equivalent env crossing (unary "Start" seed) (unary "Ready" seed) := by
    refine .rel _ _ (.inContext .hole (redex := unary "Start" seed)
      (contractum := unary "Ready" seed) (.inl ?_))
    exact .reverse (equation := ⟨"Exit",[("x",.base "Term")],[],
      unary "Ready" (.fvar "x"),unary "Start" (.fvar "x"),none⟩)
      (initial := [("x",seed)]) (final := [("x",seed)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (.nil _)
  exact PathsModulo.conversion_run ((PathsModulo.conversion_iff env crossing _ _).mpr eq)

#print axioms leaves_out_ready
#print axioms equation_path

end Examples

end Mettapedia.GSLT.Compilation.Correctness.ConstructorInvariants
