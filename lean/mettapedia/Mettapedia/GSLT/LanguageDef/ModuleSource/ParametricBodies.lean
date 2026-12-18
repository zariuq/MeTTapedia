module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

/-!
# Operational bodies of typed declarations

A value interpretation of rewrites uses labels, patterns and ordered
premises. Sort checking uses the full typed source. The projection below
is restricted to step and relation premises. It fails on equations,
inferences, scoped side conditions and hypotheses that the value
interpretation cannot express. A replacement needs the parameter names
of the parent constructor, which the projection to bodies forgets.

The typed source retains the parameter telescopes. A body over untyped
values carries no extra arguments at the object level. Its empty ordinary
type context marks that this is a projection for such observations only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricBodies

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern Premise RewriteRule)
open ParametricDecode (Rule Hypothesis)
open ParametricDeclarations (Written Source)
open ParametricAssembly (Layer)

variable {A B : Type}

def premise? : Hypothesis A → Option Premise
  | .call c => some (.relationQuery c.head c.args)
  | .proving (.holds .step) [] none l r => some (.congruence l r)
  | _ => none

def rewrite? (s : Written Rule) : Option RewriteRule := do
  let .rewriting l r := s.body.goal | none
  let ps ← s.body.hypotheses.mapM premise?
  return ⟨s.body.label,[],ps,l,r,none⟩

def rewrites? (rs : List (Written Rule)) : Option (List RewriteRule) := rs.mapM rewrite?

/-- A host relation remains a query, and a call retains its whole input
and reply pattern in their original order. -/
inductive SamePremise : Hypothesis A → Premise → Prop where
  | call (c : Judgments.Call) : SamePremise (.call c) (.relationQuery c.head c.args)
  | step (l r : Pattern) : SamePremise (.proving (.holds .step) [] none l r) (.congruence l r)

theorem premise_iff (p : Hypothesis A) (q : Premise) : premise? p = some q ↔ SamePremise p q := by
  constructor
  · intro h
    unfold premise? at h
    split at h
    · obtain rfl := Option.some.inj h
      exact .call _
    · obtain rfl := Option.some.inj h
      exact .step _ _
    · contradiction
  · intro h
    cases h <;> rfl

theorem ordered (f : A → Option B) (R : A → B → Prop) (reads : ∀ a b, f a = some b ↔ R a b)
    (xs : List A) (ys : List B) : xs.mapM f = some ys ↔ List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys <;> simp [List.mapM_cons, Option.bind_eq_some_iff, reads, ih]

structure SameBody (s : Written Rule) (r : RewriteRule) : Prop where
  label : r.name = s.body.label
  hypotheses : List.Forall₂ SamePremise s.body.hypotheses r.premises
  goal : s.body.goal = .rewriting r.left r.right
  noBindings : r.bindings = none
  untyped : r.typeContext = []

theorem rewrite_iff (s : Written Rule) (r : RewriteRule) :
    rewrite? s = some r ↔ SameBody s r := by
  constructor
  · intro h
    unfold rewrite? at h
    split at h
    · rename_i l u eq
      obtain ⟨ps,read,k⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj k
      exact ⟨rfl,(ordered _ _ premise_iff _ _).mp read,eq,rfl,rfl⟩
    · contradiction
  · intro h
    have read := (ordered _ _ premise_iff _ _).mpr h.hypotheses
    simp [rewrite?,h.goal,read,← h.label,← h.noBindings,← h.untyped]

/-- Every input rule corresponds to exactly one output at that position. -/
theorem rewrites_iff (rs : List (Written Rule)) (out : List RewriteRule) :
    rewrites? rs = some out ↔ List.Forall₂ SameBody rs out :=
  ordered _ _ rewrite_iff _ _

/-- Imports are identified by their source file and chosen theory. -/
abbrev Imports := List ((String × String) × List RewriteRule)

def batchRules : ParametricDeclarations.Batch → List (Written Rule)
  | .extend b => b.rules
  | .expose _ | .replace _ => []

def localBodies : ParametricDeclarations.Batch → Bool
  | .replace _ => false
  | _ => true

@[simp] theorem extension (b : ParametricDeclarations.Block) : localBodies (.extend b) := rfl

def layer? (lib : Imports) : Layer ParametricDeclarations.Batch → Option (List RewriteRule)
  | .imported file t => lib.lookup (file,t)
  | .own blocks => if blocks.all localBodies then rewrites? (blocks.flatMap batchRules) else none

def projected? (lib : Imports) (s : Source) : Option (List RewriteRule) := do
  let e ← (ParametricDeclarations.assemble s).toOption
  let parts ← e.layers.mapM (layer? lib)
  return parts.flatten

inductive SameLayer (lib : Imports) : Layer ParametricDeclarations.Batch → List RewriteRule → Prop where
  | imported {file t rs} (found : lib.lookup (file,t) = some rs) : SameLayer lib (.imported file t) rs
  | own {blocks rs} (localOnly : blocks.all localBodies)
      (same : List.Forall₂ SameBody (blocks.flatMap batchRules) rs) :
      SameLayer lib (.own blocks) rs

theorem layer_iff (lib : Imports) (b : Layer ParametricDeclarations.Batch) (rs : List RewriteRule) :
    layer? lib b = some rs ↔ SameLayer lib b rs := by
  constructor
  · intro h
    cases b with
    | imported => exact .imported h
    | own =>
      rw [layer?] at h
      split at h
      · exact .own (by assumption) ((rewrites_iff _ _).mp h)
      · contradiction
  · intro h
    cases h with
    | imported found => exact found
    | own localOnly same =>
      rw [layer?,ite_eq_left localOnly]
      exact (rewrites_iff _ _).mpr same

/-- Exactly the imported bodies and the projected local bodies, in the
order in which the source instantiates its theories. -/
theorem projected_iff (lib : Imports) (s : Source) (out : List RewriteRule) :
    projected? lib s = some out ↔
      ∃ e groups, ParametricDeclarations.assemble s = .ok e ∧
        List.Forall₂ (SameLayer lib) e.layers groups ∧ groups.flatten = out := by
  cases h : ParametricDeclarations.assemble s with
  | error msg => simp [projected?,h,Except.toOption]
  | ok e => simp [projected?,h,Except.toOption,Option.bind_eq_some_iff,ordered _ _ (layer_iff lib)]

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricBodies
