module

public import Mettapedia.GSLT.Compilation.Correctness.TypedSourceContexts
public import Mettapedia.OSLF.MeTTaIL.ContextSubstitution

/-!
# Local freshness in the declaration of a rule

A constraint on one of the rule's own binders limits the variables a
metavariable may depend on. It has no additional premise at the outer
scope. Other freshness tests remain ordinary premises. The position
of each retained premise is the number of earlier retained premises.
The same renumbering acts on all references to the original sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.LocalFreshness

open Mettapedia.OSLF.MeTTaIL Syntax
open TypedSourceContexts (Body ruleBody equationBody)

/-- An authored non-empty argument list fixes the arity of its
variable. At the guard the checker reads the applied result. -/
def applied (r : RewriteRule) (x : String) : Bool :=
  r.bindings.any fun d => d.occurrences.any fun o => o.name == x && !o.arguments.isEmpty

def anchors (dir : CoreReduction.Direction) (r : RewriteRule) :=
  (CoreReduction.guardAnchors dir r.typeContext r.premises r.left r.right).filter
    fun a => !applied r a.1

def remaining (labels : CoreReduction.Anchors) (p : Premise) :=
  !CoreReduction.boundFreshness labels p

def retain (dir : CoreReduction.Direction) (r : RewriteRule) := remaining (anchors dir r)

/-- Extra inferred variable types cannot change which freshness
constraints denote local dependencies. -/
def sameScope (dir : CoreReduction.Direction) (before after : RewriteRule) : Bool :=
  before.premises.map (retain dir before) == after.premises.map (retain dir after)

def active (dir : CoreReduction.Direction) (r : RewriteRule) : RulePatternSite → Bool
  | .premise i .. => r.premises[i]?.any (retain dir r)
  | _ => true

def position (dir : CoreReduction.Direction) (r : RewriteRule) (i : Nat) :=
  ((r.premises.take i).filter (retain dir r)).length

def move (dir : CoreReduction.Direction) (r : RewriteRule) : RulePatternSite → RulePatternSite
  | .premise i depth arg => .premise (position dir r i) depth arg
  | s => s

def occurrence (dir : CoreReduction.Direction) (r : RewriteRule) (o : MetavariableOccurrence) :=
  {o with site := move dir r o.site}

def declaration (dir : CoreReduction.Direction) (r : RewriteRule) (d : RuleBindingSpec) : RuleBindingSpec :=
  {d with occurrences := (d.occurrences.filter (fun o => active dir r o.site)).map (occurrence dir r)}

/-- Classify the original sites before installing any inferred
arguments. Inferred arguments do not turn an implicit guard into a
written application. -/
def attach (dir : CoreReduction.Direction) (r : RewriteRule) (d : Option RuleBindingSpec) : RewriteRule :=
  {r with premises := r.premises.filter (retain dir r), bindings := d.map (declaration dir r)}

def attachEquation (e : Equation) (d : Option RuleBindingSpec) : Equation :=
  let r := attach .equation (ScopedEquationExecution.orientedRule e .forward) d
  {e with premises := r.premises, bindings := r.bindings}

def project (dir : CoreReduction.Direction) (r : RewriteRule) : RewriteRule := attach dir r r.bindings
def projectEquation (e : Equation) : Equation := attachEquation e e.bindings

def rule (r : RewriteRule) := ruleBody (project .rewrite r)
def law (e : Equation) := equationBody (projectEquation e)

theorem retained {dir : CoreReduction.Direction} {r : RewriteRule} {i : Nat} {p : Premise}
    (seen : r.premises[i]? = some p) (kept : retain dir r p) :
    (project dir r).premises[position dir r i]? = some p := by
  obtain ⟨index,rfl⟩ := List.getElem?_eq_some_iff.mp seen
  have split := (List.take_append_drop i r.premises).symm
  rw [List.drop_eq_getElem_cons index] at split
  change (r.premises.filter (retain dir r))[position dir r i]? = _
  conv => lhs; lhs; rw [split,List.filter_append,List.filter_cons_of_pos kept]
  simp [position]

theorem exact_premise {dir : CoreReduction.Direction} {r : RewriteRule} {i depth arg : Nat}
    (kept : active dir r (.premise i depth arg)) :
    (project dir r).premises[position dir r i]? = r.premises[i]? := by
  cases h : r.premises[i]? with
  | none => simp [active,h] at kept
  | some p =>
    have actual : retain dir r p := by simpa [active,h] using kept
    exact retained h actual

theorem operand (dir : CoreReduction.Direction) (r : RewriteRule) {s : RulePatternSite} (kept : active dir r s) :
    RuleBinding.sitePattern? (project dir r) (move dir r s) = RuleBinding.sitePattern? r s := by
  cases s with
  | left | right => rfl
  | premise => simp only [move,RuleBinding.sitePattern?,exact_premise kept]

theorem local_depth (dir : CoreReduction.Direction) (r : RewriteRule) {s : RulePatternSite} (kept : active dir r s) :
    RuleBinding.siteBinderDepth? (project dir r) (move dir r s) = RuleBinding.siteBinderDepth? r s := by
  cases s with
  | left | right => rfl
  | premise => simp only [move,RuleBinding.siteBinderDepth?,exact_premise kept]

theorem exact_use (dir : CoreReduction.Direction) (r : RewriteRule) (o : MetavariableOccurrence) (kept : active dir r o.site) :
    RuleBinding.occurrenceDeclared (project dir r) (occurrence dir r o) =
      RuleBinding.occurrenceDeclared r o ∧
    RuleBinding.occurrenceDepthAtSite? (project dir r) (move dir r o.site) o.path =
      RuleBinding.occurrenceDepthAtSite? r o.site o.path := by
  simp only [RuleBinding.occurrenceDeclared,RuleBinding.occurrenceDepthAtSite?,occurrence,
    operand dir r kept,local_depth dir r kept,and_self]

open ContextSubstitution

/-- A fixed closed term is enough to detect all uses of a forbidden
slot. Simultaneous substitution is capture-avoiding below every binder. -/
def mask (forbidden : Nat → Bool) : Assignment := fun i =>
  if forbidden i then .lambda none (.bvar 0) else .bvar i

def independent (forbidden : Nat → Bool) (p : Pattern) :=
  substitute (mask forbidden) p == p

/-- An operand passes the test exactly when no variation of the
forbidden slots can change its value. -/
theorem independent_iff (forbidden : Nat → Bool) (p : Pattern) :
    independent forbidden p ↔
      ∀ a b : Assignment, (∀ i, forbidden i = false → a i = b i) →
        substitute a p = substitute b p := by
  rw [independent,beq_iff_eq]
  constructor
  · intro fixed a b same
    have composed : (fun i => substitute a (mask forbidden i)) =
        (fun i => substitute b (mask forbidden i)) := by
      funext i
      unfold mask
      cases h : forbidden i with
      | false => exact same i h
      | true => rfl
    rw [← fixed,substitute_comp,substitute_comp,composed]
  · intro unchanging
    have eq := unchanging (mask forbidden) Pattern.bvar
      (fun i free => by simp [mask,free])
    simpa using eq

def unavailable (dropped : List String) (labels : List (Option String)) : Nat → Bool :=
  fun i => (labels[i]?.join).any dropped.contains

theorem excluded_not_usable {dropped : List String} {labels : List (Option String)}
    {x : String} {i : Nat} (excluded : x ∈ dropped) (binder : labels[i]? = some (some x)) :
    independent (unavailable dropped labels) (.bvar i) = false := by
  simp [independent,mask,unavailable,binder,excluded,substitute]

end Mettapedia.GSLT.Compilation.Correctness.LocalFreshness

#print axioms Mettapedia.GSLT.Compilation.Correctness.LocalFreshness.exact_use
