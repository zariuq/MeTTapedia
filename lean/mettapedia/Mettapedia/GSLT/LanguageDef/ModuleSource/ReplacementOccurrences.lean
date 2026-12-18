module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorOccurrences
public import Mettapedia.OSLF.MeTTaIL.RuleBinding

/-!
# Moving explicit contextual occurrences through a replacement

For a named permutation the new child position is the position of
the original argument in the reordered list. For a collection it
is a child below the collection wrapper. Applying the very argument
map to a list of distinct position markers gives either address.

The old and new addresses must denote the same variable at the same
binder depth. Each argument of the explicit substitution is itself
transformed as a term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementOccurrences

open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern RewriteRule MetavariableOccurrence RuleBindingSpec)
open RuleBinding (occurrenceAt? occurrenceDepthAtSite? sitePattern?)

variable (name : String) (assign : List Pattern → List Pattern)

def child (arity i : Nat) : Option (List Nat) := do
  let markers := (List.range arity).map Pattern.bvar
  match assign markers with
  | [.collection _ xs _] => return [0,← xs.findIdx? (· == .bvar i)]
  | xs => return [← xs.findIdx? (· == .bvar i)]

def move : Pattern → List Nat → Option (List Nat)
  | .fvar _,[] => some []
  | .apply op args,i :: rest => do
    let x ← args[i]?
    let first ← if op = name then child assign args.length i else some [i]
    return first ++ (← move x rest)
  | .lambda _ t,0 :: rest | .multiLambda _ _ t,0 :: rest |
    .subst t _,0 :: rest => return 0 :: (← move t rest)
  | .subst _ a,1 :: rest => return 1 :: (← move a rest)
  | .collection _ xs tail,i :: rest =>
    match xs[i]? with
    | some x => return i :: (← move x rest)
    | none => if tail.isSome && i == xs.length && rest.isEmpty then some [i] else none
  | _,_ => none
termination_by structural _ p => p

variable (term : Pattern → Pattern) (before after : RewriteRule)

def atOccurrence (o : MetavariableOccurrence) : Option MetavariableOccurrence := do
  let x ← sitePattern? before o.site
  guard (occurrenceAt? x o.path = some o.name)
  let y ← sitePattern? after o.site
  let path ← move name assign x o.path
  guard (occurrenceAt? y path = some o.name)
  let level ← occurrenceDepthAtSite? before o.site o.path
  guard (occurrenceDepthAtSite? after o.site path = some level)
  return {o with path,arguments := o.arguments.map term}

def spec (b : RuleBindingSpec) : Option RuleBindingSpec := do
  let os ← b.occurrences.mapM (atOccurrence name assign term before after)
  return {b with occurrences := os}

structure Relocated (o p : MetavariableOccurrence) : Prop where
  variableName : p.name = o.name
  sameSite : p.site = o.site
  arguments : p.arguments = o.arguments.map term
  path : ∃ x y, sitePattern? before o.site = some x ∧ sitePattern? after o.site = some y ∧
    occurrenceAt? x o.path = some o.name ∧ move name assign x o.path = some p.path ∧
      occurrenceAt? y p.path = some o.name
  depth : ∃ n, occurrenceDepthAtSite? before o.site o.path = some n ∧
    occurrenceDepthAtSite? after p.site p.path = some n

theorem relocated {o p : MetavariableOccurrence}
    (seen : atOccurrence name assign term before after o = some p) :
    Relocated name assign term before after o p := by
  simp only [atOccurrence,guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
  obtain ⟨x,first,u,valid,y,last,loc,atLoc,v,there,n,binder,w,same,rfl⟩ := seen
  split at valid <;> try contradiction
  split at there <;> try contradiction
  split at same <;> try contradiction
  exact ⟨rfl,rfl,rfl,⟨x,y,first,last,by assumption,atLoc,by assumption⟩,
    ⟨n,binder,by assumption⟩⟩

theorem carried {b c : RuleBindingSpec}
    (received : spec name assign term before after b = some c) :
    c.dependencies = b.dependencies ∧
    List.Forall₂ (Relocated name assign term before after) b.occurrences c.occurrences := by
  simp only [spec,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at received
  obtain ⟨os,seen,rfl⟩ := received
  exact ⟨rfl,(List.mapM_eq_some_iff_forall₂.mp seen).imp fun _ _ h => relocated _ _ _ _ _ h⟩

/-- The occurrence list is either transformed in its entirety or the
caller must refuse the replacement. -/
def update : RewriteRule :=
  {after with bindings := before.bindings.bind (spec name assign term before after)}

theorem for_every_entry (retained :
    (update name assign term before after).bindings.isSome = before.bindings.isSome)
    {b} (present : before.bindings = some b) :
    ∃ c, (update name assign term before after).bindings = some c ∧
      c.dependencies = b.dependencies ∧
      List.Forall₂ (Relocated name assign term before after) b.occurrences c.occurrences := by
  simp only [update,present,Option.bind_some] at retained ⊢
  cases h : spec name assign term before after b with
  | none => rw [h] at retained; contradiction
  | some c => exact ⟨c,rfl,carried _ _ _ _ _ h⟩

/-- An equation and a rewrite use the same positions and scopes. -/
def asRule (e : Syntax.Equation) : RewriteRule :=
  ⟨e.name,e.typeContext,e.premises,e.left,e.right,e.bindings⟩

section Examples

private def swap : List Pattern → List Pattern
  | [x,y] => [y,x]
  | xs => xs

private def packing (xs : List Pattern) : List Pattern := [.collection .hashBag xs none]

private def repeated := Pattern.apply "Pair" [.fvar "p",.fvar "p"]

#guard move "Pair" swap repeated [0] == some [1]
#guard move "Pair" swap repeated [1] == some [0]
#guard move "Pair" swap repeated [2] == none
#guard move "Pair" packing (.lambda (some "z") repeated) [0,1] == some [0,0,1]

end Examples

end Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementOccurrences

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementOccurrences.carried
