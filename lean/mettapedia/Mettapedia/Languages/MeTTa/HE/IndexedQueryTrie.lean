module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-!
# Ordered token prefixes of a grounding-space query

A reached index has expression openings, literal keys, unifying keys,
and leaves carrying occurrence identities. Expanding one stored atom
visits unifying keys before equality keys, in the reached order within
each kind. Expansion stops at the end of that atom, not at the end of
the stored path. Its continuation is the strictly smaller trie below
the prefix just consumed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedQueryTrie

open Spec.Eval.Entry (Value)

inductive Key where
  | opening (arity : Nat)
  | literal (spelling : Nat) (atom : Value)
  | flexible (atom : Value)

def Key.unifying : Key → Bool
  | .flexible _ => true
  | _ => false

inductive Trie where
  | leaf (occurrences : List Nat)
  | fork (keys : List (Key × Trie))

abbrev Below (tree : Trie) := { child : Trie // sizeOf child < sizeOf tree }

def children : (tree : Trie) → List (Key × Below tree)
  | .leaf _ => []
  | .fork keys => keys.attach.map fun ⟨(key,child),inside⟩ => (key,⟨child,by
      have smaller := List.sizeOf_lt_of_mem inside
      simp at smaller ⊢
      omega⟩)

def flexibleChildren (tree : Trie) : List (Key × Below tree) :=
  (children tree).filter (fun edge => edge.1.unifying)

def equalChildren (tree : Trie) : List (Key × Below tree) :=
  (children tree).filter (fun edge => !edge.1.unifying)

def unpackOrder (tree : Trie) : List (Key × Below tree) := flexibleChildren tree ++ equalChildren tree

/-- Frames awaiting at least one more child of an expression. The
completed children are kept in reverse order during the traversal. -/
structure Pending where
  missingAfterNext : Nat
  seen : List Value

inductive Taken where
  | complete (atom : Value)
  | more (wait : List Pending)

def appendAtom (atom : Value) : List Pending → Taken
  | [] => .complete atom
  | ⟨0,seen⟩ :: parent => appendAtom (.expression .active ((atom :: seen).reverse)) parent
  | ⟨remaining + 1,seen⟩ :: parent => .more (⟨remaining,atom :: seen⟩ :: parent)

def takeKey (wait : List Pending) : Key → Taken
  | .opening 0 => appendAtom (.expression .active []) wait
  | .opening (remaining + 1) => .more (⟨remaining,[]⟩ :: wait)
  | .literal _ atom | .flexible atom => appendAtom atom wait

/-- A single-atom cursor, not an enumeration of every complete path.
In particular a shared expression prefix is emitted once, with the
same continuation regardless of the number of leaves below it. -/
def unpackFrom (tree : Trie) (wait : List Pending) : List (Value × Below tree) :=
  (unpackOrder tree).flatMap fun (key,child) =>
    match takeKey wait key with
    | .complete atom => [(atom,child)]
    | .more next => (unpackFrom child.1 next).map fun (atom,below) =>
      (atom,⟨below.1,below.2.trans child.2⟩)
termination_by sizeOf tree
decreasing_by exact child.2

def unpack (tree : Trie) : List (Value × Below tree) := unpackFrom tree []

def openingChildren (tree : Trie) (arity : Nat) : List (Below tree) :=
  (equalChildren tree).filterMap fun (key,child) => match key with
    | .opening found => if found == arity then some child else none
    | _ => none

def literalChildren (tree : Trie) : List ((Nat × Value) × Below tree) :=
  (equalChildren tree).filterMap fun (key,child) => match key with
    | .literal spelling atom => some ((spelling,atom),child)
    | _ => none

def unifyingChildren (tree : Trie) : List (Value × Below tree) :=
  (flexibleChildren tree).filterMap fun (key,child) => match key with
    | .flexible atom => some (atom,child)
    | _ => none

/-- The directory's spelling order can differ from the local edge order.
Edges for a spelling not present below this prefix contribute nothing. -/
def spellingChildren (tree : Trie) (spellings : List Nat) : List (Below tree) :=
  spellings.flatMap fun spelling => (literalChildren tree).filterMap fun ((found,_),child) =>
    if found == spelling then some child else none

namespace Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def simple : Trie := .fork [(.literal 1 (.symbol "literal"),.leaf [1]),
  (.flexible (.var "v"),.leaf [2]),(.opening 0,.leaf [3])]

theorem expansion_places_unifiers_before_equality_keys :
    (unpack simple).map (Value.erase ∘ Prod.fst) = [.var "v",.symbol "literal",.expression []] := by cbv

def suffix : Trie := .fork [(.literal 4 (.symbol "suffix"),.leaf [8,2]),
  (.flexible (.var "rest"),.leaf [12])]

def nested : Trie := .fork [(.opening 2,.fork [(.opening 0,
  .fork [(.opening 1,.fork [(.literal 5 (.symbol "child"),suffix)])])])]

def counts (tree : Trie) : List Nat := match tree with
  | .leaf found => found
  | .fork _ => []

theorem expansion_stops_before_the_suffix :
    (unpack nested).map (fun (value,child) => (value.erase,
      (unpack child.1).map fun (next,later) => (next.erase,counts later.1))) =
      [(.expression [.expression [],.expression [.symbol "child"]],
        [(.var "rest",[12]),(.symbol "suffix",[8,2])])] := by cbv

theorem directory_and_unpack_orders_are_distinct :
    (spellingChildren (.fork [(.literal 1 (.symbol "a"),.leaf [1]),(.literal 2 (.symbol "b"),.leaf [2])])
      [2,7,1]).map (fun child => counts child.1) = [[2],[1]] := by cbv

#print axioms expansion_places_unifiers_before_equality_keys
#print axioms expansion_stops_before_the_suffix
#print axioms directory_and_unpack_orders_are_distinct

end Controls

end Mettapedia.Languages.MeTTa.HE.IndexedQueryTrie
