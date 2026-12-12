module

public import Mettapedia.Algorithms.Compression.FramedTree

/-! # Scoped positions: binder ports, collection occurrences and cuts

An address is a list of selectors. An argument selector enters a child of an application. A port
selector enters the body of a binder child: its bound variables are opened at distinct names, the
body steps with the rest of the address at every such list of names outside a finite set, and the
result is closed over the same binder, so no step meets a dangling index. An occurrence selector
enters an element of a collection: a consumed occurrence is replaced in place by its contractum,
and a kept element of a set stays beside it.

A cut selector contracts a part of a flattening carrier, whose sub-collections are places: a bag
gives any of its occurrences to the part, a set may also keep a member it gives, and a vector gives
a segment. The part is read under the carrier's laws (`Scopes.pack`: the unit when empty, the
member when single) and its contractum is merged back (`Scopes.merge`), beside the members that
stay, or in the segment's place. One member stays, and a single consumed member is an occurrence,
not a cut (`Cut`).

How a tree encodes binders and collections is a parameter (`Scopes`): which tags are applications,
binders (with their number of variables) and collections, which collections are sets or vectors,
how a binder body is opened and how a carrier packs a part and merges a contractum. Where a step may
enter is another (`Permission`), read at each node with its children, so every selector may be
guarded; a carrier whose cuts are places answers with its unit. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions

open Mettapedia.Algorithms.Compression.FramedTree (Tree)

/-! ## Cuts of a carrier -/

/-- **How a cut takes a member** of a bag or a set. -/
inductive Take
  /-- The member stays outside the part. -/
  | stay
  /-- The member is consumed into the part. -/
  | consume
  /-- The member of a set is in the part, and stays. -/
  | retain
deriving DecidableEq, Repr

section Cuts

variable {α : Type} {β : Type}

/-- The members a cut puts in its part, in order. -/
def partOf : List Take → List α → List α
  | k :: ks, x :: xs => if k = .stay then partOf ks xs else x :: partOf ks xs
  | _, _ => []

/-- The members that stay, in order. -/
def restOf : List Take → List α → List α
  | k :: ks, x :: xs => if k = .consume then restOf ks xs else x :: restOf ks xs
  | _, _ => []

theorem partOf_map (f : α → β) : ∀ (codes : List Take) (xs : List α),
    partOf codes (xs.map f) = (partOf codes xs).map f
  | k :: ks, x :: xs => by
      by_cases stay : k = .stay <;> simp [partOf, stay, partOf_map f ks xs]
  | [], _ => by simp [partOf]
  | _ :: _, [] => by simp [partOf]

theorem restOf_map (f : α → β) : ∀ (codes : List Take) (xs : List α),
    restOf codes (xs.map f) = (restOf codes xs).map f
  | k :: ks, x :: xs => by
      by_cases consume : k = .consume <;> simp [restOf, consume, restOf_map f ks xs]
  | [], _ => by simp [restOf]
  | _ :: _, [] => by simp [restOf]

end Cuts

/-- **A cut of a bag or a set of `n` members**: one code per member, a retained member only in a set,
a member that stays, and a part that is no single consumed member, which is an occurrence. -/
structure Cut (set : Bool) (codes : List Take) (n : Nat) : Prop where
  length : codes.length = n
  retain : ∀ k ∈ codes, k = .retain → set = true
  stays : ∃ k ∈ codes, k ≠ .consume
  notOccurrence : ¬ (codes.count .consume = 1 ∧ codes.count .retain = 0)

/-- **A segment of a vector of `n` members**: inside it, no single member, which is an
occurrence, and not the whole vector. -/
structure Segment (start len n : Nat) : Prop where
  inside : start + len ≤ n
  notOccurrence : len ≠ 1
  notWhole : len < n

/-! ## Addresses -/

/-- **One move of an address.** -/
inductive Selector
  /-- Child `i` of an application. -/
  | argument (i : Nat)
  /-- The body of the binder at child `i` of an application, opened at names. -/
  | port (i : Nat)
  /-- Element occurrence `i` of a collection, replaced by its contractum. -/
  | consume (i : Nat)
  /-- Element `i` of a set, kept beside its contractum. -/
  | keep (i : Nat)
  /-- A cut of a bag or a set: its part contracted, the contractum merged beside the members that
  stay. -/
  | group (codes : List Take)
  /-- A segment of a vector: its part contracted, the contractum merged in its place. -/
  | segment (start len : Nat)
deriving DecidableEq, Repr

/-- An address: the moves from a term to the part a rule contracts. -/
abbrev Address := List Selector

/-- **How an encoding scopes its nodes.** -/
structure Scopes where
  /-- The tag of an application: its children are arguments. -/
  application : List Bool → Bool
  /-- The tag of a binder, with its number of bound variables: its one child is a body. -/
  binder : List Bool → Option Nat
  /-- Open the bound variables of a body at names, one name each. -/
  opening : List String → Tree → Tree
  /-- The tag of a collection: its children are element occurrences. -/
  carrier : List Bool → Bool
  /-- The tag of a set: a selected element may be kept. -/
  set : List Bool → Bool
  /-- The tag of a vector: its members are in order. -/
  ordered : List Bool → Bool
  /-- A part of a carrier with this tag, read under the carrier's unit. -/
  pack : List Bool → Option Tree → List Tree → Tree
  /-- A contractum merged into a carrier with this tag, under the carrier's unit. -/
  merge : List Bool → Option Tree → Tree → List Tree

/-- **Where a step may enter**: an argument, the port of a binder argument, an element, or the cuts
of a carrier, each read at the node with its children. A carrier whose cuts are places answers with
its unit. -/
structure Permission where
  argument : List Bool → List Tree → Nat → Bool
  port : List Bool → List Tree → Nat → Bool
  element : List Bool → List Tree → Nat → Bool
  group : List Bool → List Tree → Option (Option Tree)

/-- **The scoped step**: a contraction `R` at the end of an address the permission allows. -/
inductive ScopedStep (S : Scopes) (m : Permission) (R : Tree → Tree → Prop) :
    Tree → Address → Tree → Prop
  | root {a b : Tree} : R a b → ScopedStep S m R a [] b
  | argument {tag : List Bool} {xs : List Tree} {i : Nat} {a b : Tree} {p : Address} :
      S.application tag = true → m.argument tag xs i = true → xs[i]? = some a →
      ScopedStep S m R a p b →
      ScopedStep S m R (.node tag xs) (.argument i :: p) (.node tag (xs.set i b))
  | port {tag btag : List Bool} {xs : List Tree} {i n : Nat} {a b : Tree} {p : Address}
      (avoid : List String) :
      S.application tag = true → m.port tag xs i = true → xs[i]? = some (.node btag [a]) →
      S.binder btag = some n →
      (∀ names : List String, names.length = n → names.Nodup → (∀ x ∈ names, x ∉ avoid) →
        ScopedStep S m R (S.opening names a) p (S.opening names b)) →
      ScopedStep S m R (.node tag xs) (.port i :: p) (.node tag (xs.set i (.node btag [b])))
  | consume {tag : List Bool} {xs : List Tree} {i : Nat} {a b : Tree} {p : Address} :
      S.carrier tag = true → m.element tag xs i = true → xs[i]? = some a →
      ScopedStep S m R a p b →
      ScopedStep S m R (.node tag xs) (.consume i :: p) (.node tag (xs.set i b))
  | keep {tag : List Bool} {xs : List Tree} {i : Nat} {a b : Tree} {p : Address} :
      S.set tag = true → m.element tag xs i = true → xs[i]? = some a →
      ScopedStep S m R a p b →
      ScopedStep S m R (.node tag xs) (.keep i :: p) (.node tag (b :: xs))
  | group {tag : List Bool} {xs : List Tree} {unit : Option Tree} {codes : List Take} {b : Tree} :
      S.carrier tag = true → S.ordered tag = false → m.group tag xs = some unit →
      Cut (S.set tag) codes xs.length → R (S.pack tag unit (partOf codes xs)) b →
      ScopedStep S m R (.node tag xs) [.group codes] (.node tag (S.merge tag unit b ++ restOf codes xs))
  | segment {tag : List Bool} {xs : List Tree} {unit : Option Tree} {start len : Nat} {b : Tree} :
      S.carrier tag = true → S.ordered tag = true → m.group tag xs = some unit →
      Segment start len xs.length → R (S.pack tag unit ((xs.drop start).take len)) b →
      ScopedStep S m R (.node tag xs) [.segment start len]
        (.node tag (xs.take start ++ S.merge tag unit b ++ xs.drop (start + len)))

/-- Every move one permission allows, another allows. -/
structure Permission.Sub (m m' : Permission) : Prop where
  argument : ∀ tag xs i, m.argument tag xs i = true → m'.argument tag xs i = true
  port : ∀ tag xs i, m.port tag xs i = true → m'.port tag xs i = true
  element : ∀ tag xs i, m.element tag xs i = true → m'.element tag xs i = true
  group : ∀ tag xs unit, m.group tag xs = some unit → m'.group tag xs = some unit

/-- **The scoped step is monotone** in the permission and in the contraction. -/
theorem ScopedStep.mono {S : Scopes} {m m' : Permission} {R R' : Tree → Tree → Prop}
    (sub : m.Sub m') (redex : ∀ a b, R a b → R' a b) {t : Tree} {p : Address} {z : Tree}
    (step : ScopedStep S m R t p z) : ScopedStep S m' R' t p z := by
  induction step with
  | root contracts => exact .root (redex _ _ contracts)
  | argument app allowed get _ ih => exact .argument app (sub.argument _ _ _ allowed) get ih
  | port avoid app allowed get binder _ ih =>
      exact .port avoid app (sub.port _ _ _ allowed) get binder ih
  | consume carrier allowed get _ ih => exact .consume carrier (sub.element _ _ _ allowed) get ih
  | keep set allowed get _ ih => exact .keep set (sub.element _ _ _ allowed) get ih
  | group carrier unordered allowed cut contracts =>
      exact .group carrier unordered (sub.group _ _ _ allowed) cut (redex _ _ contracts)
  | segment carrier ordered allowed segment contracts =>
      exact .segment carrier ordered (sub.group _ _ _ allowed) segment (redex _ _ contracts)

/-! ## Axiom audit -/

#print axioms ScopedStep.mono

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
