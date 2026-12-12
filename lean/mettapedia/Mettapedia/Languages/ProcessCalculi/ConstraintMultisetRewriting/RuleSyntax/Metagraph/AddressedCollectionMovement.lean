module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PairPublication

/-!
# An addressed mixed-collection move issues one standard firing

Local collection laws choose the source member and resulting two
values. Their ports use the same path resolution as a single
collection edit. A selected plan is a pair of existing replacements,
not two separately visible store operations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement.Addressing

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.RedexPosition (Position)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open CollectionRoutes (Selector)
open Publication RulePositions RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues
open CollectionMovement

def program (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : Placement) : Rules Unit :=
  {clauses := { c | ∃ (source target : Pattern) (m : Move),
    m ∈ moves carry grant source target choose where_ ∧
    c = PairPublication.clause (wire source) (wire target) (wire m.remaining) (wire m.destination) }}

variable {O : Type} [DecidableEq O]

/-- An admitted part of the reached store, in the chosen policy. -/
structure Site (mode : Policy) (s : Store O) (p : Pattern) where
  address : Address O
  live : address.1 ∈ s.live
  read : probe mode (s.label address.1) address.2 = some (wire p)

omit [DecidableEq O] in
/-- Resolve the existing collection routes rather than inventing a
second notion of nested world location. The anywhere instance is not
a grant; a different policy can withhold access to the same part. -/
theorem resolve_site (s : Store O) (o : O) (live : o ∈ s.live)
    {host p : Pattern} {keys : List Selector} {route : Position}
    (root : s.label o = wire host) (chosen : CollectionRoutes.Selects host keys route p) :
    ∃ site : Site anywhere s p,
      site.address.1 = o ∧ CollectionWire.resolve host route = some site.address.2 := by
  obtain ⟨path,found,read⟩ := CollectionWire.read_exact (CollectionRoutes.selects_reads chosen)
  exact ⟨⟨(o,path),live,(anywhere_exact ..).trans (root ▸ read)⟩,rfl,found⟩

theorem in_program {carry : Pattern → Option Pattern} {grant : Pattern → Pattern → Pattern → Pattern → Bool}
    {source target : Pattern} {choose : Selector} {where_ : Placement} {m : Move}
    (allowed : m ∈ moves carry grant source target choose where_) :
    PairPublication.clause (wire source) (wire target) (wire m.remaining) (wire m.destination) ∈
      (program carry grant choose where_).clauses :=
  ⟨_,_,_,allowed,rfl⟩

def stagedMove {carry : Pattern → Option Pattern} {grant : Pattern → Pattern → Pattern → Pattern → Bool}
    {source target : Pattern} {choose : Selector} {where_ : Placement} {m : Move} {mode : Policy} {s : Store O}
    (allowed : m ∈ moves carry grant source target choose where_)
    (left : Site mode s source) (right : Site mode s target)
    (apart : separated left.address right.address = true) :
    Prepared ground (program carry grant choose where_) O () :=
  PairPublication.prepared left.address right.address (wire source) (wire target)
    (wire m.remaining) (wire m.destination) apart (in_program allowed)

theorem publish {carry : Pattern → Option Pattern} {grant : Pattern → Pattern → Pattern → Pattern → Bool}
    {source target : Pattern} {choose : Selector} {where_ : Placement} {m : Move} {mode : Policy} {s t : Store O}
    (allowed : m ∈ moves carry grant source target choose where_)
    (left : Site mode s source) (right : Site mode s target) (apart : separated left.address right.address = true)
    (k : EquationStore Tree) (valid : ground.Models (a:=()) (b:=()) () k) (can : Write O → Bool)
    (writes : Batch can s [.put left.address (wire m.remaining),.put right.address (wire m.destination)] t) :
    Fires (E:=PairPublication.E) (.parts mode (program carry grant choose where_)) ground
      (state () k s) (state () (k++[(wire source,wire source),(wire target,wire target)]) t) can :=
  PairPublication.issue mode k s t left.address right.address (wire source) (wire target)
    (wire m.remaining) (wire m.destination) apart (in_program allowed) valid left.live right.live left.read right.read can writes

/-- This particular move cannot publish just the source change if
the reached writer denies the destination. -/
theorem denied_destination {s t : Store O} {can : Write O → Bool} {left right : Address O} {u v : Tree}
    (denied : can (.put right v) = false) : ¬ Batch can s [.put left u,.put right v] t := by
  intro published
  cases published with
  | cons _ _ remaining =>
    cases remaining with
    | cons allow _ _ =>
      rw [denied] at allow
      contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement.Addressing
