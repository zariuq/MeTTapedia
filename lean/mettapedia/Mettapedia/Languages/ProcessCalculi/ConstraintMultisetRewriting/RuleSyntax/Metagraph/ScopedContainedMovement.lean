module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedCollectionMovement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionPruning

@[expose] public section

/-!
# Bindings for movement across a contained collection boundary

The existing typed occurrence judgement supplies the nested scope.
The existing capture/use operation transports the selected member.
Neither is inferred from a raw child number or passed around as the
authority to publish the enclosing replacement.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt plug)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
open CollectionRoutes (Selector)
open CollectionMovement (MemberId)
open CollectionGradeGeometry (memberAt)
open ContextualMemberTransfer (Transport delivered_scoped)
open ScopedCollectionMovement (Port transferAt)
open ContainedCollectionMovement (Entry Departure enter exit enter_exact exit_exact)

/-- The nested occurrence is checked inside the selected member using
the enclosing collection's actual binding context. A set's logical
receiver is its canonical class, as in `memberAt`. -/
structure Nested (lang : LanguageDef.Source) (free : FreeTypeContext)
    (perm : OperationalPermissions) (parent : SiteData) where
  key : MemberId
  owner : Pattern
  ownerSort : TypeExpr
  memberRead : memberAt parent.focus key = some owner
  point : SiteData
  licensed : Licensed lang free perm parent.focusBound ownerSort owner point

variable {lang : LanguageDef.Source} {free : FreeTypeContext}
  {perm : OperationalPermissions} {parent : SiteData}

theorem Nested.read (site : Nested lang free perm parent) :
    subtermAt site.owner site.point.address = some site.point.focus := by
  rw [site.licensed.address_eq, ← site.licensed.source_eq]
  exact TypedMemberPublication.zipper_reads ..

def arguments (lang : LanguageDef.Source) (free : FreeTypeContext) (tr : Transport)
    (source target : SiteData) : Bool :=
  TypedRestFiring.arguments lang free source.focusBound tr.dependencies tr.capture &&
    TypedRestFiring.arguments lang free target.focusBound tr.dependencies tr.actual

def arrivals (site : Nested lang free perm parent) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : CollectionMovement.Placement) : List Entry :=
  if arguments lang free tr parent site.point then
    (enter (transferAt tr parent site.point) grant choose where_
      site.key site.point.address parent.focus).filter fun e =>
      TypedMemberPublication.allowed lang free site.point e.move.destination &&
        TypedMemberPublication.allowed lang free parent e.next
  else []

def departures (site : Nested lang free perm parent) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : CollectionMovement.Placement) : List Departure :=
  if arguments lang free tr site.point parent then
    (exit (transferAt tr site.point parent) grant choose where_
      site.key site.point.address parent.focus).filter fun e =>
      TypedMemberPublication.allowed lang free parent e.next
  else []

/-- The scope checked for delivery belongs to the actual receiver.
The staged take does not rebind the surviving member at its new slot. -/
theorem arrival_checked (site : Nested lang free perm parent) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) {e : Entry}
    (chosen : e ∈ arrivals site tr grant choose where_) :
    e ∈ enter (transferAt tr parent site.point) grant choose where_
      site.key site.point.address parent.focus ∧
    e.oldDestination = site.point.focus ∧
    memberAt e.move.remaining (CollectionGradeGeometry.afterTake e.move.origin site.key) =
      some site.owner ∧
    e.move.delivered.isWellScopedAt site.point.focusBound.length = true ∧
    TypedMemberPublication.allowed lang free site.point e.move.destination = true ∧
    TypedMemberPublication.allowed lang free parent e.next = true := by
  unfold arrivals at chosen
  split at chosen
  · obtain ⟨entered,checked⟩ := List.mem_filter.mp chosen
    simp only [Bool.and_eq_true] at checked
    obtain ⟨original,read,moved,_,_⟩ := (enter_exact ..).mp entered
    have same := Option.some.inj (original.symm.trans site.memberRead)
    have focus : e.oldDestination = site.point.focus := by
      rw [same,site.read] at read
      exact (Option.some.inj read).symm
    have survives := ContainedCollectionMovement.receiver_survives _ _ _ _ _ _ _ _ entered
    have carried := ((CollectionMovement.moves_exact ..).mp moved).2.1
    exact ⟨entered,focus,survives.trans (congrArg some same),
      delivered_scoped tr _ _ _ _ carried,checked.1,checked.2⟩
  · contradiction

/-- The shortened source already fits its licensed port: it lost
members but acquired none. The outer insertion still needs its check. -/
theorem departure_checked (site : Nested lang free perm parent) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) {e : Departure}
    (chosen : e ∈ departures site tr grant choose where_) :
    e ∈ exit (transferAt tr site.point parent) grant choose where_
      site.key site.point.address parent.focus ∧
    e.source = site.point.focus ∧
    e.carried.isWellScopedAt parent.focusBound.length = true ∧
    TypedMemberPublication.allowed lang free site.point e.pick.remaining = true ∧
    TypedMemberPublication.allowed lang free parent e.next = true := by
  unfold departures at chosen
  split at chosen
  · obtain ⟨exited,checked⟩ := List.mem_filter.mp chosen
    obtain ⟨original,read,pick,carried,_,_,_⟩ := (exit_exact ..).mp exited
    have same := Option.some.inj (original.symm.trans site.memberRead)
    have focus : e.source = site.point.focus := by
      rw [same,site.read] at read
      exact (Option.some.inj read).symm
    rw [focus] at pick
    exact ⟨exited,focus,delivered_scoped tr _ _ _ _ carried,
      ScopedCollectionPruning.source_replacement_admitted site.licensed pick,checked⟩
  · contradiction

variable {O : Type} [DecidableEq O] {s : Store O}

/-- The typed lenses and the raw publisher describe the same enclosing
replacement. Physical authorization is still checked at publication. -/
private theorem publish_checked (outer : Port lang free perm s) (rule : Pattern → List Pattern)
    (next : Pattern) (choice : next ∈ rule outer.point.focus)
    (sorted : TypedMemberPublication.allowed lang free outer.point next = true)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (can : Write O → Bool) (authority : can (.put outer.address (wire next)) = true) :
    HasType lang free outer.host.bound (outer.point.context.fill next) outer.host.sort ∧
    Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program rule)) ground
      ⟨(),k,s.live,s.label⟩
      ⟨(),k++[(wire outer.point.focus,wire outer.point.focus)],s.live,
        Function.update s.label outer.root (wire (outer.point.context.fill next))⟩ can := by
  have rebuild : plug outer.host.term outer.point.address next = some (outer.point.context.fill next) := by
    rw [outer.licensed.address_eq,← outer.licensed.source_eq]
    exact TypedMemberPublication.zipper_writes ..
  have physical : Edit (s.label outer.root) outer.path (wire next) (wire (outer.point.context.fill next)) :=
    outer.reached ▸ CollectionWire.put_exact outer.point.address next outer.layout rebuild
  exact ⟨outer.filled_type next sorted,
    CollectionPublication.putLiteral s k can anywhere (CollectionPublication.program rule)
      (wire outer.point.focus) (wire next) ⟨_,_,choice,rfl⟩ outer.address _ valid outer.live
      outer.site.read physical authority⟩

theorem publish_arrival (outer : Port lang free perm s) (site : Nested lang free perm outer.point)
    (tr : Transport) (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) {e : Entry} (chosen : e ∈ arrivals site tr grant choose where_)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (can : Write O → Bool) (authority : can (.put outer.address (wire e.next)) = true) :
    HasType lang free outer.host.bound (outer.point.context.fill e.next) outer.host.sort ∧
    Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program
      (ContainedCollectionMovement.localRule (transferAt tr outer.point site.point)
        grant choose where_ site.key site.point.address))) ground
      ⟨(),k,s.live,s.label⟩
      ⟨(),k++[(wire outer.point.focus,wire outer.point.focus)],s.live,
        Function.update s.label outer.root (wire (outer.point.context.fill e.next))⟩ can := by
  have checked := arrival_checked site tr grant choose where_ chosen
  exact publish_checked outer _ e.next (List.mem_map_of_mem checked.1) checked.2.2.2.2.2 k valid can authority

theorem publish_departure (outer : Port lang free perm s) (site : Nested lang free perm outer.point)
    (tr : Transport) (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) {e : Departure} (chosen : e ∈ departures site tr grant choose where_)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (can : Write O → Bool) (authority : can (.put outer.address (wire e.next)) = true) :
    HasType lang free outer.host.bound (outer.point.context.fill e.next) outer.host.sort ∧
    Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program
      (ContainedCollectionMovement.exitRule (transferAt tr site.point outer.point)
        grant choose where_ site.key site.point.address))) ground
      ⟨(),k,s.live,s.label⟩
      ⟨(),k++[(wire outer.point.focus,wire outer.point.focus)],s.live,
        Function.update s.label outer.root (wire (outer.point.context.fill e.next))⟩ can := by
  have checked := departure_checked site tr grant choose where_ chosen
  exact publish_checked outer _ e.next (List.mem_map_of_mem checked.1) checked.2.2.2.2 k valid can authority

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement

end
