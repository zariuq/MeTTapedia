module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContextualMemberTransfer
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCollectionMovement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TypedRestFiring

/-!
# Moving a member across two actual binding contexts

The match takes one occurrence under its source law. The declared
capture and use arguments are checked in their respective reached
contexts, and both rewritten collections must fit their authored
ports. The two ports then publish through the ordinary pair firing.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
open RuleDomains.Interchange (state)
open CollectionRoutes (Selector)
open CollectionMovement ContextualMemberTransfer

def transferAt (tr : Transport) (source target : SiteData) : Pattern → Option Pattern :=
  carry tr source.focusBound.length target.focusBound.length

def contextualMoves (lang : LanguageDef.Source) (free : FreeTypeContext) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (source target : SiteData)
    (selector : Selector) (placement : CollectionMovement.Placement) : List Move :=
  if TypedRestFiring.arguments lang free source.focusBound tr.dependencies tr.capture &&
    TypedRestFiring.arguments lang free target.focusBound tr.dependencies tr.actual then
    moves (transferAt tr source target) grant source.focus target.focus selector placement
  else []

def proposals (lang : LanguageDef.Source) (free : FreeTypeContext) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (source target : SiteData)
    (selector : Selector) (placement : CollectionMovement.Placement) : List Move :=
  (contextualMoves lang free tr grant source target selector placement).filter fun m =>
    TypedMemberPublication.allowed lang free source m.remaining &&
    TypedMemberPublication.allowed lang free target m.destination

theorem proposals_exact (lang : LanguageDef.Source) (free : FreeTypeContext) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (source target : SiteData)
    (selector : Selector) (placement : CollectionMovement.Placement) (m : Move) :
    m ∈ proposals lang free tr grant source target selector placement ↔
      TypedRestFiring.arguments lang free source.focusBound tr.dependencies tr.capture = true ∧
      TypedRestFiring.arguments lang free target.focusBound tr.dependencies tr.actual = true ∧
      m ∈ moves (transferAt tr source target) grant source.focus target.focus selector placement ∧
      TypedMemberPublication.allowed lang free source m.remaining = true ∧
      TypedMemberPublication.allowed lang free target m.destination = true := by
  by_cases a : TypedRestFiring.arguments lang free source.focusBound tr.dependencies tr.capture = true <;>
    by_cases b : TypedRestFiring.arguments lang free target.focusBound tr.dependencies tr.actual = true <;>
    simp [proposals,contextualMoves,a,b,List.mem_filter,Bool.and_eq_true]

theorem refuses_unavailable_binding (lang : LanguageDef.Source) (free : FreeTypeContext) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (source target : SiteData)
    (selector : Selector) (placement : CollectionMovement.Placement)
    (unavailable : ∀ picked ∈ take source.focus selector, transferAt tr source target picked.value = none) :
    proposals lang free tr grant source target selector placement = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m selected
  obtain ⟨_,_,openMove,_,_⟩ := (proposals_exact ..).mp selected
  obtain ⟨picked,imported,_,_⟩ := (moves_exact ..).mp openMove
  rw [unavailable _ picked] at imported
  contradiction

variable {O : Type} [DecidableEq O] {lang : LanguageDef.Source} {free : FreeTypeContext}
  {perm : OperationalPermissions} {s : Store O}

/-- A physical address backed by a licensed occurrence of the actual
entry atom; the scope is not reconstructed from a stored integer. -/
structure Port (lang : LanguageDef.Source) (free : FreeTypeContext) (perm : OperationalPermissions) (s : Store O) where
  root : O
  host : TypedRestFiring.Host
  point : SiteData
  licensed : Licensed lang free perm host.bound host.sort host.term point
  path : Path
  layout : CollectionWire.resolve host.term point.address = some path
  live : root ∈ s.live
  reached : s.label root = wire host.term

def Port.address (p : Port lang free perm s) : Address O := (p.root,p.path)

def Port.site (p : Port lang free perm s) : CollectionMovement.Addressing.Site anywhere s p.point.focus := by
  have look : subtermAt p.host.term p.point.address = some p.point.focus := by
    rw [p.licensed.address_eq,← p.licensed.source_eq]
    exact TypedMemberPublication.zipper_reads ..
  refine ⟨p.address,p.live,?_⟩
  obtain ⟨path,layout,read⟩ := CollectionWire.read_exact look
  have hits : path = p.path := Option.some.inj (layout.symm.trans p.layout)
  simpa only [Port.address,anywhere_exact,p.reached,hits] using read

omit [DecidableEq O] in
theorem Port.filled_type (p : Port lang free perm s) (v : Pattern)
    (allowed : TypedMemberPublication.allowed lang free p.point v = true) :
    HasType lang free p.host.bound (p.point.context.fill v) p.host.sort := by
  simp only [TypedMemberPublication.allowed,Bool.and_eq_true] at allowed
  exact p.licensed.replace_checked _ allowed.2 (checkHasType_sound allowed.1.2)

def writes (left right : Port lang free perm s) (m : Move) : List (Write O) :=
  [.put left.address (wire m.remaining),.put right.address (wire m.destination)]

/-- Check the two replacements against the respective original contexts.
Then the existing batch publishes them as one firing, also when the
ports share a containing root. The grants are separate from typing. -/
theorem publish (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (selector : Selector)
    (placement : CollectionMovement.Placement)
    {m : Move} (chosen : m ∈ proposals lang free tr grant left.point right.point selector placement)
    (apart : separated left.address right.address = true)
    (k : EquationStore Tree) (valid : ground.Models (a:=()) (b:=()) () k)
    {can : Write O → Bool} {t : Store O} (committed : Batch can s (writes left right m) t) :
    HasType lang free left.host.bound (left.point.context.fill m.remaining) left.host.sort ∧
    HasType lang free right.host.bound (right.point.context.fill m.destination) right.host.sort ∧
    m.delivered.isWellScopedAt right.point.focusBound.length = true ∧
    Fires (E:=PairPublication.E) (.parts anywhere (CollectionMovement.Addressing.program
        (transferAt tr left.point right.point) grant selector placement)) ground (state () k s)
      (state () (k ++ [(wire left.point.focus,wire left.point.focus),
        (wire right.point.focus,wire right.point.focus)]) t) can := by
  obtain ⟨_,_,allowed,left_ok,right_ok⟩ := (proposals_exact ..).mp chosen
  have moved := ((moves_exact ..).mp allowed).2.1
  exact ⟨left.filled_type m.remaining left_ok,right.filled_type m.destination right_ok,
    delivered_scoped tr _ _ _ _ moved,
    CollectionMovement.Addressing.publish allowed left.site right.site apart k valid can committed⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement
