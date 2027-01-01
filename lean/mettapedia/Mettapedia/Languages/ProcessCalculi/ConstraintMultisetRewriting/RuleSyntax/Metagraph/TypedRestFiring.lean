module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TypedMemberPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRestReadback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleRouteAdmission

/-! # Reading a scoped collection and publishing its instantiation elsewhere
Both sites come from the language's typed occurrence generator. Capture and
use are checked against the same dependency sorts, but in their own binder
contexts. The selected source is read, not consumed. Only the target path
is replaced, subject to the store's independent write grant. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TypedRestFiring
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.WellSorted Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt plug)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions Publication RuleDomains

structure Host where
  bound : List TypeExpr
  sort : TypeExpr
  term : Pattern
  deriving DecidableEq

def arguments (lang : LanguageDef.Source) (free : FreeTypeContext) (bound deps : List TypeExpr) :=
  RuleRouteAdmission.checkBoth (fun ty p => isObjectPattern p && checkHasType lang free bound p ty) deps

theorem arguments_exact (lang : LanguageDef.Source) (free : FreeTypeContext) (bound deps : List TypeExpr) (ps : List Pattern) :
    arguments lang free bound deps ps = true ↔
      List.Forall₂ (fun ty p => isObjectPattern p = true ∧ HasType lang free bound p ty) deps ps := by
  apply RuleRouteAdmission.both_exact
  intro ty p
  simp only [Bool.and_eq_true]
  exact ⟨fun ⟨o,h⟩ => ⟨o,checkHasType_sound h⟩,fun ⟨o,h⟩ => ⟨o,checkHasType_complete_of_object h o⟩⟩

def prepare (lang : LanguageDef.Source) (free : FreeTypeContext) (deps : List TypeExpr)
    (capture use_ : List Pattern) (kind : CollType) (src dst : SiteData) : Option Pattern := do
  if !arguments lang free src.focusBound deps capture || !arguments lang free dst.focusBound deps use_ then none else
    let value ← ScopedRestReadback.transfer src.focusBound.length dst.focusBound.length capture use_ kind src.focus
    if TypedMemberPublication.allowed lang free dst value then some value else none

structure Candidate where
  src : SiteData
  dst : SiteData
  value : Pattern
  deriving DecidableEq

def discover (lang : LanguageDef.Source) (free : FreeTypeContext) (perm : OperationalPermissions)
    (src dst : Host) (deps : List TypeExpr) (capture use_ : List Pattern) (kind : CollType) : List Candidate :=
  (generate lang free perm src.bound src.sort src.term).flatMap fun a =>
    (generate lang free perm dst.bound dst.sort dst.term).filterMap fun b =>
      (prepare lang free deps capture use_ kind a b).map (fun v => ⟨a,b,v⟩)

theorem discover_exact (lang : LanguageDef.Source) (free : FreeTypeContext) (perm : OperationalPermissions)
    (src dst : Host) (deps : List TypeExpr) (capture use_ : List Pattern) (kind : CollType) (a b : SiteData) (v : Pattern) :
    ⟨a,b,v⟩ ∈ discover lang free perm src dst deps capture use_ kind ↔
      Licensed lang free perm src.bound src.sort src.term a ∧ Licensed lang free perm dst.bound dst.sort dst.term b ∧
        prepare lang free deps capture use_ kind a b = some v := by
  constructor
  · intro h
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,ins⟩ := List.mem_filterMap.mp hm
    obtain ⟨z,hz,e⟩ := Option.map_eq_some_iff.mp ins
    cases e
    exact ⟨(generate_spec ..).mp hs,(generate_spec ..).mp ht,hz⟩
  · rintro ⟨hs,ht,hit⟩
    exact List.mem_flatMap.mpr ⟨a,(generate_spec ..).mpr hs,List.mem_filterMap.mpr
      ⟨b,(generate_spec ..).mpr ht,by simp [hit]⟩⟩

theorem prepare_exact (lang : LanguageDef.Source) (free : FreeTypeContext) (deps : List TypeExpr)
    (cs us : List Pattern) (kind : CollType) (a b : SiteData) (v : Pattern) :
    prepare lang free deps cs us kind a b = some v ↔
      arguments lang free a.focusBound deps cs = true ∧ arguments lang free b.focusBound deps us = true ∧
        ScopedRestReadback.transfer a.focusBound.length b.focusBound.length cs us kind a.focus = some v ∧
        TypedMemberPublication.allowed lang free b v = true := by
  cases hs : arguments lang free a.focusBound deps cs <;> cases ht : arguments lang free b.focusBound deps us <;>
    simp [prepare,hs,ht]
  cases h : ScopedRestReadback.transfer a.focusBound.length b.focusBound.length cs us kind a.focus with
  | none => simp
  | some z =>
    simp only [Option.bind_some,Option.some.injEq]
    by_cases hz : TypedMemberPublication.allowed lang free b z = true
    · simp [hz]; intro eq; exact eq ▸ hz
    · simp [hz]; intro eq; exact eq ▸ Bool.eq_false_iff.mpr hz

/-- The selected transfer is one addressed read/take/make, not two
successive public operations. A distinct store occurrence suffices for
separation even when both sites have the same term and binder depth. -/
theorem publish {lang : LanguageDef.Source} {free : FreeTypeContext} {perm : OperationalPermissions}
    {src dst : Host} {deps : List TypeExpr} {cs us : List Pattern} {kind : CollType} {a b : SiteData} {v : Pattern}
    (picked : Candidate.mk a b v ∈ discover lang free perm src dst deps cs us kind)
    {O : Type} [DecidableEq O] (s : Store O) (f t : O) (live₁ : f ∈ s.live) (live₂ : t ∈ s.live)
    (input : s.label f = wire src.term) (target : s.label t = wire dst.term)
    (k : EquationStore Tree) (valid : ClosedValues.ground.Models (a := ()) (b := ()) () k) (auth : Write O → Bool) :
    HasType lang free dst.bound (b.context.fill v) dst.sort ∧ ∃ p q,
      CollectionWire.resolve src.term a.address = some p ∧ CollectionWire.resolve dst.term b.address = some q ∧
      ((f,p) ≠ (t,q) → auth (.put (t,q) (wire v)) = true →
        Fires (E := CollectionPublication.E) (.parts anywhere (ScopedTransferFiring.code (wire a.focus) (wire b.focus) (wire v)))
          ClosedValues.ground ⟨(),k,s.live,s.label⟩
          ⟨(),k++[(wire b.focus,wire b.focus),(wire a.focus,wire a.focus)],s.live,Function.update s.label t (wire (b.context.fill v))⟩ auth) := by
  obtain ⟨la,lb,checked⟩ := (discover_exact ..).mp picked
  have allowed := ((prepare_exact ..).mp checked).2.2.2
  simp only [TypedMemberPublication.allowed,Bool.and_eq_true] at allowed
  have sa : subtermAt src.term a.address = some a.focus := by
    rw [la.address_eq,← la.source_eq]; exact TypedMemberPublication.zipper_reads ..
  have sb : subtermAt dst.term b.address = some b.focus := by
    rw [lb.address_eq,← lb.source_eq]; exact TypedMemberPublication.zipper_reads ..
  have put : plug dst.term b.address v = some (b.context.fill v) := by
    rw [lb.address_eq,← lb.source_eq]; exact TypedMemberPublication.zipper_writes ..
  obtain ⟨p,hp,rp⟩ := CollectionWire.read_exact sa
  obtain ⟨q,hq,rq⟩ := CollectionWire.read_exact sb
  refine ⟨lb.replace_checked v allowed.2 (checkHasType_sound allowed.1.2),p,q,hp,hq,fun apart grant => ?_⟩
  apply ScopedTransferFiring.publish s (f,p) (t,q) _ _ _ _ anywhere k auth valid live₁ live₂ apart _ _ _ grant
  · simpa only [anywhere_exact,input] using rp
  · simpa only [anywhere_exact,target] using rq
  · change Edit (s.label t) _ _ _; rw [target]; exact CollectionWire.put_exact b.address v hq put

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TypedRestFiring
