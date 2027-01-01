module

public import Mettapedia.GSLT.Compilation.Correctness.JointDiscovery
public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardSource
public import Mettapedia.GSLT.Compilation.Correctness.DependentListings
public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-!
# Generating a complete call supply from dependent declarations

An inference instance is a declaration occurrence, a telescope, actual
arguments and checked formation evidence. A returned tuple supplies a
request exactly when the declared dependent judgment accepts it in the
caller's scope. Both enumerations are made from the signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

open Mettapedia.OSLF.MeTTaIL Syntax
open Computability.PrefixEnumeration (Enumeration)
open RelationReads (Use Supplied)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

variable (L : Language) (host : LanguageDef.Source) (env : Engine.RelationEnv)

def joint : JointDerivation.System (Caller L) (Request L.judgments) (Site L) (Nat ⊕ Index L) where
  language _ := host
  ambient _ := env
  requests γ u j := request γ u = some j
  origin s := s.origin
  conclusion s := s.firing.result
  premises s := s.firing.obligations.children.map .claim

/-- The extra equation and rewrite goals have no power to introduce
a dependent judgment without its declared inference or hypothesis. -/
theorem conservative (formed : Formed L) (q : Request L.judgments) :
    (joint L host env).established q ↔ Derives L q := by
  constructor
  · intro valid
    apply valid (Derives L)
    intro s children
    exact activated s.ticket.citation s.valid fun j m => children (.claim j) (List.mem_map_of_mem m)
  · intro proof D closed
    let P : Package L := ⟨host,formed,ReferenceStep.equivalentSetoid env host,env⟩
    let permit (γ : Caller L) (u : Use) := ∃ j, request γ u = some j ∧ D j
    let holds : Query L → Prop
      | .prove j => D j
      | .step γ s t => ∃ w, Supplied env (permit γ) host P.equality s w t
    have model : (rules P).Closed holds := by
      constructor
      · intro site hypotheses
        apply closed site
        intro j m
        obtain ⟨j,member,rfl⟩ := List.mem_map.mp m
        exact hypotheses (.prove j) (List.mem_map_of_mem member)
      · exact fun _ _ _ w h => ⟨w,h⟩
    exact include_proof P model proof

theorem authorization (formed : Formed L) (γ : Caller L) (u : Use) :
    (∃ h : Record L, verified γ ⟨u,h⟩) ↔
      ((joint L host env).supply (joint L host env).established γ).grant u := by
  rw [verified_iff]
  exact exists_congr fun j => and_congr Iff.rfl (conservative L host env formed j).symm

def uses : Enumeration Use :=
  let terms := (Enumeration.encodable Pattern).lists
  ((Enumeration.encodable String).product (terms.product terms)).image
    (fun p => ⟨p.1,p.2.1,p.2.2⟩) (fun u => ⟨⟨u.relation,u.request,u.result⟩,rfl⟩)

def propose (ticket : Ticket L) : Option (Site L) :=
  if ok : replay L.entry (activate L ticket.citation).obligations.checks ticket.evidence then
    some ⟨ticket,ok⟩
  else none

def offer (γ : Caller L) (u : Use) : Option (JointDerivation.Search.Offer (joint L host env) γ) :=
  match found : request γ u with
  | none => none
  | some j => some ⟨u,j,found⟩

def presentation : JointDerivation.Search.Presentation (joint L host env) where
  instances n := ((Listing.tickets L).atRank n).toList.filterMap (propose L)
  facts γ n := (uses.atRank n).toList.filterMap (offer L host env γ)

theorem covers : JointDerivation.Search.Covers (presentation L host env) := by
  constructor
  · rintro ⟨ticket,checked⟩
    obtain ⟨n,here⟩ := (Listing.tickets L).reaches ticket
    exact ⟨n, List.mem_filterMap.mpr ⟨ticket,by simp [here],by simp [propose,checked]⟩⟩
  · rintro γ ⟨u,j,ok⟩
    obtain ⟨n,here⟩ := uses.reaches u
    refine ⟨n,List.mem_filterMap.mpr ⟨u,by simp [here],?_⟩⟩
    change request γ u = some j at ok
    unfold offer
    split
    next eq => rw [ok] at eq; contradiction
    next eq => cases Option.some.inj (ok.symm.trans eq); rfl

theorem checked (formed : Formed L) (q : Request L.judgments) :
    (∃ n, JointDerivation.Search.check (presentation L host env) n (.claim q) = true) ↔ Derives L q :=
  (JointDerivation.Search.search_iff (covers L host env) _).trans (conservative L host env formed q)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards
