module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionSites

/-!
# Finding joint proofs from the declarations

The local search space consists of scopes, substitutions, displayed
operands, and receipts for the exact checks requested by the opening.
The generic joint search supplies the paths and the supporting judgments
at earlier rounds. It never uses an answer for its own justification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program

open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments
open Motion (Endpoint Sequent Scheme)
open JointDerivation (Goal System)

variable (P : Program)

open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration
open RelationReads (Use)
open JointDerivation

def scopes : Enumeration P.Caller :=
  let locals := fun n => (Listing.contexts n).product (Listing.calls P.ordinary.judgments n).lists
  ((Enumeration.encodable Nat).sigma locals).image (fun x => ⟨_,x.2.1,x.2.2⟩)
    (fun γ => ⟨⟨γ.depth,γ.context,γ.assumptions⟩,rfl⟩)

def actions (γ : P.Caller) : Enumeration (P.Action γ) :=
  let rule := (Enumeration.encodable P.Index).sigma fun i =>
    Listing.assignments (P.schemes.get i).size γ.depth
  (Enumeration.encodable (Fin γ.assumptions.length)).sum rule

def invocations : Enumeration P.Invocation :=
  (P.scopes.sigma P.actions).image (fun x => ⟨x.1,x.2⟩)
    (fun i => ⟨⟨i.scope,i.action⟩,rfl⟩)

def tickets : Enumeration P.Ticket :=
  let evidence := fun i =>
    (Listing.receipts (P.fire i).obligations.checks).product (Enumeration.encodable P.Hint).lists
  (P.invocations.sigma evidence).image (fun x => ⟨x.1,x.2.1,x.2.2⟩)
    (fun t => ⟨⟨t.invocation,t.proof,t.hints⟩,rfl⟩)

variable (host : LanguageDef.Source) (env : Engine.RelationEnv)

def offer (γ : P.Caller) (u : Use) : Option (Search.Offer (P.joint host env) γ) :=
  match found : Guards.request γ u with
  | none => none
  | some j => some ⟨u,j,found⟩

def presentation : Search.Presentation (P.joint host env) where
  instances n := (P.tickets.atRank n).toList.filterMap P.issue
  facts γ n := (Guards.uses.atRank n).toList.filterMap (P.offer host env γ)

theorem covers : Search.Covers (P.presentation host env) := by
  constructor
  · intro s
    obtain ⟨n,here⟩ := P.tickets.reaches s.toTicket
    exact ⟨n,List.mem_filterMap.mpr ⟨_,by simp [here],P.issued s⟩⟩
  · rintro γ ⟨u,j,ok⟩
    obtain ⟨n,here⟩ := Guards.uses.reaches u
    refine ⟨n,List.mem_filterMap.mpr ⟨u,by simp [here],?_⟩⟩
    change Guards.request γ u = some j at ok
    unfold offer
    split
    · rename_i h; rw [ok] at h; contradiction
    · rename_i _ h; cases Option.some.inj (ok.symm.trans h); rfl

/-- All profiles, declarations and opened rules are checked, including
the ones absent from the returned computation. -/
def declarations : List Check :=
  (program P.ordinary.entry).profiles.map (fun p => .scope (.snoc .nil p.2.type)) ++
  P.ordinary.judgments.map (fun j => .scope j.telescope) ++ P.schemes.flatMap Scheme.formation

structure Formed : Prop where
  constants : ∀ p ∈ (program P.ordinary.entry).profiles,
    Valid P.ordinary.entry [.scope (.snoc .nil p.2.type)]
  headers : ∀ j ∈ P.ordinary.judgments, Valid P.ordinary.entry [.scope j.telescope]
  inferences : ∀ r ∈ P.schemes, Valid P.ordinary.entry r.formation

theorem declared : Valid P.ordinary.entry P.declarations ↔ P.Formed := by
  unfold declarations Valid
  simp only [List.mem_append,or_imp,forall_and,List.forall_mem_map,List.forall_mem_flatMap]
  constructor
  · rintro ⟨⟨constants,headers⟩,rules⟩
    exact ⟨fun p h => by simpa [Valid] using constants p h,
      fun j h => by simpa [Valid] using headers j h,rules⟩
  · intro h
    exact ⟨⟨fun p m => h.constants p m _ List.mem_cons_self,
      fun j m => h.headers j m _ List.mem_cons_self⟩,h.inferences⟩

def guards : P.Question → List Check
  | .claim j => j.guards
  | .equal γ .. | .contract γ .. | .step γ .. | .path γ .. =>
    .scope γ.context :: γ.assumptions.flatMap (Call.requirements γ.context)

def search (declarationRank n : Nat) (q : P.Question) : Bool :=
  let checks := P.declarations ++ P.guards q
  ((Listing.receipts checks).atRank declarationRank).any (replay P.ordinary.entry checks) &&
    Search.check (P.presentation host env) n q

theorem search_iff (q : P.Question) :
    (∃ declarationRank n, P.search host env declarationRank n q) ↔
      P.Formed ∧ Valid P.ordinary.entry (P.guards q) ∧ (P.joint host env).Valid q := by
  simp only [search,Bool.and_eq_true,exists_and_left,exists_and_right]
  rw [Enumeration.search_iff,replay_iff,Search.search_iff (P.covers host env),← P.declared]
  simp only [Valid,List.forall_mem_append,and_assoc]

theorem search_judgment (q : P.Claim) :
    (∃ h n, P.search host env h n (.claim q)) ↔ P.Formed ∧ P.Derives host env q := by
  rw [P.search_iff,← P.claim_valid]
  exact and_congr_right fun _ =>
    ⟨fun h => h.2,fun h => ⟨P.subject host env ((P.claim_valid host env q).mp h),h⟩⟩

theorem search_claim (q : P.Claim) :
    (∃ n, Search.check (P.presentation host env) n (.claim q)) ↔ P.Derives host env q :=
  (Search.search_iff (P.covers host env) _).trans (P.claim_valid host env q)

theorem search_tree (q : P.Question) :
    (∃ n, Search.check (P.presentation host env) n q) ↔
      ∃ tree, JudgmentCalls.returns (P.joint host env).layout q tree :=
  (Search.returns_iff (P.covers host env) q).symm

#print axioms covers
#print axioms declared
#print axioms search_iff
#print axioms search_judgment
#print axioms search_claim
#print axioms search_tree

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program
