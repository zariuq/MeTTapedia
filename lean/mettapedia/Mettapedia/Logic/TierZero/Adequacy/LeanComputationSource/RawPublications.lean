module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedArticleAgreement

/-!
# Static conditions on the source and reference names

The reference library reserves the names of all records emitted
by a publication, while the article reserves one external address.
Collecting the records ahead of time suffices to check their
vacancies at every prefix. An unpublished request for an ordinary
constant does not reserve a name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open PublicationOrder (Vacant)
open LeanDeclarations.Revised (records)
open IndependentFamilies (Sequence)
open MixedArticleAgreement (Action publications questions Question)
open ThreeFamilies (Symbol)
open StandardDirectory (Matches)
open DeclarationOrder (Library)
open Articles (Policy)
open LibraryRenaming (Scoped)

namespace RawPublications

variable {N : Type} {t : Theory} {e : Event} {es : List Event} {α : AxiomPolicy}
    {f : Symbol → N} {old : Library N} {i : N} {S : Files.Says N} {p : Policy}

def Reserved (f : Symbol → N) (t : Theory) (i : N) (S : Files.Says N) (e : Event) :=
  ∀ slot ∈ [StandardDirectory.equality f,StandardDirectory.equivalence f,
    StandardDirectory.existence f,StandardDirectory.quotient f],
      PublicationSlots.Paired slot t i S e

theorem Reserved.at_step [DecidableEq N] (ok : Reserved f t i S e)
    (scope : Scoped p (old.map Prod.fst) S) : Matches f old t i S e := by
  have quot := ok (StandardDirectory.quotient f) (by exact .tail _ (.tail _ (.tail _ List.mem_cons_self)))
  refine ⟨ok _ List.mem_cons_self,ok _ (.tail _ List.mem_cons_self),
    ok _ (.tail _ (.tail _ List.mem_cons_self)),quot,?_⟩
  intro hit
  rcases quot with ⟨_,rfl,_⟩ | ⟨apart,_⟩
  · exact (StandardDirectory.quotient_scope p).mp scope
  · exact (apart hit).elim

def Space (t : Theory) (es : List Event) :=
  (IndependentFamilies.names t es).Nodup ∧ ∀ e ∈ es, Vacant t e

theorem Space.first (free : Space t (e::es)) : Vacant t e ∧ ((records t e).map ConstInfo.name).Nodup := by
  obtain ⟨distinct,each⟩ := free
  rw [IndependentFamilies.cons,List.nodup_append] at distinct
  exact ⟨each e List.mem_cons_self,distinct.1⟩

theorem Space.next (free : Space t (e::es)) : Space (e.commit t) es := by
  constructor
  · have distinct := free.1
    rw [IndependentFamilies.cons,List.nodup_append] at distinct
    unfold IndependentFamilies.names
    rw [funext (PublicationSlots.records_at t e)]
    exact distinct.2.1
  · intro other later
    exact IndependentFamilies.unoccupied (IndependentFamilies.apart free.1 later) (free.2 _ (.tail _ later))

theorem Space.start : Space .empty es ↔ (IndependentFamilies.names .empty es).Nodup :=
  ⟨And.left,fun distinct => ⟨distinct,fun _ _ => ⟨fun _ _ => rfl,fun _ => rfl⟩⟩⟩

def MayAsk (t : Theory) (e : Event) := (∃ ci, e = .constant ci) ∨ Vacant t e

theorem MayAsk.other (ok : MayAsk t e) (different : ∀ ci, e ≠ .constant ci) : Vacant t e := by
  rcases ok with ⟨ci,eq⟩ | free
  · exact (different ci eq).elim
  · exact free

theorem may_ask (ready : Question α t e) : MayAsk t e := by
  cases e with
  | constant => exact .inl ⟨_,rfl⟩
  | _ => exact .inr (PublicationOrder.vacant (p := α) ready)

def Fits (t : Theory) (xs : List Action) :=
  Space t (publications xs) ∧ ∀ q ∈ questions t xs, MayAsk q.1 q.2

theorem fits {xs : List Action} (valid : t.Valid)
    (published : Sequence α t (publications xs))
    (asked : ∀ q ∈ questions t xs, Question α q.1 q.2) : Fits t xs :=
  ⟨published.distinct valid,fun q h => may_ask (asked q h)⟩

end RawPublications
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
