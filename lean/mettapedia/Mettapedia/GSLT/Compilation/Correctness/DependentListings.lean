module

public import Mettapedia.GSLT.Compilation.Correctness.DependentSupport
public import Mettapedia.GSLT.Compilation.Hosting.Premises.MoveEnumeration
public import Mettapedia.GSLT.Core.ObservationEnumeration

/-!
# Listing dependent sequents and their finite evidence

A request fixes an object scope, its context and local hypotheses.
Each argument is generated at the selected declaration's arity.
A candidate rule supplies an assignment in that same scope. The
resulting list of obligations determines how many proofs to read and
which telescope each of them must use.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Listing

open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration
  renaming terms → scopedTerms, contexts → scopedContexts
open IndexedOperational.OperationalColimits (Test)
open Hosting.Premises.ReturnReplay (histories)
open Public (View Role)

def terms : ∀ n, Enumeration (Term n) := scopedTerms heads
def contexts : ∀ n, Enumeration (Context n) := scopedContexts heads

def assignments (k n : Nat) : Enumeration (Assignment k n) :=
  Enumeration.finite (B := fun _ : Fin k => Term n) (fun _ => terms n)

def calls (ds : Signature) (n : Nat) : Enumeration (Call ds n) :=
  let fields := fun i : Fin ds.length => assignments (ds.get i).count n
  ((Enumeration.encodable (Fin ds.length)).sigma fields).image
    (fun p => ⟨p.1,p.2⟩) (fun q => ⟨⟨q.index,q.values⟩,rfl⟩)

def requests (ds : Signature) : Enumeration (Request ds) :=
  let fields := fun n => (contexts n).product ((calls ds n).lists.product (calls ds n))
  ((Enumeration.encodable Nat).sigma fields).image
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩)
    (fun r => ⟨⟨r.depth,r.context,r.assumptions,r.goal⟩,rfl⟩)

variable (L : Language)

abbrev RuleAt (n : Nat) := Σ i : Index L, Assignment (atIndex L i).size n

def rulesAt (n : Nat) : Enumeration (RuleAt L n) :=
  (Enumeration.encodable (Index L)).sigma fun i => assignments (atIndex L i).size n

abbrev Choice (n : Nat) := Σ hs : List (Call L.judgments n), Fin hs.length ⊕ RuleAt L n

def alternatives (n : Nat) : Enumeration (Choice L n) :=
  (calls L.judgments n).lists.sigma fun hs =>
    (Enumeration.encodable (Fin hs.length)).sum (rulesAt L n)

def cite : (Σ n, Context n × Choice L n) → Citation L
  | ⟨_,Γ,hs,.inl pos⟩ => .hypothesis Γ hs pos
  | ⟨_,Γ,hs,.inr ⟨i,args⟩⟩ => .rule i Γ hs args

def citations : Enumeration (Citation L) :=
  let options := fun n => (contexts n).product (alternatives L n)
  ((Enumeration.encodable Nat).sigma options).image (cite L) (by
    intro x
    cases x with
    | hypothesis Γ hs i => exact ⟨⟨_,Γ,hs,.inl i⟩,rfl⟩
    | rule i Γ hs σ => exact ⟨⟨_,Γ,hs,.inr ⟨i,σ⟩⟩,rfl⟩)

def tickets : Enumeration (Ticket L) :=
  let checks := fun c => receipts (activate L c).obligations.checks
  ((citations L).sigma checks).image (fun p => ⟨p.1,p.2⟩) (fun t => ⟨⟨t.citation,t.evidence⟩,rfl⟩)

def records : Enumeration (Record L) :=
  histories (requests L.judgments) (Enumeration.encodable Unit) (tickets L)

def openProofs (hs : List (Request L.judgments)) : Enumeration (Public.Witness L hs) :=
  (receipts (Public.requirements L hs)).product (records L)

theorem open_iff (hs : List (Request L.judgments)) (q : Request L.judgments) :
    (∃ n, ((openProofs L hs).atRank n).any (Public.relativeCheck L hs q)) ↔
      Formed L ∧ (∀ j ∈ hs, Valid L.entry j.guards) ∧ OpenProof L (· ∈ hs) q :=
  ((openProofs L hs).search_iff _).trans (Public.relativeCheck_iff L hs q)

variable {n : Nat} (A : View n)

def endpoints : Enumeration (View.Endpoint n) := (terms n).product (judgments n)

def derivations (k : Role) : Enumeration (A.Evidence k) :=
  (Enumeration.encodable (A.At k)).product ((receipts A.L.declarations).product (records A.L))

def submissions (q : Test) : Enumeration (A.Submission q) :=
  (judgments n).product ((judgments n).product (IndexedOperational.Generated.receipts
    endpoints (derivations A .equation) (derivations A .reduction) q))

theorem observation_iff (q : Test) (x y : Term n) :
    (∃ i, ((submissions A q).atRank i).any (A.inspect q x y)) ↔
      ∃ a b : A.State, a.val = x ∧ b.val = y ∧
        q.holds ((Public.original n).obj A).theory a b :=
  ((submissions A q).search_iff _).trans (A.inspect_iff q x y)

#print axioms receipts
#print axioms open_iff
#print axioms observation_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Listing
