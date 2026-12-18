module

public import Mettapedia.GSLT.Compilation.Correctness.DependentListings
public import Mettapedia.GSLT.Compilation.Correctness.MixedPresented

/-!
# Executable search through growing dependent presentations

A finite request can combine an equality between two signature
interpretations, judgments under local assumptions, and computations.
Every occurrence coming from one origin follows the same word of
indexing arrows. All comparisons use the translated templates and
the explicit supports of the name functions.

At each candidate receiving object the requests determine their own
scopes, signatures and evidence types. The search reads the actual
indexed proofs there. Its positive answers coincide with truth in
the filtered realization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.Probe

open _root_.CategoryTheory
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open ChannelMap (Support)
open Mixed (holds localAt atSource after position moveFact)

variable {n : Nat} {S : Type} {F : S → View n} {A : View n}
  (r : ∀ i, F i ⟶ A) (names : ∀ i, Support (r i))

structure Question (F : S → View n) where
  ask : Probe F
  tables : Tables ask

def codes : (q : Probe F) → Enumeration (Code r q)
  | .compare .. => Enumeration.encodable Unit
  | .prove hs _ => Listing.openProofs A.L ((hs.map (moveFact (D := facts n) r)).map Subtype.val)
  | .observe t .. => Listing.submissions A t

variable {m : Nat} (qs : Fin m → Question F)

abbrev Evidence := ∀ i, Code r (qs i).ask

def enumeration : Enumeration (Evidence r qs) :=
  Enumeration.finite (B := fun i => Code r (qs i).ask) (fun i => codes r (qs i).ask)

def accepted (data : Evidence r qs) :=
  (List.finRange m).all fun i => check r names (qs i).ask (qs i).tables (data i)

theorem accepted_iff : (∃ data, accepted r names qs data) ↔ ∀ i, localAt r (qs i).ask := by
  simp only [accepted,List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨data,yes⟩ i
    exact (check_iff r names (qs i).ask (qs i).tables).mp ⟨_,yes i⟩
  · intro yes
    choose data ok using fun i => (check_iff r names (qs i).ask (qs i).tables).mpr (yes i)
    exact ⟨data,ok⟩

def trial (rank : Nat) := ((enumeration r qs).atRank rank).any (accepted r names qs)

theorem trial_iff : (∃ rank, trial r names qs rank) ↔ ∀ i, localAt r (qs i).ask :=
  ((enumeration r qs).search_iff _).trans (accepted_iff r names qs)

variable {J : Type} [SmallCategory J] [DecidableEq J]
  (P : PresentedRoutes.Presentation J) (G : J ⥤ View n)

abbrev Supports (G : J ⥤ View n) := ∀ {i j}, (a : i ⟶ j) → Support (G.map a)

variable (support : Supports G) (sites : List J) (ne : sites ≠ []) (links : List Nat)
  (requests : Fin m → Question (atSource G sites.toFinset))

def attempt (k : J) (legs : ∀ i ∈ sites.toFinset, i ⟶ k) : Nat → Bool :=
  trial (after G k legs) (fun i => support (legs _ i.property)) requests

def search : Nat → Bool :=
  P.search sites ne links (attempt G support sites requests)

theorem search_iff (free : P.Free) (certs : P.Supported) (respects : P.Respects G)
    (inside : P.Inside sites.toFinset links) :
    (∃ rank, search P G support sites ne links requests rank) ↔
      ∀ i, holds (P.diagram free certs G respects) (position P sites.toFinset) (requests i).ask :=
  Mixed.discover_iff P free certs G respects sites ne links inside (fun i => (requests i).ask)
    (attempt G support sites requests) (fun k legs =>
      trial_iff (after G k legs) (fun i => support (legs _ i.property)) requests)

#print axioms trial_iff
#print axioms search_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.Probe
