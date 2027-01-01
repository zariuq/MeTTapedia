module

public import Mettapedia.GSLT.Compilation.Reachability.Steps
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegions

/-!
# Reading a class before firing its rules

A canonical form lets two spellings share a visit. A rewrite can still
require a spelling other than the canonical one. Here are two ways to
obtain the spellings. A finite inverse may propose extra candidates, which
we check. Otherwise the same queue used for program steps can explore
individual conversions in either direction. A cut in this inner search
leaves the class open and can never justify absence of a rewrite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Relation

namespace Catalogue

variable {env : RelationEnv} {L : LanguageDef.Source} {q : EquationReading}
  {canon : Pattern → Pattern} {domain : Pattern → Bool}

/-- Keep the well-scoped members of the requested class. Candidates can
include overapproximations, even when the class is fully covered. -/
def spellings (canon : Pattern → Pattern) (i : Pattern) (r : Row Pattern) : Row Pattern :=
  { targets := r.targets.filter fun s => isStateBool s && decide (canon s = i)
    complete := r.complete }

theorem mem_spellings {i s : Pattern} {r : Row Pattern} :
    s ∈ (spellings canon i r).targets ↔ s ∈ r.targets ∧ IsState s ∧ canon s = i := by
  simp only [spellings, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨isState_of_bool, isStateBool_of_isState⟩

/-- Only the inverse of the normalizer needs coverage. The candidates
and the proof of that coverage are independent of the rewrite rules. -/
def ofCandidates (law : Canonical env L canon domain {equations := q})
    (admit : ∀ {s}, IsState s → domain s = true)
    (candidates : Pattern → Row Pattern)
    (enough : ∀ s, IsState s → (candidates (canon s)).complete = true →
      s ∈ (candidates (canon s)).targets) : Catalogue env L Pattern q where
  key := canon
  showClass i := spellings canon i (candidates i)
  same hs ht := (law.equivalent_iff (admit hs) (admit ht)).symm
  listed _ _ h := (mem_spellings.mp h).2
  covers := by
    intro i full s hs key
    change canon s = i at key
    subst i
    exact mem_spellings.mpr ⟨enough s hs full,hs,rfl⟩

/-- A row of *conversions*, separate from a row of program moves. -/
def conversions (read : Pattern → Row Pattern) (visits : Nat) (i : Pattern) : Row Pattern :=
  let work := Search.run read visits (Search.beginAt i)
  { targets := work.found, complete := work.finished }

variable {read : Pattern → Row Pattern}
  (ok : ∀ s, (read s).Valid (SymmGen (ObjectStep env L {equations := q})) s)

include ok in
theorem converted {s t : Pattern} {visits : Nat}
    (seen : t ∈ (conversions read visits s).targets) : ObjectEquivalent env L {equations := q} s t := by
  have v := Search.initial.run (start := s) ok visits
  unfold ObjectEquivalent
  rw [← EqvGen.reflTransGen_symmGen]
  exact v.paths t seen

include ok in
theorem conversion_iff {s t : Pattern} {visits : Nat}
    (done : (conversions read visits s).complete = true) :
    t ∈ (conversions read visits s).targets ↔ ObjectEquivalent env L {equations := q} s t := by
  unfold ObjectEquivalent
  rw [← EqvGen.reflTransGen_symmGen]
  exact (Search.initial.run (start := s) ok visits).reached done t

/-- No termination assumption. If the class is unbounded, a finite
prefix may expose a redex while leaving other spellings undiscovered. -/
def ofConversions (law : Canonical env L canon domain {equations := q})
    (admit : ∀ {s}, IsState s → domain s = true)
    (read : Pattern → Row Pattern)
    (ok : ∀ s, (read s).Valid (SymmGen (ObjectStep env L {equations := q})) s)
    (visits : Nat) : Catalogue env L Pattern q :=
  ofCandidates law admit (conversions read visits) fun _ state done =>
    (conversion_iff ok done).mpr (ObjectEquivalent.equivalence.symm (law.equivalent (admit state)))

end Catalogue
end Mettapedia.GSLT.Compilation.Reachability
