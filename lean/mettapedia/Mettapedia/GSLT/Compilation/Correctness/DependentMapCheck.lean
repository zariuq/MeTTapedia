module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMaps
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralTypingEnumeration
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerEnumeration

/-!
# Checking a dependent interpretation

The finite table suffices for declaring the renaming of constants.
A template is checked once in the entire source telescope. Successful
checking then covers all arguments, including terms in open contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality (RulesRenaming)

namespace Listing

open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tower
  renaming enumeration → headEnumeration
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration
  renaming submissions → scopedSubmissions,
    telescopes → scopedTelescopes, conversions → scopedConversions
open DependentFormation.Standard (Evidence decoder)

abbrev heads := headEnumeration
abbrev roots : ∀ i, Enumeration (decoder.Code i) :=
  fun _ => Enumeration.noneOf (α := Empty)

def judgments : ∀ n, Enumeration (Evidence n) := scopedSubmissions heads roots

def scopes : ∀ n, Enumeration (ScopeProof n) :=
  scopedTelescopes heads (scopedConversions heads roots)

def evidence : (q : Check) → Enumeration q.Proof
  | @Check.scope n _ => scopes n
  | @Check.field n .. => judgments n

def receipts (qs : List Check) : Enumeration (Receipts qs) :=
  Enumeration.finite (B := fun i : Fin qs.length => (qs.get i).Proof) (fun i => evidence (qs.get i))

end Listing

/-- Try ordinary elaboration first. A failed proposal leaves a complete
enumeration of structural formation evidence available. -/
def resolveChecks (entry : Entry) (qs : List Check) (rank : ℕ) : Option (Receipts qs) :=
  match propose entry rank qs with
  | some h => some h
  | none => (List.range (rank+1)).findSome? fun i =>
    ((Listing.receipts qs).atRank i).filter (replay entry qs)

theorem resolves (e : Entry) (qs : List Check) {rank : ℕ} {r : Receipts qs}
    (hit : resolveChecks e qs rank = some r) : replay e qs r := by
  unfold resolveChecks at hit
  split at hit
  · rename_i h yes
    cases hit
    simp only [propose] at yes
    split at yes <;> try contradiction
    split at yes
    · cases yes
      assumption
    · contradiction
  · obtain ⟨i,_,h⟩ := List.exists_of_findSome?_eq_some hit
    exact (Option.filter_eq_some_iff.mp h).2

theorem resolves_iff (e : Entry) (qs : List Check) :
    Valid e qs ↔ ∃ k, ∀ n ≥ k, ∃ r, resolveChecks e qs n = some r := by
  constructor
  · intro valid
    obtain ⟨r,checks⟩ := (replay_iff _ _).mpr valid
    obtain ⟨i,atI⟩ := (Listing.receipts qs).reaches r
    refine ⟨i,fun n le => ?_⟩
    unfold resolveChecks
    split
    · exact ⟨_,rfl⟩
    · cases h : List.findSome? (fun j => ((Listing.receipts qs).atRank j).filter (replay e qs))
        (List.range (n+1)) with
      | some r => exact ⟨r,rfl⟩
      | none =>
        have bad := List.findSome?_eq_none_iff.mp h i (List.mem_range.mpr (by omega))
        simp [atI,checks] at bad
  · rintro ⟨k,ready⟩
    obtain ⟨r,h⟩ := ready k le_rfl
    exact (replay_iff _ _).mp ⟨r,resolves _ _ h⟩

#print axioms resolves_iff

namespace Templates

variable (a b : Entry)

def recognizes (names : DeclName → DeclName) : Bool :=
  a.registration.profiles.all fun p =>
    decide ((rules b).constantType (names p.1) = some (p.2.type.mapConst names))

theorem recognizes_iff (names : DeclName → DeclName) :
    recognizes a b names ↔ RulesRenaming (rules a) (rules b) names := by
  constructor
  · intro test
    refine ⟨fun h => h,fun h => h,fun h => h,fun h => h,fun h => h,?_,?_⟩
    · intro name ty known
      change (DependentFormation.extend Tower.rules a.registration.profiles).constantType name = _ at known
      simp only [DependentFormation.extend] at known
      cases h : a.registration.profiles.lookup name with
      | none =>
        rw [h] at known
        contradiction
      | some p =>
        rw [h] at known
        obtain rfl := Option.some.inj known
        obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
        have m : (name,p) ∈ a.registration.profiles := by rw [eq]; simp
        exact of_decide_eq_true (List.all_eq_true.mp test _ m)
    · intro n l r step
      exact False.elim step
  · intro h
    apply List.all_eq_true.mpr
    intro p mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact decide_eq_true (h.constantType ((program a).registered i))

variable (L K : Language) (f : Templates L.judgments K.judgments)

def checks : List Check :=
  (List.finRange L.judgments.length).flatMap fun i =>
    (f.body i).requirements ((L.judgments.get i).telescope.mapConst f.names)

theorem checks_iff :
    Valid K.entry (checks L K f) ↔
      ∀ i, Valid K.entry ((f.body i).requirements ((L.judgments.get i).telescope.mapConst f.names)) := by
  constructor
  · intro ok i c mem
    exact ok c (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,mem⟩)
  · intro all c mem
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
    exact all i c h

def verify (evidence : Receipts (checks L K f)) : Bool :=
  recognizes L.entry K.entry f.names && replay K.entry _ evidence

theorem verify_iff (seen : Formed L) :
    (∃ h, verify L K f h) ↔ Typed (L := L) (K := K) f := by
  simp only [verify,Bool.and_eq_true,exists_and_left,recognizes_iff,replay_iff,checks_iff]
  constructor
  · rintro ⟨constants,valid⟩
    exact ⟨constants,fun i => ((slots_iff _ _ _ _).mp (valid i)).2⟩
  · intro h
    refine ⟨h.constants,fun i => (slots_iff _ _ _ _).mpr ⟨?_,h.fields i⟩⟩
    exact (seen.judgments _ (List.get_mem L.judgments i)).mapConst h.constants

def check (fuel : Nat) : Bool :=
  match resolveChecks K.entry (checks L K f) fuel with
  | none => false
  | some h => verify L K f h

theorem checked (seen : Formed L) {fuel : Nat} (ok : check L K f fuel) :
    Typed (L := L) (K := K) f := by
  rw [← verify_iff L K f seen]
  unfold check at ok
  split at ok
  · contradiction
  · exact ⟨_,ok⟩

end Templates

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Templates.verify_iff
