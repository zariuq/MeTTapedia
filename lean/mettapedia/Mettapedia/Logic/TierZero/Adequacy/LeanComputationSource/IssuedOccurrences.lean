module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PrintedOccurrences
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrigins
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicDirectory

/-!
# Where the name of a generated head comes from

Every derivable signature has a root in the issued library. Every
rendering by a public directory contains exactly one name, including
an unsuccessful split of the universe vector. Together the two facts
place the name of any derivable signature in the issued library.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (T)
open Files (Names Issued)
open Ordinary (From params context)
open CodedDerivations (Places)
open UnseenValues (expr head headSays saying)
open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace PrintedNames

noncomputable section

open GuardedPremises (Facts)
open Articles (Judged scheme)
open DeclarationOrder (Library)
open ReadbackOrigins (Path)
open PublicDirectory (Book)
open HeadDirectory (Site call)

variable {N : Type} {past xs : List N} {Ω : List (Ty H Empty)} {U : Nat} {old : Library N}
    {hs : Facts Judged (Names N) Ω} {h : T (Names N) Ω head} {S : T (Names N) Ω scheme}

def Rooted (past xs : List N) := ∃ a, a ∈ xs ∧ a ∈ past

theorem Rooted.append (found : Rooted past xs) (more : List N) : Rooted past (xs ++ more) := by
  obtain ⟨a,present,known⟩ := found
  exact ⟨a,List.mem_append_left _ present,known⟩

theorem path_root (path : Path old hs h S) : Rooted (old.map Prod.fst) (used h) := by
  induction path with
  | start present => exact ⟨_,List.mem_cons_self,List.mem_map_of_mem present⟩
  | step _ _ ih => exact ih.append _

theorem origin_root (seen : DeclarationOrigins.Origin old hs h S) : Rooted (old.map Prod.fst) (used h) := by
  cases seen with
  | direct p => exact path_root p
  | former p _ | classes p _ => exact (path_root p).append _
  | constructorAt p _ | eliminator p _ _ | classOf p | lift p _ | induct p =>
    exact ((path_root p).append _).append _

theorem call_used (M : Places N) (U : Nat) (a : N) (site : Site) (ls : List VLevel) (u : VLevel) :
    used (call M U a site ls u) = [a] := by
  have name := constant M U a ls
  cases site with
  | ordinary => exact name
  | quotientInduction =>
    change (used (HeadLevels.spine (LevelFacts.read M U) a ls) ++ ([] ++ [])) ++ [] = _
    rw [name]; rfl
  | part role =>
    cases role with
    | member j => exact congrArg₂ List.append name ((List.append_nil _).trans (position j))
    | ctor j i =>
      exact congrArg₂ List.append (congrArg₂ List.append name ((List.append_nil _).trans (position j)))
        ((List.append_nil _).trans (position i))
    | recursor j =>
      exact congrArg₂ List.append (congrArg₂ List.append name ((List.append_nil _).trans (position j)))
        ((List.append_nil _).trans (level_names M U u))

theorem rendered_name (D : Book N) (M : Places N) (U : Nat) (n : Name) (ls : List VLevel) :
    ∃ a, used (D.atName M U n ls) = [a] := by
  obtain ⟨a,_,seen⟩ := PublicDirectory.resolves D M U n ls
  obtain ⟨⟨us,u⟩,_,eq⟩ := Option.map_eq_some_iff.mp seen
  exact ⟨a.1,(congrArg used eq.symm).trans (call_used M U a.1 a.2 us u)⟩

theorem signature_used (D : Book N) (M : Places N) (U : Nat) (n : Name) (ls : List VLevel)
    {w : T (Names N) (params U) expr} {v : T (Names N) (params U) UnseenValues.value}
    (seen : From (Issued old) ⟨params U,context N U,headSays (D.atName M U n ls) (saying w v)⟩) :
    used (D.atName M U n ls) ⊆ old.map Prod.fst := by
  obtain ⟨a,first,within⟩ := origin_root (DeclarationOrigins.classified (ContextualAssumptions.initial N U) seen)
  obtain ⟨b,eq⟩ := rendered_name D M U n ls
  rw [eq] at first ⊢
  obtain rfl := List.mem_singleton.mp first
  exact List.cons_subset.mpr ⟨within,List.nil_subset _⟩

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
