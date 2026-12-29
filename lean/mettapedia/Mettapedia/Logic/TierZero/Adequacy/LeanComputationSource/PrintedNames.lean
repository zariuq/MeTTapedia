module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OpenSupport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RenamedScope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryPrefix

/-!
# Public names under the binders of a declaration

The contextual name occurrences of a scheme determine its scope.
Permuting universe parameters and closing them over a scheme leave
the occurrences unchanged. The levels themselves have none.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open ContextualFamily (support support_rename)
open ContextualFamily.OpenAssignment (act)
open GuardedPremises (empty unit)
open FamilyFormation
open FamilyFormation.WrittenOut (T)
open Files (Names)
open Ordinary (params)
open Articles (Policy scheme)
open UnseenValues (level forAll)
open CodedDerivations (Places)
open Lean4Lean (VLevel)

namespace PrintedNames

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {s t : Ty H Empty} {U : Nat}

abbrev used (x : T (Names N) Γ s) : List N :=
  support (source := (Names N).arity) x

theorem in_scope [DecidableEq N] {past : List N} {S : Files.Says N}
    (present : ∀ i ∈ used S, i ∈ past) (p : Policy) : LibraryRenaming.Scoped p past S := by
  intro c missing
  change act (asVariable c) (unit (Names N)) (empty _) S = weaken S
  rw [weaken_eq_act (unit (Names N))]
  refine (OpenSupport.same (asVariable c) asConstants (unit (Names N)) (empty _) S ?_).trans ?_
  · intro j seen
    exact asVariable_other (fun eq => missing (eq ▸ present _ seen))
  · exact congrArg (fun σ => act asConstants (unit (Names N)) σ S)
      (funext fun _ => funext fun v => nomatch v)

theorem shift (x : T (Names N) Γ s) : used (weaken (t := t) x) = used x :=
  support_rename _ _

theorem closed (n : Nat) (x : T (Names N) (List.replicate n level ++ Γ) scheme) :
    used (forAll n x) = used x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forAll,ih]
    exact List.append_nil _

theorem published (x : T (Names N) (params U) scheme) :
    used (LevelTransport.publish x) = used x := by
  rw [LevelTransport.publish,closed]
  exact support_rename _ _

theorem level_names (M : Places N) (U : Nat) (v : VLevel) :
    used (LevelFacts.read M U v) = [] := by
  suffices ∀ {Ω : List (Ty H Empty)} (eq : LevelAgreement.context [] U = Ω),
      used (LevelFacts.atScope M U eq v) = [] from this _
  intro Ω eq
  subst Ω
  change used (HeadLevels.origin M [] U v) = []
  unfold HeadLevels.origin
  induction v with
  | zero => rfl
  | param i =>
    rw [LevelAgreement.encode]
    by_cases h : i < U
    · obtain ⟨_,eq⟩ := LevelFacts.variable_at M h
      rw [eq]; rfl
    · rw [LevelAgreement.parameters,dite_eq_right h]; rfl
  | succ l ih =>
    change used (LevelAgreement.encode _ l) ++ [] = []
    exact (List.append_nil _).trans ih
  | max l m ih jh | imax l m ih jh =>
    change used (LevelAgreement.encode _ l) ++ (used (LevelAgreement.encode _ m) ++ []) = []
    exact congrArg₂ List.append ih ((List.append_nil _).trans jh)

theorem constant (M : Places N) (U : Nat) (c : N) (ls : List VLevel) :
    used (HeadLevels.spine (LevelFacts.read M U) c ls) = [c] := by
  rw [HeadLevels.spine]
  induction ls.reverse with
  | nil => rfl
  | cons l ls ih =>
    change used (HeadLevels.fromOutside (LevelFacts.read M U) c ls) ++
      (used (LevelFacts.read M U l) ++ []) = [c]
    rw [ih,level_names]; rfl

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
