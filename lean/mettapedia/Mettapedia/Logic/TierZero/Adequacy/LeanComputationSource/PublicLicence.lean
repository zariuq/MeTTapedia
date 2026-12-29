module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelFacts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Which recursor operations a public declaration supplies

A historical small recursor can have equations. A current small
recursor cannot. Neither can target a nonzero universe. The level
parameters and requests here use the context of the opened file.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace PublicLicence

open Elimination (block)
open FieldIndices (Scope)
open Ordinary (context params)
open Files (Names Issued)
open Articles (scheme)
open UnseenValues (headSays)
open LevelFacts (atScope)
open Mettapedia.Languages.Lean
open HeadInstantiation (Opens inContext)
open Recursors (Policy)

variable {v : Revision} {d : InductDecl} {ty : InductiveType} {f : Features}
    {N : Type} {n : Nat} {Γ : List (Ty H Empty)} {hs : Facts Judged (Names N) Γ}
    {old : DeclarationOrder.Library N}

def select (d : InductDecl) (v : Revision) (f : Features) : Policy :=
  match v with
  | .v436 => Recursors.inferred d
  | .v438 => Recursors.declared f

theorem compatible (ok : RowPermissions.Granted v d ty f) :
    f.impredicative = true → f.large = false := by
  cases v with
  | v436 =>
    change f = _ at ok
    rw [ok]
    exact EarlierFeatures.consistent d ty
  | v438 =>
    change Features.Permitted _ _ _ at ok
    intro imp
    apply Bool.eq_false_iff.mpr
    intro yes
    exact Bool.false_ne_true ((ok.eliminate yes).1.symm.trans imp)

theorem power (ok : RowPermissions.Granted v d ty f) : (select d v f).large = f.large := by
  cases v with
  | v436 =>
    change f = _ at ok
    rw [ok]
    rfl
  | v438 => rfl

theorem computes (v : Revision) (d : InductDecl) (f : Features) :
    (select d v f).computes = true ↔ v = .v436 ∨ f.large = true := by
  cases v <;> simp [select,Recursors.inferred,Recursors.declared]

theorem tag {B : Frame (Constructor.signature Terms Empty)}
    (ok : RowPermissions.Granted v d ty f) :
    EquationPermission.policy (B := B) (Γ := Γ) v f =
      RecursorTarget.describe v f.impredicative (select d v f) := by
  cases v with
  | v436 =>
    change f = _ at ok
    rw [ok]
    unfold EarlierFeatures.marking Features.inferred EquationPermission.policy EquationPermission.kind
      select Recursors.inferred RecursorTarget.describe RecursorTarget.mode
    cases d.largeElim <;> simp
  | v438 => exact (RecursorTarget.declared _ (compatible ok)).symm

variable (M : Places N) (C : GuardedPremises.Interpretation (Names N))

include M C

theorem target_at (old : DeclarationOrder.Library N) (e : LevelAgreement.context [] n = Γ)
    (all : LevelFacts.AllParameters hs) (ok : RowPermissions.Granted v d ty f)
    {m : VLevel} (wf : m.WF n) :
    From (Issued old) ⟨Γ,hs,RecursorTarget.ask (EquationPermission.policy v f) (atScope M n e m)⟩ ↔
      f.large = true ∨ m = .zero := by
  subst Γ
  erw [LevelFacts.exchange old all (LevelFacts.in_scope M n),tag ok,from_iff C]
  have clear : ∀ j, Issued old j → Isolation.apart RecursorTarget.chosen j := by
    rintro _ ⟨_,_,rfl⟩
    exact show RecursorTarget.chosen 5 = false by decide +kernel
  exact (RecursorTarget.derives_iff noParameters M C clear [] (hs := []) (fun _ h => nomatch h)
    v f.impredicative (select d v f) wf []).trans
    ((RecursorTarget.target _ _ _).trans (by rw [power ok]))

theorem target (old : DeclarationOrder.Library N) (ok : RowPermissions.Granted v d ty f)
    {m : VLevel} (wf : m.WF n) :
    From (Issued old) ⟨params n,context N n,
      RecursorTarget.ask (EquationPermission.policy v f) (LevelFacts.read M n m)⟩ ↔
      f.large = true ∨ m = .zero :=
  target_at M C old (LevelFacts.order n) (LevelFacts.in_file N n) ok wf

theorem equation (old : DeclarationOrder.Library N) (n : Nat)
    (ok : RowPermissions.Granted v d ty f) :
    From (Issued old) ⟨params n,context N n,
      EquationPermission.ask (EquationPermission.policy v f)⟩ ↔
      (select d v f).computes = true := by
  erw [from_iff C,computes]
  refine EquationPermission.derives_iff noParameters M C ?_ ?_ v f (compatible ok)
  · rintro _ ⟨_,_,rfl⟩
    exact show (5 : Nat) ≠ EquationPermission.place by decide +kernel
  · intro j h
    obtain ⟨x,rfl⟩ := (LevelFacts.in_file N n j).mp h
    exact show (2 : Nat) ≠ EquationPermission.place by decide +kernel

theorem opened (old : DeclarationOrder.Library N) (a : N) (us : List VLevel)
    (wf : ∀ u ∈ us, u.WF n) (value : T (Names N) (params n) scheme) :
    From (Issued old) ⟨params n,context N n,headSays
      (HeadLevels.fromOutside (LevelFacts.read M n) a us.reverse) value⟩ ↔
      ∃ s, (a,s) ∈ old ∧
        Opens (LevelFacts.read M n) (inContext (params n) s) us.reverse value := by
  refine HeadInstantiation.fromOutside_iff ?_ ?_ ?_
  · intro j h
    obtain ⟨x,rfl⟩ := (LevelFacts.in_file N n j).mp h
    nofun
  · intro j h
    obtain ⟨x,rfl⟩ := (LevelFacts.in_file N n j).mp h
    nofun
  · intro l h
    have well := wf l (List.mem_reverse.mp h)
    exact (LevelFacts.levels M C old well well).mpr (VLevel.equiv_def.mpr (fun _ => rfl))

theorem absent {a : N} (missing : a ∉ old.map Prod.fst) (us : List VLevel)
    (wf : ∀ u ∈ us, u.WF n) (value : T (Names N) (params n) scheme) :
    ¬ From (Issued old) ⟨params n,context N n,headSays
      (HeadLevels.fromOutside (LevelFacts.read M n) a us.reverse) value⟩ := by
  intro got
  obtain ⟨s,mem,_⟩ := (opened M C old a us wf value).mp got
  exact missing (List.mem_map.mpr ⟨(a,s),mem,rfl⟩)

end PublicLicence
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
