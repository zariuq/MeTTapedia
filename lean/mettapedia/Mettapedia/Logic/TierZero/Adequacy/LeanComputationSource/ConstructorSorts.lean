module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderTelescope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationShape
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Field universe bounds from the local conversion premises

A field can exceed the result universe only in a propositional
family. A marker introduced in a mutual header cannot grant that
exception.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ConstructorSorts

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers)
open LocalSyntax (Reads universeAt)
open LevelAgreement (written)
open Files (Names Issued)
open Ordinary (From)
open OrdinaryLibrary (Supplies)
open UnseenValues (convert sortAt sameLevel)
open LocalJudgments (Typed)
open Lean4Lean (VLevel)
open HeaderContexts (Supports atTerm)

variable {N : Type} (M : Places N) {Ω Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : DeclarationOrder.Library N} {D : ConstantTable.Table} {U : Nat}
    {Γ : List Spec.Expr} {a : T (Names N) Ω expr} {A : Spec.Expr}
    {l : T (Names N) Ω level}

open FormationSpine (Header enter lift wrap)
open EquationPermission (elimination unbounded)
open Elimination (inside whereAt)
open scoped UnseenValues

variable {v u : VLevel} {e : T (Names N) Ω elimination}

theorem clear (ctx : Supports M D U Γ hs) :
    ∀ j ∈ hs, Elimination.Clear j ∧ FieldLevels.Clear j := by
  intro j hit
  have tag := statedBy_code numbers noParameters M (plain j)
  have old := ctx _ (List.mem_map_of_mem (List.mem_map_of_mem hit))
  constructor
  · intro same
    have new : statedBy (codeJudgment numbers noParameters M (plain j)) =
        some (judgmentNames.idxOf "eliminates") := by
      refine tag.trans (congrArg some ?_)
      change numbers.judgment j.head.index = _
      rw [same]
      kernel_reflexivity
    generalize codeJudgment numbers noParameters M (plain j) = tr at old new
    cases old <;> cases new
  · intro same
    have new : statedBy (codeJudgment numbers noParameters M (plain j)) =
        some (judgmentNames.idxOf "below") := by
      refine tag.trans (congrArg some ?_)
      change numbers.judgment j.head.index = _
      rw [same]
      kernel_reflexivity
    generalize codeJudgment numbers noParameters M (plain j) = tr at old new
    cases old <;> cases new

theorem equal (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    {k : T (Names N) Ω level} (left : atTerm M l = universeAt Γ.length u)
    (right : atTerm M k = universeAt Γ.length v)
    (seen : From (Issued old) ⟨Ω,hs,sameLevel l k⟩) : u ≈ v := by
  obtain ⟨_,_,_,_,one,two,agreement⟩ := HeaderContexts.levels M lib ctx seen
  obtain rfl := LocalSyntax.universe_injective (one.symm.trans left)
  obtain rfl := LocalSyntax.universe_injective (two.symm.trans right)
  exact agreement

theorem carry (read : atTerm M l = universeAt Γ.length v) (A : Spec.Expr) :
    atTerm M (under l) = universeAt (A::Γ).length v := by
  rw [HeaderContexts.shift,read,LocalSyntax.universe_lift (Nat.zero_le _),List.length_cons]

omit M in
theorem back (eq : under e = unbounded) : e = unbounded := by
  have cancel (t : T (Names N) Ω elimination) :
      inst (S := ParametricSource.ParameterTerms Terms (Names N)) (under t) UnseenValues.prop = t :=
    inst_weaken t _
  exact (cancel e).symm.trans ((congrArg
    (fun t => inst (S := ParametricSource.ParameterTerms Terms (Names N)) t UnseenValues.prop) eq).trans rfl)


/-- A mode without either exemption of the field-level test. -/
def Restricted (mode : T (Names N) Ω elimination) :=
  mode ≠ unbounded ∧ ∀ arg, mode ≠ EquationPermission.inferred arg

omit M in
theorem Restricted.enter (h : Restricted e) : Restricted (under e) := by
  refine ⟨fun eq => h.1 (back eq),?_⟩
  intro t eq
  let lower := fun u : T (Names N) (expr :: Ω) elimination =>
    inst (S := ParametricSource.ParameterTerms Terms (Names N)) u UnseenValues.prop
  have move : lower (under e) = e := inst_weaken e _
  exact h.2 (lower t) (move.symm.trans (congrArg lower eq))

omit M in
theorem Restricted.header (h : Restricted e) (spine : Header (Names N) Ω Δ) :
    Restricted (lift spine e) := by
  induction spine with
  | stop => exact h
  | former _ _ ih | parameter _ _ ih => exact ih h.enter

theorem restricted_policy {f : Spec.Features} (predicative : f.impredicative = false) :
    Restricted (N := N) (Ω := Ω) (EquationPermission.policy .v438 f) := by
  unfold EquationPermission.policy EquationPermission.kind
  rw [predicative]
  cases f.k <;> cases f.large <;> exact ⟨by nofun,fun _ => by nofun⟩

theorem bounded (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    {k : T (Names N) Ω level} (domain : atTerm M k = universeAt Γ.length u)
    (result : atTerm M l = universeAt Γ.length v)
    (permitted : e = unbounded → v ≈ VLevel.zero)
    (before : From (Issued old) ⟨Ω,hs,FieldLevels.ask k l e⟩) :
    (v ≈ VLevel.zero ∨ u ≤ v) ∧ (Restricted e → u ≤ v) := by
  have away : ∀ j, Issued old j → FieldLevels.Clear j := by rintro _ ⟨_,_,rfl⟩; nofun
  rcases (FieldLevels.syntax_iff away (fun j h => (clear M ctx j h).2) _).mp before with
    low | ⟨_,free | ⟨⟨arg,inf⟩,zero⟩⟩
  · suffices yes : u ≤ v from ⟨.inr yes,fun _ => yes⟩
    apply FieldLevels.max_iff.mp
    apply equal M lib ctx _ result low
    exact congrArg₂ (fun x y => SignatureIndexedABT.Term.node (.operation 2 [])
      (.cons 0 x (.cons 0 y .nil))) domain result
  · exact ⟨.inl (permitted free),fun r => (r.1 free).elim⟩
  · exact ⟨.inl (equal M lib ctx result (v := .zero) rfl zero),fun r => (r.2 arg inf).elim⟩


theorem proposition (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    {h : Header (Names N) Ω Δ} {g : T (Names N) Δ ConstructorLookup.seqTy}
    (ready : FormationSpine.Ready (Issued old) h hs l)
    (answer : From (Issued old) ⟨Ω,hs,Elimination.ask l (wrap h (whereAt noSorts g)) e⟩)
    (lev : atTerm M l = universeAt Γ.length v)
    (unrestricted : e = unbounded) : v ≈ VLevel.zero := by
  have quiet : ∀ j, Issued old j → Elimination.Clear j := by rintro _ ⟨_,_,rfl⟩; nofun
  induction h generalizing Γ with
  | stop =>
    have step := (Elimination.recovers_iff quiet (fun j h => (clear M ctx j h).1) _ _ _).mp answer
    cases step with
    | low old | high old => cases old <;> cases unrestricted
    | prop _ fact => exact equal M lib ctx lev rfl fact
  | former a tail ih =>
    have step := (Elimination.recovers_iff quiet (fun j h => (clear M ctx j h).1) _ _ _).mp answer
    generalize hb : wrap _ _ = body at step
    cases step with
    | low old | high old | void old => cases old <;> cases unrestricted
    | prop _ fact => exact equal M lib ctx lev rfl fact
    | parameter => cases hb
    | expand | constant | structureK | single | record => cases unrestricted
  | parameter a tail ih =>
    obtain ⟨⟨_,type⟩,remaining⟩ := ready
    obtain ⟨A,_,read,_,_,_⟩ := HeaderContexts.type_of M lib ctx type
    have step := (Elimination.recovers_iff quiet (fun j h => (clear M ctx j h).1) _ _ _).mp answer
    cases step with
    | low old | high old => cases old <;> cases unrestricted
    | prop _ fact => exact equal M lib ctx lev rfl fact
    | parameter use =>
      exact ih (HeaderContexts.bind M ctx read) remaining use (carry M lev A) (by rw [unrestricted]; rfl)

theorem through_header {h : Header (Names N) Ω Δ} (permission : e = unbounded → v ≈ VLevel.zero) :
    lift h e = unbounded → v ≈ VLevel.zero := by
  induction h with
  | stop => exact permission
  | parameter _ _ ih | former _ _ ih => exact ih (fun eq => permission (back eq))

end ConstructorSorts
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
