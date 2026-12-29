module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffTyping
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueStructure

/-!
# Reading the equivalence record by value

The arguments can contain numerals with redundant digits and calls to
fixed recursors. The field telescope is read by lifting those same
arguments beneath each of the arrows. No exact printing premise is
needed for a parameter.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation.WrittenOut (T)
open Files (Names)
open FieldIndices (Scope)
open UnseenValues (expr const)
open CodedDerivations (Places)
open QuotientMembers (member constructorOf)
open ConstructorLookup (first)
open _root_.Lean (Name)

namespace EquivalenceRecord

noncomputable section

open _root_.Lean (DefinitionSafety)

variable {U : Nat} {p q x : Expr} {s : DefinitionSafety} {P : Name → Prop}

open BranchSchedule (Index Found)
open ReadbackSpecialization (Layers)
open ValueWords (Word)
open ScopeReflection (Separates)
open NumeralHeader (named)

variable {N : Type} {Γ : List (Ty H Empty)} {env : Scope (Names N) Γ} {M : Places N}
    {other : Nat} {a : N} {D : Index N} {large : Bool} {w z : T (Names N) Γ expr}

theorem located (seen : Found D a large (.standard .equivalence))
    (path : Layers (D.book.scope M U) env) : Located a env := by
  induction path with
  | start => exact location seen M U
  | push _ ih => exact ih.push

theorem written_implication (left : Word M other U P env w p) (right : Word M other U P env z q) :
    Word M other U P env (arrow w z) (implies p q) :=
  .product left right.lift

theorem parts (known : Located a env) (active : P iffName) (separate : Separates U P P env env)
    (read : Word M other U P env (pair (member (named a) first) w z) x) :
    ∃ p q, x = carrier p q ∧ Word M other U P env w p ∧ Word M other U P env z q := by
  have name : Word M other U P env (const (member (named a) first)) (.const iffName []) :=
    .name active (by nofun) (.exact known.typeOf)
  cases read with
  | app left arg =>
    cases left with
    | app source prior =>
      obtain rfl := source.unique name separate
      exact ⟨_,_,rfl,prior,arg⟩

theorem words (known : Located a env) (owner : P iffName) (make : P iffIntroName)
    (left : Word M other U P env w p) (right : Word M other U P env z q) :
    let h := member (named (Δ := Γ) a) first
    let s := pair h w z
    Word M other U P env s (carrier p q) ∧
    Word M other U P env (pair (constructorOf h first) w z) (introduce p q) ∧
    Word M other U P env (constructor w z s) (fields p q) := by
  intro h s
  have subject : Word M other U P env s (carrier p q) :=
    .app (.app (.name owner (by nofun) (.exact known.typeOf)) left) right
  exact ⟨subject,.app (.app (.name make (by nofun) (.exact known.make)) left) right,
    written_implication (written_implication left right)
      (written_implication (written_implication right left) subject)⟩

end
end EquivalenceRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
