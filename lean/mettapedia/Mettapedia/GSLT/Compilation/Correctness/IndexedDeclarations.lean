module

public import Mettapedia.GSLT.Compilation.Correctness.InductionCalls
public import Mettapedia.GSLT.LanguageDef.IndexedInductiveElimination

/-!
# Admitted indexed declarations compile by their constructor occurrences

Every admitted declaration has a call layout. A constructor retains its
declared position and every recursive field calls the index computed
from the author's dependent field telescope. No ordering or formation
oracle has to be provided with the declaration.

The same sites and the same ordered calls suffice for induction.
Substitution of parameters reuses the general reindexing theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedDeclarations

open Mettapedia.TypeTheory.IndexedPolynomial.Description
open Mettapedia.TypeTheory.IndexedPolynomial.Algebra (Displayed initial)
open Mettapedia.TypeTheory.JudgmentDerivation (Signature)
open Mettapedia.GSLT.LanguageDef.Extension (CoGSLTLayer)
open Mettapedia.GSLT.LanguageDef.IndexedInductive
open InductionCalls (signature Query Motive returns)

variable {I : Interface.{0}} {Γ : List I.SortCode} (D : Admitted I Γ)

def layout : JudgmentCalls.Layout (signature D.polynomial) where
  Site := Fin D.constructors.length
  site r := r.1
  count r := recursiveCount (D.constructors.get r.1).body
  port r := (positionEquivFin (D.constructors.get r.1).body r.2).symm

/-- Each child request asks exactly the original recursive field's
index, in its original environment. -/
theorem requests (env : Env I.Value Γ) (index : I.Index)
    (s : D.polynomial.Shape env index) (p : Fin ((layout D).count (j := ⟨env,index⟩) s)) :
    let position := (layout D).port (j := ⟨env,index⟩) s p
    (signature D.polynomial).hypothesis (judgment := ⟨env,index⟩) s position =
      ⟨env, recursiveIndexAt (D.constructors.get s.1).body s.2 p⟩ :=
  congrArg (Sigma.mk (β := fun _ => I.Index) env)
    (next_positionOfFin (D.constructors.get s.1).body s.2 p)

/-- The input interface is fixed before elaboration. The judgment
signature of a program is allowed to depend on its declaration. -/
structure Program (I : Interface.{0}) (Γ : List I.SortCode) where
  judgments : Signature.{0}
  calls : JudgmentCalls.Layout judgments
  ask : Env I.Value Γ → I.Index → judgments.Judgment

def compile : Program I Γ where
  judgments := signature D.polynomial
  calls := layout D
  ask e i := ⟨e,i⟩

def Answer (P : Program I Γ) (e : Env I.Value Γ) (i : I.Index) : Prop :=
  ∃ t, JudgmentCalls.returns P.calls (P.ask e i) t

theorem formation (e : Env I.Value Γ) (i : I.Index) :
    Answer (compile D) e i ↔ Nonempty (D.Family e i) := by
  constructor
  · rintro ⟨t, proof⟩
    obtain ⟨v,_,_⟩ := (InductionCalls.formation (layout D) (b := e) i t).mp proof
    exact ⟨v⟩
  · rintro ⟨v⟩
    exact ⟨_,(JudgmentCalls.returns_iff _ _ _).mpr
      ⟨InductionCalls.derive D.polynomial v,rfl,fun _ h => JudgmentCalls.emit_injective _ h⟩⟩

def realization (I : Interface.{0}) (Γ : List I.SortCode) :
    CoGSLTLayer.Realization (layer I Γ) (fun _ => Program I Γ)
      (fun _ => Env I.Value Γ → I.Index → Prop) where
  compile _ d := compile d
  observeSource _ d e i := Nonempty (Admitted.Family d e i)
  observeArtifact _ p := Answer p
  adequate _ d := funext fun e => funext fun i => propext (formation d e i)

def read? (source : Document I Γ) : Option (Program I Γ) :=
  ((layer I Γ).elaborate () source).map ((realization I Γ).compile ())

theorem accepted_iff (source : Document I Γ) (e : Env I.Value Γ) (i : I.Index) :
    (∃ p, read? source = some p ∧ Answer p e i) ↔
      ∃ d : Admitted I Γ, admit? source = some d ∧ Nonempty (d.Family e i) := by
  change (∃ p, (admit? source).map compile = some p ∧ Answer p e i) ↔ _
  constructor
  · rintro ⟨p,h,yes⟩
    obtain ⟨d,a,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨d,a,(formation _ e i).mp yes⟩
  · rintro ⟨d,a,formed⟩
    exact ⟨compile d,by rw [a]; rfl,(formation _ e i).mpr formed⟩

variable [DecidableEq (Query D.polynomial)] {M : Motive D.polynomial}
    (d : Displayed (initial D.polynomial) M)

/-- Each constructor case computes by the proof-returning calls at its
own ordered recursive arguments. -/
theorem constructor (e : Env I.Value Γ) (i : I.Index)
    (args : InventoryArguments D.constructors e (D.Family e) i)
    (v : M e i (D.construct args)) :
    returns (layout D) d ⟨e,i,D.construct args⟩ ⟨⟨e,i,D.construct args⟩,v⟩ ↔
      d.act e i (inventoryEncode D.constructors args).1 (inventoryEncode D.constructors args).2
        (fun p => (D.eliminate d).toFun e _ ((inventoryEncode D.constructors args).2 p)) = v := by
  rw [InductionCalls.output_iff]
  exact iff_of_eq (congrArg (· = v) (D.eliminate_construct d args))

end Mettapedia.GSLT.Compilation.Correctness.IndexedDeclarations
