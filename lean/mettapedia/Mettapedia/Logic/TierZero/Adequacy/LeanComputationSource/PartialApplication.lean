module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantApplications
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedArguments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a partial application through its published type

Each application supplies an argument proof and the type remaining
after substituting the argument. Ending at another function type
is permitted. No supplied type is assumed to be uniquely inferable.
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

namespace PartialApplication

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert headSays saying const)
open ContextualAssumptions (Locals code)
open ApplicationPath (Observed Calls Synthesizes)
open KernelWords (word)
open LocalSyntax (sort app)
open Lean4Lean (VLevel)
open Spec.Expr (forallTel instTel)
open ScopedArguments (Checks)

variable {N : Type} {M : Places N} {old : DeclarationOrder.Library N}
    {Ω : List (Ty H Empty)} {scope : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {e a : T (Names N) Ω expr} {xs ts : List Spec.Expr} {us : List (T (Names N) Ω expr)}
    {A B x : Spec.Expr} {out : Tree}

def Established (scope : Scope (Names N) Ω) (old : DeclarationOrder.Library N)
    (hs : Facts Judged (Names N) Ω) (x A : Spec.Expr) :=
  ∃ a b, scope.write x = some a ∧ scope.write A = some b ∧
    From (Issued old) ⟨Ω,hs,convert a a b⟩

def Remaining (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (scope : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (type : Spec.Expr) (us : List (T (Names N) Ω expr)) (out : Tree) :=
  ∃ f t, scope.write type = some t ∧
    Calls (Observed (Files.declaresOnce M ordered) hs) f (word M t) (us.map (word M)) out

variable {ordered : (old.map Prod.fst).Nodup} {h : T (Names N) Ω UnseenValues.head}
    {v : T (Names N) Ω UnseenValues.value}

theorem start (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (member : From (Issued old) ⟨Ω,hs,headSays h (saying e v)⟩)
    (written : scope.write A = some e)
    (synthesis : Synthesizes M F (Issued old) hs (Returned.indices (const h) us) out) :
    Remaining M ordered scope hs A us out :=
  ⟨_,_,written,ConstantApplications.arguments (Files.declaresOnce M ordered) locals member synthesis⟩

theorem Remaining.consume (ok : Remaining M ordered scope hs (.forallE A B) (a::us) out)
    (locals : Locals hs) (arg : scope.write x = some a) :
    Established scope old hs x A ∧ Remaining M ordered scope hs (B.inst x) us out := by
  obtain ⟨fn,t,formed,steps⟩ := ok
  rw [Scope.write] at formed
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at formed
  obtain ⟨d,dom,b,cod,h⟩ := formed
  cases h
  rw [KernelWords.product,List.map_cons] at steps
  obtain ⟨seen,rest⟩ := steps.product
  rw [← KernelWords.instantiate] at rest
  have proof := KernelWords.argument (B := Names N) (Files.declaresOnce M ordered) locals
    (a := a) (D := d) seen
  exact ⟨⟨a,d,arg,dom,proof⟩,_,_,ScopeSubstitution.plug cod arg,rest⟩

theorem Remaining.result (ok : Remaining M ordered scope hs A [] out) :
    ∃ t, scope.write A = some t ∧ out = word M t := by
  obtain ⟨_,t,h,steps⟩ := ok
  rw [List.map_nil] at steps
  cases steps
  exact ⟨_,h,rfl⟩

theorem Established.selected (ok : Established scope old hs x A) (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))) :
    ∃ a b, scope.write x = some a ∧ scope.write A = some b ∧
      ContextualAnswer.Selected F (Issued old) ⟨Ω,hs,convert a a b⟩ := by
  obtain ⟨a,b,left,right,proof⟩ := ok
  exact ⟨a,b,left,right,ContextualAnswer.run (B := Names N) M F proof⟩

end PartialApplication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
