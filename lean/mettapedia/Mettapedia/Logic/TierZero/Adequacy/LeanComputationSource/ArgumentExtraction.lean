module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationPath
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexQuestions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A type answer recovers its dependent index questions

The head signature is a product telescope ending in a sort.
The successful synthesis must consume precisely that telescope.
Every recovered question can itself run on the selected program.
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

namespace ArgumentExtraction

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert)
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
    {e : T (Names N) Ω expr} {xs ts : List Spec.Expr} {us : List (T (Names N) Ω expr)}
    {u : VLevel} {f out : Tree} (lines : DeclaresOnce M (recordedLines logic (Issued old)))

set_option smartUnfolding true

theorem saturated (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (locals : Locals hs)
    (raw : List.Forall₂ (fun x a => scope.write x = some a) xs us)
    (telescope : scope.write (forallTel ts (.sort u)) = some e)
    (calls : Calls (Observed lines hs) f (word M e) (us.map (word M)) (sort out)) :
    Checks F old scope hs xs ts := by
  induction raw generalizing ts f e with
  | nil =>
    cases ts with
    | nil => exact .empty
    | cons D ts =>
      simp only [forallTel,Scope.write,Option.bind_eq_bind,Option.bind_eq_some_iff] at telescope
      obtain ⟨a,_,b,_,h⟩ := telescope
      cases h
      rw [KernelWords.product] at calls
      exact (Calls.missing calls).elim
  | @cons x a xs us actual tail ih =>
    cases ts with
    | nil =>
      cases telescope
      rw [KernelWords.sort_word] at calls
      exact (Calls.excess calls).elim
    | cons D ts =>
      rw [Spec.Expr.forallTel_cons,Scope.write] at telescope
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at telescope
      obtain ⟨d,dom,b,cod,h⟩ := telescope
      cases h
      rw [KernelWords.product,List.map_cons] at calls
      obtain ⟨seen,rest⟩ := calls.product
      have check := KernelWords.argument (B := Names N) lines locals (a := a) (D := d) seen
      have next := ScopeSubstitution.plug cod actual
      rw [Spec.Revision.inst_domains] at next
      rw [← KernelWords.instantiate] at rest
      exact .next actual dom (ContextualAnswer.run (B := Names N) M F check) (ih next rest)


open Elimination (inside bindsAt under)
open ParametricSource (ParameterTerms)
open Spec.Expr (liftTel)
open ContextualAssumptions (Local)
open ApplicationReading (Spelling)

variable {v : Var Ω expr} {tp : T (Names N) Ω expr}

/-- Emptiness is not a uniqueness certificate. We need the actual
declaration as well as uniqueness at this occurrence. -/
structure Binding (hs : Facts Judged (Names N) Ω) (v : Var Ω expr) (A : T (Names N) Ω expr) : Prop where
  present : bindsAt noSorts (.var v) A ∈ hs
  unique : ∀ B, bindsAt noSorts (.var v) B ∈ hs → B = A

theorem newest (locals : Locals hs) (a : T (Names N) Ω expr) :
    Binding (inside hs a) .zero (under a) := by
  refine ⟨List.mem_cons_self,?_⟩
  intro b mem
  rcases List.mem_cons.mp mem with eq | before
  · cases eq; rfl
  obtain ⟨j,prior,eq⟩ := List.mem_map.mp before
  cases locals j prior with
  | parameter | family | value | guard => cases eq
  | lookup x t =>
    change bindsAt noSorts (.var (.succ x)) (under t) = _ at eq
    cases eq

theorem Binding.add (h : Binding hs v tp) (locals : Locals hs) (a : T (Names N) Ω expr) :
    Binding (inside hs a) (.succ v) (under tp) := by
  refine ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h.present,rfl⟩),?_⟩
  intro b mem
  rcases List.mem_cons.mp mem with eq | before
  · cases eq
  obtain ⟨j,prior,eq⟩ := List.mem_map.mp before
  cases locals j prior with
  | parameter | family | value | guard => cases eq
  | lookup x t =>
    change bindsAt noSorts (.var (.succ x)) (under t) = _ at eq
    cases eq
    rw [h.unique _ prior]

theorem Binding.mark (h : Binding hs v tp) (j : J (Names N) Ω)
    (diff : ∀ a, bindsAt noSorts (.var v) a ≠ j) : Binding (j::hs) v tp := by
  refine ⟨List.mem_cons_of_mem _ h.present,?_⟩
  intro b mem
  exact h.unique b ((List.mem_cons.mp mem).resolve_left (diff b))

theorem Binding.type {R : Tree → Prop} (h : Binding hs v tp) (locals : Locals hs)
    (known : Spelling R (hs.map (code M)) (word M (.var v : T (Names N) Ω expr)) out) :
    out = word M tp := by
  rw [KernelWords.variable_word] at known
  obtain ⟨j,prior,eq⟩ := List.mem_map.mp known.lookup
  cases locals j prior with
  | parameter x =>
    have tag := congrArg statedBy eq
    cases tag
  | family _ | value _ _ _ | guard _ _ _ =>
    have tag := congrArg statedBy eq
    cases tag
  | lookup x t =>
    rw [KernelWords.declaration,KernelWords.variable_word] at eq
    have parts : (CommonABT.index (S := ParameterTerms Terms (Names N)) x =
      CommonABT.index (S := ParameterTerms Terms (Names N)) v) ∧ word M t = out := by
      injection eq with _ fields
      injection fields with _ indices rest
      injection rest with _ terms _
      exact ⟨Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.idx.inj indices,terms⟩
    obtain rfl := CommonABT.index_injective (S := ParameterTerms Terms (Names N)) parts.1
    rw [← parts.2,h.unique _ prior]

include lines in
theorem answered (locals : Locals hs) (provided : Binding hs v e)
    (raw : List.Forall₂ (fun x a => scope.write x = some a) xs us)
    (telescope : scope.write (forallTel ts (.sort u)) = some e)
    (ok : Synthesizes M F (Issued old) hs (Returned.indices (.var v) us) (sort out)) :
    IndexQuestions.Answered F old (IndexQuestions.ask scope hs xs ts) := by
  obtain ⟨S,head,path⟩ := ApplicationPath.arguments (B := Names N) lines locals ok
  rw [provided.type locals head] at path
  exact IndexQuestions.asked.mpr (saturated lines F locals raw telescope path)

end ArgumentExtraction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
