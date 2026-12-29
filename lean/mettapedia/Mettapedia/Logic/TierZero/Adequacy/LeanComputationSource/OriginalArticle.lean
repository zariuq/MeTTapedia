module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Publication
import all Init.Data.Repr
import all Lean.Level

/-!
# Assembling a reference history from the original declarations

The output records one reference declaration per publication in order,
and a verification at the unmodified prefix for each additional claim.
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

namespace OriginalArticle

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OrdinaryLine (IsFamily ValidLine Compatible Spelling)
open FirstFamily (code)
open DeclarationOrder (Library after Ready tasks)
open ConstantTable (Table)
open Publication (Prefix entry)
open Files (Names)
open Spec (ConstInfo AxiomPolicy Revision)
open Spec.OrdinaryHistory (Sequence)
open _root_.Lean (Name)
open Articles (Policy publishing)

variable {N : Type} [DecidableEq N] {M : Places N} {refer : N → Name} {p : Policy}
    {old : Library N} {D D' : Table} {base : Revision.Theory} {policy : AxiomPolicy}

abbrev Steps (N : Type) [DecidableEq N] (p : Policy) := List (publishing N p).Step

/-- Only the names published in the article are reserved. -/
def published : Steps N p → List N
  | [] => []
  | .publish c _ :: ss => c :: published ss
  | .require _ :: ss | .lemma _ :: ss => published ss

/-- The restriction on an ordinary article concerns only the head
of each declaration below its universe binders. -/
def Ordinary (M : Places N) : Steps N p → Prop
  | [] => True
  | .publish _ S :: ss | .require S :: ss => ¬ IsFamily (code M S) ∧ Ordinary M ss
  | .lemma _ :: _ => False

/-- A required claim is checked against the current prefix without
changing that prefix. The name parameter is only the label for this
check, and it is never added to the environment. -/
def Checked (D : Table) (base : Revision.Theory) (policy : AxiomPolicy) (b : Tree) :=
  ∀ name, Spec.isQuotFamily name = false →
    ∃ ci, Spelling D name b ci ∧ Revision.Single policy base ci

/-- Source steps, actual declaration bodies, and the final name
table. In particular a hidden proof in the execution must still
match the proof in the article. -/
inductive Copies (M : Places N) (refer : N → Name) (policy : AxiomPolicy) (p : Policy) :
    Table → Revision.Theory → Steps N p → List ConstInfo → Table → Prop
  | empty {D t} : Copies M refer policy p D t [] [] D
  | require {D t S ss cs final} :
      Checked D t policy (code M S) →
      Copies M refer policy p D t ss cs final →
      Copies M refer policy p D t (.require S :: ss) cs final
  | publish {D t c S ss ci cs final} :
      Spelling D (refer c) (code M S) ci →
      t.env.lookup ci.name = none → Spec.isQuotFamily ci.name = false → Revision.Single policy t ci →
      Copies M refer policy p (ConstantTable.extend D (M.number c) (entry ci)) (t.append [ci]) ss cs final →
      Copies M refer policy p D t (.publish c S :: ss) (ci :: cs) final

variable {ss : Steps N p} {cs : List ConstInfo}

theorem Copies.order (run : Copies M refer policy p D base ss cs D') :
    cs.map ConstInfo.name = (published ss).map refer := by
  induction run with
  | empty => rfl
  | require _ _ ih => exact ih
  | publish same _ _ _ _ ih => exact congrArg₂ List.cons same.named ih

theorem Copies.sequence (run : Copies M refer policy p D base ss cs D') :
    Sequence policy base cs := by
  induction run with
  | empty => exact .empty
  | require _ _ ih => exact ih
  | publish _ fresh permitted accepted _ ih => exact .next fresh permitted accepted ih

omit [DecidableEq N] in
theorem checked {b : Tree} (line : ValidLine D (FirstFamily.policy M p) b)
    (compatible : p = .open → policy.allowedAxioms = none)
    (available : ConstantTable.Available D base .safe) : Checked D base policy b := by
  intro n permitted
  obtain ⟨ci,read,valid⟩ := line n
  exact ⟨ci,read,valid _ _ (fun h => compatible ((FirstFamily.open_iff M p).mp h)) permitted available⟩

/-- Read in source order. The ordinary declaration theorem inspects
the inference used to justify each admission. Neither a list of
types nor a list of checked declarations is given as input. -/
theorem assemble (C : GuardedPremises.Interpretation (Names N))
    (unique : Function.Injective refer)
    (compatible : p = .open → policy.allowedAxioms = none)
    (permitted : ∀ c ∈ published ss, Spec.isQuotFamily (refer c) = false)
    (world : Prefix M refer old D base)
    (scope : (publishing N p).Scoped (old.map Prod.fst) ss)
    (ordinary : Ordinary M ss) (ready : Ready C p (tasks old ss)) :
    ∃ cs D', Copies M refer policy p D base ss cs D' ∧
      Prefix M refer (after old ss) D' (base.append cs) := by
  induction ss generalizing old D base with
  | nil => exact ⟨[],D,.empty,world⟩
  | cons step ss ih =>
    cases step with
    | «lemma» => exact False.elim scope
    | require s =>
      rw [tasks,Ready,List.forall_mem_cons] at ready
      obtain ⟨cs,final,copies,result⟩ :=
        ih permitted world scope.2 ordinary.2 ready.2
      have line := (FirstFamily.inspect M C world.supply ready.1).resolve_left ordinary.1
      exact ⟨_,_,.require (checked line compatible world.reference) copies,result⟩
    | publish c s =>
      rw [tasks,Ready,List.forall_mem_cons] at ready
      rw [published,List.forall_mem_cons] at permitted
      have line := (FirstFamily.inspect M C world.supply ready.1).resolve_left ordinary.1
      obtain ⟨ci,written,accepted⟩ := checked line compatible world.reference _ permitted.1
      obtain ⟨cs,final,copies,result⟩ := ih permitted.2
        (world.publish unique scope.1.1 written) scope.2 ordinary.2 ready.2
      have absent := (world.unused c scope.1.1).1
      exact ⟨ci::cs,final,.publish written (written.named.symm ▸ absent)
        (written.named.symm ▸ permitted.1) accepted copies,result⟩


theorem from_program
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    (unique : Function.Injective refer) (free : ∀ c, base.env.lookup (refer c) = none)
    (compatible : p = .open → policy.allowedAxioms = none)
    (permitted : ∀ c ∈ published ss, Spec.isQuotFamily (refer c) = false)
    (ordinary : Ordinary M ss) (run : Execution.Checks F p [] ss) :
    ∃ cs D', Copies M refer policy p ConstantTable.start base ss cs D' ∧
      Prefix M refer (after [] ss) D' (base.append cs) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨scope,ready⟩ := (ProgramSelection.original_iff M C F).mp run
  exact assemble C unique compatible permitted (Publication.start free) scope ordinary ready

theorem revised
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    (prior : Revision.History policy base)
    (unique : Function.Injective refer) (free : ∀ c, base.env.lookup (refer c) = none)
    (compatible : p = .open → policy.allowedAxioms = none)
    (permitted : ∀ c ∈ published ss, Spec.isQuotFamily (refer c) = false)
    (ordinary : Ordinary M ss) (run : Execution.Checks F p [] ss) :
    ∃ cs D', Copies M refer policy p ConstantTable.start base ss cs D' ∧
      cs.map ConstInfo.name = (published ss).map refer ∧
      Revision.History policy (base.append cs) ∧ Prefix M refer (after [] ss) D' (base.append cs) := by
  obtain ⟨cs,final,copies,result⟩ := from_program unique free compatible permitted ordinary run
  exact ⟨cs,final,copies,copies.order,Spec.OrdinaryHistory.revised prior copies.sequence,result⟩

theorem earlier
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {E : Spec.Env} (pg : Spec.ProjGuardPolicy) (eqs : Spec.Equation → Prop)
    (unique : Function.Injective refer) (free : ∀ c, E.lookup (refer c) = none)
    (compatible : p = .open → policy.allowedAxioms = none)
    (permitted : ∀ c ∈ published ss, Spec.isQuotFamily (refer c) = false)
    (ordinary : Ordinary M ss) (run : Execution.Checks F p [] ss) :
    ∃ cs D', Copies M refer policy p ConstantTable.start (.legacy pg E eqs) ss cs D' ∧
      cs.map ConstInfo.name = (published ss).map refer ∧
      Spec.TypedEnvExt true pg policy (E,eqs) (cs.foldl Spec.Env.extend E,eqs) ∧
      Prefix M refer (after [] ss) D' (.legacy pg (cs.foldl Spec.Env.extend E) eqs) := by
  obtain ⟨cs,final,copies,result⟩ :=
    from_program (base := .legacy pg E eqs) unique free compatible permitted ordinary run
  exact ⟨cs,final,copies,copies.order,Spec.OrdinaryHistory.earlier copies.sequence,result⟩

end OriginalArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
