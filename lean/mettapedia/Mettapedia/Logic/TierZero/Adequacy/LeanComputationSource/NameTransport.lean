module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.UsingChoice
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NameEmbedding
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Transporting a contribution into a larger name space

The scope check is independent of the chosen host. New names in the
receiving library cannot occur in an embedded contribution.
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

namespace NameTransport

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub_nil)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act)
open GuardedPremises (unit empty)
open Files (Names Issued)
open Ordinary (From from_iff)
open OriginalArticle (Steps)
open DeclarationOrder (Library Allows Ready tasks after)
open Articles (Policy publishing admitted issued)
open Execution (Checks)
open RelativeArticle (Host)

variable {K L : Type}

noncomputable section

abbrev imageOf (f : K → L) : OpenAssignment (Names K).arity (Names L).arity [] :=
  NameEmbedding.image f

abbrev move (f : K → L) (S : Files.Says K) : Files.Says L := termIn (imageOf f) S

def relocate (f : K → L) (old : Library K) : Library L :=
  old.map fun e => (f e.1, move f e.2)

variable {old : Library K} {S : Files.Says K} {p : Policy} (f : K → L)

theorem names (old : Library K) :
    (relocate f old).map Prod.fst = (old.map Prod.fst).map f := by
  simp only [relocate,List.map_map]
  rfl

theorem issued_image (c : K) (S : Files.Says K) :
    readIn (imageOf f) (issued (constant c) S) =
      issued (constant (f c)) (move f S) := by
  let η := imageOf f
  let ρ := unit (Names L) (Δ := [])
  let κ := empty (Names L) (Δ := [])
  have eq := congrArg (fun ρ' => issued (act η ρ' κ (constant c)) (act η ρ' κ S))
    (weakenSub_nil ρ)
  exact eq

theorem question (p : Policy) (S : Files.Says K) :
    readIn (imageOf f) (admitted p.term S) = admitted p.term (move f S) := by
  let η := imageOf f
  let ρ := unit (Names L) (Δ := [])
  let κ := empty (Names L) (Δ := [])
  exact (congrArg (fun ρ' => admitted (act η ρ' κ p.term) (act η ρ' κ S))
    (weakenSub_nil ρ)).trans (congrArg (admitted · (act η ρ κ S)) (Articles.policy_read η ρ κ p))

theorem reads (j : Files.Closed (Names K)) (line : Issued old j) :
    From (Issued (relocate f old)) ⟨[],[],readIn (imageOf f) j⟩ := by
  obtain ⟨pair,member,rfl⟩ := line
  rw [issued_image]
  have present : Issued (relocate f old) (issued (constant (f pair.1)) (move f pair.2)) :=
    ⟨_,List.mem_map_of_mem member,rfl⟩
  have found := HeadLevels.line (hs := []) (Ω := []) present
  rwa [← moved_closed (unit _) _,SuppliedJudgments.moved_unit] at found

theorem allowed (A : GuardedPremises.Interpretation (Names K))
    (B : GuardedPremises.Interpretation (Names L)) (input : Allows A p old S) :
    Allows B p (relocate f old) (move f S) := by
  have result := (pageOf logicText).derivesBy_read (.equality _ _) (imageOf f)
    (reads f) ((from_iff A _).mpr input)
  exact (from_iff B _).mp ((congrArg (fun j => From (Issued (relocate f old)) ⟨[],[],j⟩)
    (question f p S)).mp result)

variable [DecidableEq K] [DecidableEq L]

theorem scope (one : Function.Injective f)
    (valid : (publishing K p).Over (old.map Prod.fst) (s := (publishing K p).entry) S) :
    (publishing L p).Over ((relocate f old).map Prod.fst)
      (s := (publishing L p).entry) (move f S) := by
  rw [names]
  exact NameEmbedding.scoped_map f one S valid

omit [DecidableEq K] [DecidableEq L] in
theorem available (one : Function.Injective f) {i : K} (absent : i ∉ old.map Prod.fst) :
    f i ∉ (relocate f old).map Prod.fst := by
  rw [names]
  intro used
  obtain ⟨j,prior,eq⟩ := List.mem_map.mp used
  exact absent (one eq ▸ prior)

/-- Only external requests and publications belong to the article.
Intermediate lemmas are absent from this relation on both sides. -/
inductive Across (f : K → L) : Steps K p → Steps L p → Prop
  | empty : Across f [] []
  | publish {ss us} (c : K) (S : Files.Says K) :
      Across f ss us → Across f (.publish c S :: ss) (.publish (f c) (move f S) :: us)
  | require {ss us} (S : Files.Says K) :
      Across f ss us → Across f (.require S :: ss) (.require (move f S) :: us)

variable {f} {ss : Steps K p} {us vs : Steps L p}

theorem unique (a : Across f ss us) (b : Across f ss vs) : us = vs := by
  induction a generalizing vs with
  | empty => cases b; rfl
  | publish c S _ ih =>
    cases b with
    | publish _ _ more => exact congrArg (List.cons _) (ih more)
  | require S _ ih =>
    cases b with
    | require _ more => exact congrArg (List.cons _) (ih more)

theorem final_library (a : Across f ss us) (old : Library K) :
    after (relocate f old) us = relocate f (after old ss) := by
  induction a generalizing old with
  | empty => rfl
  | publish c S _ ih => exact ih ((c,S)::old)
  | require _ _ ih => exact ih old

theorem arrange (places : Places L) (one : Function.Injective f)
    (A : GuardedPremises.Interpretation (Names K)) (G : Host L)
    (formed : (publishing K p).Scoped (old.map Prod.fst) ss)
    (input : Ready A p (tasks old ss)) :
    ∃ us, Across f ss us ∧ Checks G p (relocate f old) us := by
  obtain ⟨B⟩ := exists_interpretation (Names L)
  induction ss generalizing old with
  | nil => exact ⟨[],.empty,.empty⟩
  | cons step ss ih =>
    cases step with
    | «lemma» => exact formed.elim
    | require S =>
      rw [tasks,Ready,List.forall_mem_cons] at input
      obtain ⟨us,labels,run⟩ := ih formed.2 input.2
      exact ⟨_,.require S labels,.require (scope f (p := p) one formed.1)
        (ProgramSelection.uses places B G (allowed f A B input.1)) run⟩
    | publish i S =>
      rw [tasks,Ready,List.forall_mem_cons] at input
      obtain ⟨us,labels,run⟩ := ih (old := (i,S)::old) formed.2 input.2
      exact ⟨_,.publish i S labels,.publish (available f one formed.1.1)
        (scope f (p := p) one formed.1.2) (ProgramSelection.uses places B G (allowed f A B input.1))
        (.same _) run⟩

/-- The receiving checker uses the original statements in a larger
name space. All readable results depend only on the chosen embedding,
even if the sender kept only shortened proof bodies. -/
theorem transfer (a : Places K) (b : Places L) (one : Function.Injective f)
    {F : Host K} (G : Host L) (ordered : (old.map Prod.fst).Nodup)
    (input : Checks F p old ss) :
    ∃ us, Across f ss us ∧ Checks G p (relocate f old) us ∧
      after (relocate f old) us = relocate f (after old ss) := by
  obtain ⟨A⟩ := exists_interpretation (Names K)
  obtain ⟨formed,ready⟩ := (RelativeSelection.at_prefix a A F ordered).mp input
  obtain ⟨us,named,run⟩ := arrange b one A G formed ready
  exact ⟨us,named,run,final_library named old⟩

/-- Promote a checked request to a named result. The exact negative
test is on the enlarged receiving library, including earlier results
of other workers. No reference in the claim is rewritten to a new name. -/
theorem name_result (a : Places K) (b : Places L) (one : Function.Injective f)
    {F : Host K} (G : Host L) (ordered : (old.map Prod.fst).Nodup)
    (test : Checks F p old [.require S]) {now : Library L}
    (keep : relocate f old ⊆ now) (n : L) :
    Checks G p now [.publish n (move f S)] ↔ n ∉ now.map Prod.fst := by
  constructor
  · intro h
    exact (DeclarationOrder.scoped_steps h).1.1
  · intro missing
    obtain ⟨us,related,sent,_⟩ := transfer a b one G ordered test
    have same := unique related (.require S .empty)
    subst us
    have accepted := (Independent.rebase sent keep).mpr (by intro _ h; cases h)
    cases accepted with
    | require good used _ => exact .publish missing good used (.same _) .empty

theorem after_append (xs ys : Steps L p) (old : Library L) :
    after old (xs ++ ys) = after (after old xs) ys := by
  induction xs generalizing old with
  | nil => rfl
  | cons h xs ih =>
    cases h with
    | «lemma» | require => exact ih old
    | publish c S => exact ih ((c,S)::old)

/-- A new name in a larger frame is available without guessing a spare
name in the contributor's original frame. -/
theorem fresh_result (a : Places K) (b : Places L) (one : Function.Injective f)
    {F : Host K} (G : Host L) (input : Checks F p [] ss)
    (test : Checks F p (after [] ss) [.require S]) (n : L) (fresh : ∀ i, f i ≠ n) :
    ∃ us, Across f ss us ∧ Checks G p [] (us ++ [.publish n (move f S)]) ∧
      after [] (us ++ [.publish n (move f S)]) = (n,move f S) :: relocate f (after [] ss) := by
  obtain ⟨us,labels,run,final⟩ := transfer a b one G (old := []) List.nodup_nil input
  change Checks G p [] us at run
  change after [] us = _ at final
  have allowed := name_result a b one G
    (RelativeSelection.ordered_after (old := []) List.nodup_nil input) test (List.Subset.refl _) n
  have valid : Checks G p (after [] us) [.publish n (move f S)] := by
    rw [final,allowed,names]
    rintro h
    obtain ⟨i,_,same⟩ := List.mem_map.mp h
    exact fresh i same
  refine ⟨us,labels,RelativeSelection.splice b (old := []) List.nodup_nil run valid,?_⟩
  rw [after_append,final]
  rfl

end

end NameTransport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
