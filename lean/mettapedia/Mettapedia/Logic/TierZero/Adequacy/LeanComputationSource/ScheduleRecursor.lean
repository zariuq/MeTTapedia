module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleExamples
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantArity

/-!
# The eliminator still matters after reordering

Both choices for natural numbers permit the same article orders.
Their published recursors accept different numbers of universes,
even after the quotient, records and assumptions have been added.
The distinction is witnessed by reference typing itself.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open MixedArticleAgreement (publications)
open IndependentFamilies (Sequence)
open LeanDeclarations.Revised (family_iff)
open ReadbackTerms (Entered)
open SelectedSpine (Host)
open Execution (Checks)
open Lean4Lean (VLevel)

namespace CanonicalSchedule

noncomputable section

theorem published_record {t : Theory} {p : AxiomPolicy} {es : List Event} {e : Event}
    {ci : ConstInfo} (valid : t.Valid) (run : Sequence p t es) (used : e ∈ es)
    (member : ci ∈ LeanDeclarations.Revised.records t e) :
    (result t es).env.lookup ci.name = some ci := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem used
  obtain ⟨prior,later⟩ := Sequence.split.mp run
  obtain ⟨more,next⟩ := prior.grows valid
  cases later with
  | next step rest =>
    rw [← PublicationOrder.same_records more] at member
    have read := step.lookup_iff.mpr (.inl ⟨member,rfl⟩)
    rw [IndependentArticles.concat,result,List.foldl_cons,Event.next_eq]
    exact (rest.grows (step.step.preserves next).2).1.names.lookup read

def recursor : Bool → ConstInfo
  | true => Block.recInfo natDecl false 0
  | false => (Recursors.declared ⟨false,false,false,false,false⟩).record natDecl false 0

def arity (large : Bool) := if large then 1 else 0
abbrev name := Lean4Lean.recName natName
abbrev finalTheory (large : Bool) (xs : List Command) := result .empty (publications (actions large xs))

theorem recursor_name (large : Bool) : (recursor large).name = name := by cases large <;> rfl
theorem arity_record (large : Bool) : (recursor large).uvars = arity large := by cases large <;> rfl

theorem level_scope (large : Bool) :
    (recursor large).type.LevelWF (recursor large).uvars := by
  have block := (family_iff.mp ((numbers large).reference .standard)).1
  apply (block.recursors _ ?_).1
  cases large <;> exact List.mem_cons_self

variable {xs : List Command}

theorem reference (large : Bool) (ready : ordered [] xs = true) :
    Sequence .standard .empty (publications (actions large xs)) ∧
      Revision.History .standard (finalTheory large xs) := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Files.Names (Fin 8)))
  obtain ⟨source,built,_⟩ := accepted (Places.fin 8) separate large ready
  exact ⟨((agreement (Places.fin 8) separate large F xs).mp (source F)).1,built.exact_library.1⟩

theorem visible (large : Bool) (ready : ordered [] xs = true)
    (natural : Item.natural ∈ CanonicalSchedule.published xs) :
    (finalTheory large xs).visible.lookup name = some (recursor large) := by
  obtain ⟨run,history⟩ := reference large ready
  have used : event large .natural ∈ publications (actions large xs) := by
    rw [posted]
    exact List.mem_map_of_mem natural
  have member : recursor large ∈ LeanDeclarations.Revised.records .empty (event large .natural) := by
    cases large <;> exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
  have read := published_record Theory.init run used member
  rw [recursor_name] at read
  rw [Theory.visible,history.valid.revision]
  exact (Env.lookup_hideProofs read).trans (by cases large <;> rfl)

theorem recursor_iff {U : Nat} {Γ : List LocalDecl} {P : _root_.Lean.Name → Prop} {ls : List VLevel}
    (large : Bool) (ready : ordered [] xs = true) (natural : Item.natural ∈ CanonicalSchedule.published xs)
    (issued : Entered .introduced U P (finalTheory large xs) .safe Γ) :
    (∃ y T, Revision.Derives (finalTheory large xs) U .safe Γ (.const name ls) y T) ↔
      (∀ u ∈ ls, u.WF U) ∧ ls.length = arity large := by
  rw [ConstantArity.available (reference large ready).2 issued]
  have read := visible large ready natural
  constructor
  · rintro ⟨_,entry⟩
    obtain rfl := Option.some.inj (entry.seen.symm.trans read)
    exact ⟨entry.left,entry.arity.trans (arity_record large)⟩
  · rintro ⟨wf,size⟩
    have allowed : constAllowed .safe (recursor large) := by
      cases large <;> exact ⟨by nofun,by nofun⟩
    exact ⟨_,read,allowed,level_scope large,wf,wf,size.trans (arity_record large).symm,forall₂_equiv_refl _⟩

theorem different {ys : List Command} (left : ordered [] xs = true) (right : ordered [] ys = true)
    (first : Item.natural ∈ CanonicalSchedule.published xs)
    (second : Item.natural ∈ CanonicalSchedule.published ys) :
    finalTheory true xs ≠ finalTheory false ys := by
  intro same
  have large := visible true left first
  rw [same] at large
  have eq := congrArg ConstInfo.uvars (Option.some.inj (large.symm.trans (visible false right second)))
  exact Nat.one_ne_zero eq

theorem same_orders {N : Type} [DecidableEq N] {f : Item → N} (M : Places N)
    (one : Function.Injective f) (F : Host N) (xs : List Command) :
    Checks F .open [] (article f true xs) ↔ Checks F .open [] (article f false xs) :=
  (criterion M one true F xs).trans (criterion M one false F xs).symm

end
end CanonicalSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
