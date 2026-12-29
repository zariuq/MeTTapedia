module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleArity
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedBoundary

/-!
# A raw presentation of Nonempty.rec and its unique interpretation

The arithmetic family is unnecessary for this phenomenon. The
nonemptiness recursor also permits a level expression at its hidden
motive position. A selected raw question can therefore have no
literal spelling, even after an article whose named comparisons
permit unconditional readback.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open DeclarationOrder (after)
open Files (Issued)
open Ordinary (From params context)
open NameCoverage (Active)
open Lean4Lean (VLevel)
open ValueWords (reading)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {a : N} {g : Subject} {ci : ConstInfo} {U other : Nat} {us : List VLevel}
    {Ω : List (Ty H Empty)}

open ReadbackScope (Reads)
open ValueWords (Word)
open SelectedSpine (TermAt Host)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open CodedDerivations

variable {P : Name → Prop} {x y A : Expr} {w : TermAt N Ω} {F : Host N}

open UnseenValues (const sameHead)

variable {j : Nat} {b : Graph} {u : VLevel}

abbrev nonemptyRecursor :=
  (Recursors.declared Group.existence.features).record Group.existence.request.d false 0

variable [DecidableEq N] (M : Places N) (D : Index N) (labels : Labels D f xs)
    (large : Bool) (good : ordered [] xs = true) (used : Entry.standard .existence ∈ published xs)
    (valid : u.WF U)
include labels good used valid

theorem alternate :
    let root := (directory f large xs D).book.scope M U
    let old := after [] (article f large xs)
    let n := nonemptyRecursor.name
    let x := Expr.const n [u]
    let A := nonemptyRecursor.type.instL [u]
    ∃ k w, FixedTarget.Form U root n [u] k ∧ root.write A = some w ∧
      From (Issued old) ⟨params U,context N U,sameHead (root.constantAt n [u]) k⟩ ∧
      (∀ F : Host N, Selected F (Issued old)
        ⟨params U,context N U,convert (const (root.constantAt n [u])) (const k) w⟩) ∧
      (¬ ∃ y, Reads U (exportedNames xs) root (const k) y) ∧
      (∀ other y, Word M other U (exportedNames xs) root (const k) y ↔ y = x) ∧
      Revision.Derives (finalTheory large xs) U .safe [] x x A ∧
      ∀ F : Host N, Question M D f large xs U x x A F := by
  intro root old n x A
  let g := Subject.standard .existence
  have family : subject large (.standard .existence) = some g := rfl
  have known := registered large D labels.distinct good used family
  have entry : nonemptyRecursor ∈ g.request.records :=
    List.mem_append_right _ List.mem_cons_self
  have scope : HeadDirectory.Good U [u] := List.forall_mem_singleton.mpr valid
  have atZero := PublishedNames.recursor_at g.distinct (j := 0) (by exact Nat.zero_lt_succ 0)
  have display := known.call atZero M U [u] .zero
  change _ = BlockEnvironment.denote _ (LevelFacts.read M U .zero) _ at display
  rw [LevelFacts.zero] at display
  have fixed : (directory f large xs D).book.target (f (key (.standard .existence))) 0 = .fixed :=
    known.placement 0
  have issued := certified large good used (ci := nonemptyRecursor) entry scope rfl
  have seen := signature M D labels.distinct good large issued
  obtain ⟨k,w,form,printed,same,raw,no⟩ := FixedTarget.alternative (P := exportedNames xs)
    (c := n) (us := [u]) (ls := [u]) M fixed display seen
  have proof : Revision.Derives (finalTheory large xs) U .safe [] x x A :=
    .constDF issued.seen issued.safe issued.levels scope scope rfl issued.same
  refine ⟨k,w,form,printed,same,fun F => ContextualAnswer.run M F raw,no,?_,proof,?_⟩
  · intro other y
    rw [exported_names large good]
    have active : Active (finalTheory large xs) n := ⟨_,issued.seen,issued.safe⟩
    have read : Word M other U (Active (finalTheory large xs)) root (const k) x :=
      .name active scope form
    exact ⟨fun alt => alt.unique read (labels.separates large good M U),fun eq => eq.symm ▸ read⟩
  · intro F
    rw [Question,exported_names large good]
    obtain ⟨a,b,t,left,right,ty,all⟩ := canonical_words M D labels good large
      (.start (fun _ => rfl)) (P := Active (finalTheory large xs)) .initial proof
    exact ⟨a,b,t,left,right,ty,all F⟩

theorem no_exact_table (other : Nat) :
    let R := account M D f large xs U
    ¬ MixedDirectory.Table R (reading R other) := by
  intro R exactAt
  have scope : HeadDirectory.Good U [u] := List.forall_mem_singleton.mpr valid
  have entry : nonemptyRecursor ∈ LeanDeclarations.Revised.records .empty
      (event large (.standard .existence)) := List.mem_append_right _ List.mem_cons_self
  have ref := certified large good used entry scope rfl
  have published := signature M D labels.distinct good large ref
  obtain ⟨_,_,_,line,_⟩ := published
  have initial := ContextualAssumptions.initial N U
  have read := line.read M initial (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  obtain ⟨route,ctx⟩ := telescope M D labels good large (.start (fun _ => rfl))
    (P := Active (finalTheory large xs)) .initial other
  obtain ⟨_,_,_,strict⟩ := exactAt.entries (ordered_lines large labels.distinct good)
    (entries M D labels.distinct good large U) route ctx read
  obtain ⟨k,_,_,_,same,_,never,_⟩ := alternate M D labels large good used valid
  obtain ⟨_,well,_,right⟩ := strict.levels same
  rw [exported_names large good] at never
  exact never ⟨_,ReadbackEntries.spelled well strict.active right⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
