module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedComparison
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleNames
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text

/-!
# A comparison whose right endpoint has no exact spelling

The fixed target of a small recursor is zero. Comparing the head
with itself permits a new target written as the maximum of two
zeroes. The new head represents the same constant. No expression
in the printer's domain reproduces that right endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation.WrittenOut (T noSorts)
open UnseenValues (head level zeroAt)
open Files (Names)
open QuotientMembers (member recursor)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Spec

namespace FixedTarget

noncomputable section

variable {N : Type} {Γ : List (Ty H Empty)} {U : Nat} {f : T (Names N) Γ head}
    {m : T (Names N) Γ level} {c : Name} {ls : List VLevel}

open CodedDerivations (Places)
open PublicDirectory (Book)
open HeadLevels (spine)
open FieldIndices.Scope (position)
open Ordinary (params)

variable {D : Book N} {M : Places N} {a : N} {j : Nat} {us : List VLevel} {u : VLevel}

open Ordinary (From context)
open Files (Issued)
open HeadComparison (Related)
open UnseenValues (sameHead const)

variable {k : T (Names N) Γ head}

open ReadbackScope (Reads)
open UnseenValues (convert)
open JudgmentsWithProofs (exists_interpretation)
open CodedDerivations
open DeclarationOrder (Library)

variable {old : Library N} {A : Expr} {P : Name → Prop}

theorem alternative (M : Places N)
    (mode : D.target a j = .fixed)
    (printed : (D.scope M U).constantAt c ls = recursor
      (member (spine (LevelFacts.read M U) a us) (position j)) (zeroAt noSorts))
    (seen : MixedAnswers.Imported old (D.scope M U) (context N U) c ls ls A) :
    let root := D.scope M U
    ∃ k w, Form U root c ls k ∧ root.write A = some w ∧
      From (Issued old) ⟨params U,context N U,sameHead (root.constantAt c ls) k⟩ ∧
      From (Issued old) ⟨params U,context N U,convert (const (root.constantAt c ls)) (const k) w⟩ ∧
      ¬ ∃ x, Reads U P root (const k) x := by
  intro root
  obtain ⟨w,z,ty,hdr,eq⟩ := seen
  have initial := ContextualAssumptions.initial N U
  have read := hdr.read M initial (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  have both := HeadComparison.related initial
    (eq.read M initial (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
  rw [printed] at both
  let v : VLevel := .max .zero .zero
  have valid : v.WF U := ⟨trivial,trivial⟩
  have equal : VLevel.zero ≈ v := VLevel.equiv_def.mpr (fun _ => rfl)
  have zero := LevelFacts.zero M U
  have fixed := (Layout.start D M U).fixed zero mode us
  let g := member (spine (LevelFacts.read M U) a us) (position j)
  let k := recursor g (LevelFacts.read M U v)
  have same : From (Issued old)
      ⟨params U,context N U,sameHead (root.constantAt c ls) k⟩ := by
    unfold root
    rw [printed]
    cases both with
    | eliminate base _ =>
      obtain ⟨I⟩ := exists_interpretation (Names N)
      have levels := (LevelFacts.levels M I old (u := .zero) (n := U) trivial valid).mpr equal
      rw [zero] at levels
      exact (Related.eliminate base levels).compare
  refine ⟨k,w,.omitted printed fixed valid equal rfl,ty,same,
    HeadInstantiation.constant_step read same,?_⟩
  rintro ⟨x,term⟩
  have slots : ScopeReflection.Slots root := by
    intro i w bad
    cases bad
  cases ScopeReflection.render slots term.levels term.names term.word with
  | name _ _ printedRight =>
    have collision := fixed.here printedRight
    rw [← zero] at collision
    have impossible := HeadDirectory.levels M valid (m := .zero) trivial collision
    exact (by decide : VLevel.max .zero .zero ≠ .zero) impossible

open BranchSchedule
open DeclarationOrder (after)

abbrev smallRecursor := (Recursors.declared Revision.HistoryControls.plain).record
  Revision.Controls.natSmall.d false 0

theorem small [DecidableEq N] {f : Key → N} {xs : List Command}
    (M : Places N) (D : Index N) (one : Distinct f xs) (good : ordered [] xs = true)
    (used : Entry.standard .natural ∈ published xs) (U : Nat) (P : Name → Prop) :
    let root := (directory f false xs D).book.scope M U
    let old := after [] (article f false xs)
    let n := smallRecursor.name
    ∃ k w, Form U root n [] k ∧ root.write (smallRecursor.type.instL []) = some w ∧
      From (Issued old) ⟨params U,context N U,sameHead (root.constantAt n []) k⟩ ∧
      From (Issued old) ⟨params U,context N U,convert (const (root.constantAt n [])) (const k) w⟩ ∧
      ¬ ∃ x, Reads U P root (const k) x := by
  let g := Subject.standard .small
  have family : subject false (.standard .natural) = some g := rfl
  have known := registered false D one good used family
  have supply := at_family M D one good (ordered_lines false one good) used family
  have member : smallRecursor ∈ g.request.records :=
    List.mem_append_right _ List.mem_cons_self
  have valid : HeadDirectory.Good U [] := by simp [HeadDirectory.Good]
  have atZero := Revision.PublishedNames.recursor_at g.distinct (j := 0) (by exact Nat.zero_lt_succ 0)
  have display := known.call atZero M U [] .zero
  change _ = BlockEnvironment.denote _ (LevelFacts.read M U .zero) _ at display
  rw [LevelFacts.zero] at display
  have mode : (directory f false xs D).book.target (f (key (.standard .natural))) 0 = .fixed :=
    known.placement 0
  exact alternative M mode (us := []) display ((supply.records member valid valid rfl rfl).mpr .nil)

end
end FixedTarget
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
