module

public import Mettapedia.Logic.TierZero.Adequacy.LeanScheduledArticle
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardSession

/-!
# Scheduling Lean's standard declarations

Equality, equivalence and nonemptiness are independent publications.
The continuation needs the three names and their correct meanings.
Each proposal records the particular revision of each family it read.
The logical use of a principle is checked separately from formation
of its statement under the open policy.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduledStandards

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table equality
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.Machines.ReadOnlyQuery (Agrees)
open Mettapedia.Machines.Step.AdmissionOrder (Search)
open Mettapedia.Machines.Step.ArticleSchedule
open Mettapedia.Languages.Lean.Spec (Revision)
open CodedDerivations
open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open Articles (Policy publishing admitted checked)
open ThreeFamilies (Symbol M Base Host equality existence equivalence)
open StandardQuestions (groups quotient choose sound propext beforeSound beforeChoice Roles)
open QuotientAdmission (u0)
open QuotientAgreement (answer)
open LogicSelection (positions)
open ScheduledArticle (Discharged interpret line)

inductive Ref where
  | eq (v : Revision)
  | iff (v : Revision)
  | nonempty (v : Revision)
  | quot (v : Revision)
  | ext
  | classes (v : Revision)
  | choice
  deriving DecidableEq

def key : Ref → Symbol
  | .eq _ => 0
  | .iff _ => 1
  | .nonempty _ => 2
  | .quot _ => 3
  | .ext => 4
  | .classes _ => 5
  | .choice => 6

noncomputable def meaning : Ref → Files.Says Symbol
  | .eq v => equality v
  | .iff v => equivalence v
  | .nonempty v => existence v
  | .quot v => quotient v
  | .ext => propext
  | .classes v => sound (answer v u0)
  | .choice => choose

abbrev Proposal := Offer Symbol Ref Symbol
abbrev Need := Obligation Symbol Ref
abbrev Entry := Packet Symbol Ref Symbol

def rows (xs : List Ref) : Library Symbol Ref := xs.map fun x => (key x,x)

/-- A missing dependency leaves the question open. -/
def read : List Ref → Search Symbol (Option Ref) (List Nat) Symbol
  | [] => .pure (some (.ok positions))
  | r :: rs => .read (key r) fun reply =>
    if reply = some r then read rs else .pure none

def propose (xs : List Ref) (r : Ref) : Proposal where
  origin := rows xs
  name := some (key r)
  statement := r
  visible := r
  mentions := xs.map key
  plan := read xs
  diagnostic := .pure none
  cap := xs.length
  budget := xs.length

def need (xs : List Ref) (r : Ref) : Need :=
  ⟨r,r,xs.map key,positions,rows xs⟩

def root (r : Ref) : Entry := (propose [] r, need [] r)
def batch (v : Revision) : List Entry := [root (.eq v),root (.iff v),root (.nonempty v)]

def initial (v : Revision) : List Ref := [.nonempty v,.iff v,.eq v]
def withQuot (v : Revision) := Ref.quot v :: initial v
def withExt (v : Revision) := Ref.ext :: withQuot v
def withSound (v : Revision) := Ref.classes v :: withExt v

def later (v : Revision) : List Proposal :=
  [propose (initial v) (.quot v),propose (withQuot v) .ext,
   propose (withExt v) (.classes v),propose (withSound v) .choice]

def needs (v : Revision) : List Need :=
  [need (initial v) (.quot v),need (withQuot v) .ext,
   need (withExt v) (.classes v),need (withSound v) .choice]

theorem root_ready (r : Ref) : request firstFact [] (root r).1 = some (root r).2 :=
  request_iff.mpr ⟨positions,rfl,rfl,by simp [root,propose],LogicSelection.before,
    (fun _ h => (List.not_mem_nil h).elim),rfl⟩

theorem batch_ready (v : Revision) : ∀ e ∈ batch v, request firstFact [] e.1 = some e.2 := by
  intro e h
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> apply root_ready

theorem separate (v : Revision) : (batch v).Pairwise Apart := by
  have rw : ∀ r : Ref, (root r).1.reads = [] := fun _ => rfl
  have tag : ∀ r : Ref, (root r).1.name = some (key r) := fun _ => rfl
  simp [batch,Apart,Spares,tag,rw,key]

theorem continuation (v : Revision) :
    prepare firstFact (finish [] ((batch v).map Prod.fst)) (later v) = some (needs v) := by
  have yes (xs : List Ref) (r : Ref) (fresh : (propose xs r).unused (rows xs))
      (ready : (propose xs r).candidate = some positions)
      (exactly : inputs (propose xs r).reads = rows xs) :
      request firstFact (rows xs) (propose xs r) = some (need xs r) := by
    refine request_iff.mpr ⟨positions,ready,fresh,?_,LogicSelection.before,?_,?_⟩
    · simp [propose,rows,Function.comp_def]
    · exact Mettapedia.Machines.ReadOnlyQuery.run_agrees _ _
    · rw [exactly]; rfl
  have q := yes (initial v) (.quot v) (by cases v <;> rfl) (by cases v <;> rfl) (by cases v <;> rfl)
  have e := yes (withQuot v) .ext (by cases v <;> rfl) (by cases v <;> rfl) (by cases v <;> rfl)
  have s := yes (withExt v) (.classes v) (by cases v <;> rfl) (by cases v <;> rfl) (by cases v <;> rfl)
  have c := yes (withSound v) .choice (by cases v <;> rfl) (by cases v <;> rfl) (by cases v <;> rfl)
  have cons {xs : List Ref} {r : Ref} {rest : List Proposal} {todo : List Need}
      (ok : request firstFact (rows xs) (propose xs r) = some (need xs r))
      (ready : prepare firstFact (rows (r :: xs)) rest = some todo) :
      prepare firstFact (rows xs) (propose xs r :: rest) = some (need xs r :: todo) := by
    rw [prepare,ok]
    simp only [Bind.bind,Option.bind_some]
    rw [show (propose xs r).next (rows xs) = rows (r :: xs) from rfl,ready]
    rfl
  exact cons q (cons e (cons s (cons c rfl)))

theorem discharge (F : Host) (C : GuardedPremises.Interpretation Base) (v : Revision) :
    ∀ x ∈ (batch v).map Prod.snd ++ needs v, Discharged meaning F .open x := by
  have act (xs : List Ref) (r : Ref)
      (inScope : ∀ c, c ∉ xs.map key → New c (meaning r))
      (yes : DeclarationOrder.Allows C .open (interpret meaning (rows xs)) (meaning r)) :
      Discharged meaning F .open (need xs r) :=
    ⟨inScope,.same _,ProgramSelection.returns (B := Base) M C F yes⟩
  obtain ⟨eq,iff,ne,quot⟩ := StandardSession.initial C v .open
  have all := DeclarationOrder.original C M (StandardSession.runs F v)
  simp only [DeclarationOrder.Ready, StandardSession.book, DeclarationOrder.tasks,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at all
  obtain ⟨_,_,_,_,he,hs,hc⟩ := all
  obtain ⟨_,_,_,⟨_,q⟩,⟨_,e⟩,⟨_,s⟩,⟨_,c⟩,_⟩ := StandardSession.in_scope v
  change ∀ x ∈ [need [] (.eq v),need [] (.iff v),need [] (.nonempty v),
      need (initial v) (.quot v),need (withQuot v) .ext,need (withExt v) (.classes v),
      need (withSound v) .choice], Discharged meaning F .open x
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨act _ _ ?_ eq, act _ _ ?_ iff, act _ _ ?_ ne, act _ _ q quot, act _ _ e he,
    act _ _ s hs, act _ _ c hc⟩
  · intro _ _; cases v <;> rfl
  · intro _ _; cases v <;> rfl
  · intro _ _; cases v <;> rfl

noncomputable def book (v : Revision) (order : List Entry) :=
  (order.map Prod.fst ++ later v).map (line meaning .open)

/-- Every arrival order yields a closed article in the source logic.
Formation alone would not answer the questions about the specific
principles requested by the client. -/
theorem arbitrary_order (F : Host) (C : GuardedPremises.Interpretation Base) (v : Revision)
    {order : List Entry} (perm : (batch v).Perm order) :
    Roles F v (answer v u0) ∧
    (∀ c, New c ((publishing Symbol .open).articleOf (book v order))) ∧
      DerivesWith (reconstructed logicText) Base C EqualityLaw
        ⟨[], [], checked Policy.open.term ((publishing Symbol .open).articleOf (book v order))⟩ :=
  ⟨StandardQuestions.roles F v,ScheduledArticle.article_after_reorder meaning F M C
    (prior := []) (a := []) rfl (batch_ready v) (separate v) perm
      (continuation v) (discharge F C v)⟩

/-- Three names in scope are insufficient. Changing the revision
under the same equality name invalidates the first dependent step. -/
theorem changed_revision :
    request firstFact (rows [.nonempty .v436,.iff .v436,.eq .v438])
        (propose (initial .v436) (.quot .v436)) = none ∧
    request firstFact (rows [.nonempty .v438,.iff .v438,.eq .v436])
        (propose (initial .v438) (.quot .v438)) = none := by
  constructor
  · apply changed_reply (n := 0) (answer := some (Ref.eq .v436))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · decide +kernel
  · apply changed_reply (n := 0) (answer := some (Ref.eq .v438))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduledStandards
