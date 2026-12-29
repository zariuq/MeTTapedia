module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InductiveAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Inductive declarations in a library

Recover the conditions on each row at the point of publication.
Only the earlier library, the universe parameters, and the binders
of this block can contribute local evidence.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace InductiveFiles
open Articles (Policy publishing)
open Ordinary (params context)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open InductiveAdmission (declaration Method)
open ConstructorLookup (Row tableOfRows)
open ConstructorFields (Obligations Local)
open FormationSpine (Header wrap enter lift)
open Elimination (block whereAt)
open DeclaredFeatures (recTy)
open UnseenValues (forAll)
open Determined (Telescope)
open FieldFormation (among familyFree fieldFree)

variable {N : Type} {Γ : List (Ty H Empty)} {n : Nat}
  {old : Library N} {p : Policy} {K : Frame (Constructor.signature Terms Empty)}

theorem prior_lines : ∀ j, Issued old j →
    BlockFormation.Separate j ∧ familyFree j ∧ fieldFree j := by
  rintro _ ⟨_,_,rfl⟩
  exact ⟨⟨by nofun,by nofun⟩,by nofun,by nofun⟩

/-- Neither a universe parameter nor a declaration in the library can
introduce a family name of this block. -/
theorem levels (N : Type) (n : Nat) :
    ∀ a ∈ context N n, BlockFormation.Separate a ∧ Local a := by
  induction n with
  | zero => exact fun _ mem => (List.not_mem_nil mem).elim
  | succ n ih =>
    intro j h
    rcases List.mem_cons.mp h with rfl | rest
    · exact ⟨⟨by nofun,by nofun⟩,by nofun,.inl (by nofun)⟩
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp rest
    have old := ih a prior
    refine ⟨⟨old.1.blocks,old.1.rows⟩,old.2.noField,?_⟩
    rcases old.2.family with other | ⟨x,rfl⟩
    · exact .inl other
    · exact .inr ⟨.succ x,rfl⟩

variable (C : GuardedPremises.Interpretation (Names N))

/-- The permission to add a polymorphic inductive to the library.
Its recursor must exist in the exact prefix where the block is formed. -/
theorem allows_iff (l : T (Names N) (params n) level) (e : T (Names N) (params n) elimination)
    (r : T (Names N) (params n) recTy) (b : T (Names N) (params n) block) :
    Allows C p old (forAll n (declaration l e r b)) ↔
      InductiveAdmission.Needs (From (Issued old)) (context N n) l e r b :=
  (Ordinary.open_levels C _).trans
    (InductiveAdmission.declaration_iff Ordinary.issued_clear (Ordinary.context_clear n) _ _ _ _ _)

/-- The constructor information supplied at a row. Its head is a
variable of the full mutual context. The telescope can depend on that
context and on every previous field. -/
structure Family (K : Frame (Constructor.signature Terms Empty)) (Γ : List (Ty H Empty)) where
  head : Var Γ expr
  marker : Option Bool
  constructors : List (Telescope K Γ)

noncomputable def Family.row (f : Family K Γ) : Row K Γ :=
  ⟨f.marker,f.constructors.map (fun ts => ts.expression f.head)⟩

def Family.Checks (f : Family K Γ) (A : ClosedJudgment Judged K → Prop) (hs : Facts Judged K Γ)
    (l : T K Γ level) (e : T K Γ elimination) : Prop :=
  (f.marker.isSome → From A ⟨Γ,hs,EliminationTags.ask .bounded e⟩) ∧
  ∀ ts ∈ f.constructors, among (.var f.head) ∈ hs ∧ Obligations A hs f.head l e ts

theorem row_iff (f : Family (Names N) Γ) (hs : Facts Judged (Names N) Γ)
    (visible : ∀ j ∈ hs, Local j) (l : T (Names N) Γ level) (e : T (Names N) Γ elimination) :
    ConstructorFormation.RowReady (From (Issued old)) hs l e f.row ↔ f.Checks (Issued old) hs l e := by
  unfold ConstructorFormation.RowReady Family.row Family.Checks
  simp only [List.forall_mem_map]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro ts
  apply forall_congr'
  intro _
  exact ConstructorFields.telescope_iff (fun j h => (prior_lines j h).2) visible f.head l e ts

noncomputable def body (header : Header (Names N) (params n) Γ) (members : List (Family (Names N) Γ)) :=
  wrap header (whereAt noSorts (tableOfRows (members.map Family.row)))

def Checks (old : Library N) (l : T (Names N) (params n) level) (e : T (Names N) (params n) elimination)
    (r : T (Names N) (params n) recTy) (header : Header (Names N) (params n) Γ)
    (members : List (Family (Names N) Γ)) : Prop :=
  let hs := context N n
  let facts := enter header hs
  let v := lift header l
  let mode := lift header e
  let b := body header members
  FormationSpine.Ready (Issued old) header hs l ∧
    (∀ m ∈ members, m.Checks (Issued old) facts v mode) ∧
    From (Issued old) ⟨Γ,facts,sameLevel v v⟩ ∧
    From (Issued old) ⟨params n,hs,Elimination.ask l b e⟩ ∧
    Method (From (Issued old)) hs r b

theorem checks_iff (l : T (Names N) (params n) level) (e : T (Names N) (params n) elimination)
    (r : T (Names N) (params n) recTy) (header : Header (Names N) (params n) Γ)
    (members : List (Family (Names N) Γ)) :
    Allows C p old (forAll n (declaration l e r (body header members))) ↔
      Checks old l e r header members := by
  have safe := fun j h => (levels N n j h).1
  have visible := FormationSpine.visible header fun j h => (levels N n j h).2
  rw [allows_iff]
  unfold InductiveAdmission.Needs
  have first := FormationSpine.ordinary_iff (A := Issued old) (fun j h => (prior_lines j h).1)
    safe header l e (members.map Family.row)
  change From (Issued old) ⟨_,_,BlockFormation.formed l e (body header members)⟩ ↔ _ at first
  rw [first,List.forall_mem_map]
  simp only [Checks,and_assoc]
  refine and_congr_right (fun _ => and_congr ?_ Iff.rfl)
  exact forall_congr' fun f => forall_congr' fun _ => row_iff f _ visible _ _

section
variable [DecidableEq N] {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
  (M : Places N) {c : N} {xs ys : List (publishing N p).Step}

include C M

theorem in_file {l : T (Names N) (params n) level} {e : T (Names N) (params n) elimination}
    {r : T (Names N) (params n) recTy} {header : Header (Names N) (params n) Γ}
    {members : List (Family (Names N) Γ)} (h : Execution.Checks F p []
      (xs ++ .publish c (forAll n (declaration l e r (body header members))) :: ys)) :
    Checks (after [] xs) l e r header members :=
  (checks_iff C _ _ _ _ _).mp (DeclarationOrder.before_publish C M h)

/-- An unlisted parameter cannot impersonate the result type of a
nonempty constructor row. No suffix of the file can repair that. -/
theorem unlisted {l : T (Names N) (params n) level} {e : T (Names N) (params n) elimination}
    {r : T (Names N) (params n) recTy} {header : Header (Names N) (params n) Γ}
    {members : List (Family (Names N) Γ)} {f : Family (Names N) Γ}
    (mem : f ∈ members) (nonempty : f.constructors ≠ [])
    (missing : among (.var f.head) ∉ enter header (context N n)) :
    ¬ Execution.Checks F p []
      (xs ++ .publish c (forAll n (declaration l e r (body header members))) :: ys) := by
  intro file
  obtain ⟨ts,atRow⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact missing ((((in_file C M file).2.1 f mem).2 ts atRow).1)

end

end InductiveFiles
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
