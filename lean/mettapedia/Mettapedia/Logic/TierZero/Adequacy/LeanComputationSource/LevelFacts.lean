module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpecializedOutput
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Level variables in a public declaration

Opening a file introduces the parameters one at a time. A level
comparison lists them by position. Both conventions supply exactly
the reflexive assumptions on the bound universe variables.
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

namespace LevelFacts

open Mettapedia.GSLT.LanguageDef
open ParametricSource (ParameterTerms)
open LogicRange (numbers)
open Ordinary (context params)
open Files (Names Issued)
open HeadLevels (origin localContext)
open LevelAgreement (parameters hypotheses)
open Mettapedia.Languages.Lean
open UnseenValues (headSays)

variable {N : Type} {n : Nat} {Γ : List (Ty H Empty)} {hs : Facts Judged (Names N) Γ}
    {old : DeclarationOrder.Library N}

def AllParameters (hs : Facts Judged (Names N) Γ) : Prop :=
  ∀ j, j ∈ hs ↔ ∃ x : Var Γ level, j = sameLevel (.var x) (.var x)

theorem inside (N : Type) (n : Nat) (x : Var (params n) level) :
    sameLevel (.var x) (.var x) ∈ context N n := by
  induction n with
  | zero => cases x
  | succ n ih =>
    cases x with
    | zero => exact List.mem_cons_self
    | succ y =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih y,rfl⟩)

theorem in_file (N : Type) (n : Nat) : AllParameters (context N n) := by
  intro j
  constructor
  · intro mem
    exact (HeaderFacts.start N n j mem).resolve_left (fun h => List.not_mem_nil h)
  · rintro ⟨x,rfl⟩
    exact inside N n x

variable (M : Places N)

theorem variable_at {i : Nat} (lt : i < n) :
    ∃ x : Var (LevelAgreement.context [] n) level,
      parameters (B := Names N) noParameters M [] n i = .var x := by
  obtain ⟨x,idx⟩ := (coding (A := Names N) numbers noParameters M).exists_variable
    (s := level) (Γ := LevelAgreement.context [] n) (i := i) (by
      rw [List.getElem?_map]
      simp [LevelAgreement.context,lt])
  refine ⟨x,(coding (A := Names N) numbers noParameters M).tree_injective ?_⟩
  refine (LevelAgreement.code_parameter _ _ _ _ _).trans ?_
  rw [LevelAgreement.positions,ite_eq_left lt,List.length_nil,Nat.zero_add]
  exact congrArg SignatureIndexedABT.Term.idx idx.symm

theorem in_scope (n : Nat) :
    AllParameters (localContext M [] (U := n) []) := by
  intro j
  constructor
  · intro mem
    obtain ⟨i,lt,rfl⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_right
      (fun h => List.not_mem_nil h))
    obtain ⟨x,h⟩ := variable_at M (List.mem_range.mp lt)
    refine ⟨x,?_⟩
    simp only [h]
    rfl
  · rintro ⟨x,rfl⟩
    exact List.mem_append_left _ (HeaderFacts.parameter M [] (by simp) x)

theorem exchange (old : DeclarationOrder.Library N)
    (all : AllParameters hs) {ts : Facts Judged (Names N) Γ} (other : AllParameters ts)
    (j : J (Names N) Γ) :
    From (Issued old) ⟨Γ,hs,j⟩ ↔ From (Issued old) ⟨Γ,ts,j⟩ :=
  ⟨HeaderFacts.extend_facts (fun {_} h => (other _).mpr ((all _).mp h)),
    HeaderFacts.extend_facts (fun {_} h => (all _).mpr ((other _).mp h))⟩

theorem order (n : Nat) : LevelAgreement.context (V := Empty) [] n = params n := by
  rw [Ordinary.params,List.append_nil]
  rfl

noncomputable def atScope (n : Nat) (e : LevelAgreement.context [] n = Γ) (u : VLevel) :
    T (Names N) Γ level :=
  e ▸ origin M [] n u

noncomputable abbrev read (n : Nat) := atScope M n (order n)

theorem zero (n : Nat) : read M n .zero = zeroAt noSorts := by
  have move {Γ : List (Ty H Empty)} (eq : LevelAgreement.context [] n = Γ) :
      atScope M n eq .zero = zeroAt noSorts := by
    subst Γ
    rfl
  exact move _

variable (C : GuardedPremises.Interpretation (Names N))

include C

theorem levels_at (old : DeclarationOrder.Library N) (e : LevelAgreement.context [] n = Γ)
    (all : AllParameters hs) {u v : VLevel} (left : u.WF n) (right : v.WF n) :
    From (Issued old) ⟨Γ,hs,sameLevel (atScope M n e u) (atScope M n e v)⟩ ↔ u ≈ v := by
  subst Γ
  rw [exchange old all (in_scope M n)]
  exact HeadLevels.levels M C [] (fun _ h => (List.not_mem_nil h).elim) left right

theorem levels (old : DeclarationOrder.Library N) {u v : VLevel} (left : u.WF n) (right : v.WF n) :
    From (Issued old) ⟨params n,context N n,sameLevel (read M n u) (read M n v)⟩ ↔ u ≈ v :=
  levels_at M C old (order n) (in_file N n) left right

end LevelFacts
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
