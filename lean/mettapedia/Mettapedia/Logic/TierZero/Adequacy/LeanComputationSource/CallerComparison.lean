module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerEquations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadComparison

/-!
# Comparing arbitrary applications of a recursor name

The declaration decides how to parse both universe vectors. At a
well-formed pair of vectors the source head judgment sees exactly
componentwise universe equivalence, including the motive precisely
when the policy exposes it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Mettapedia.OSLF.Binding (Var)
open FamilyFormation.WrittenOut
open Files (Names)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open ReadbackSpecialization (Agrees)
open RecursorSubstitution (Map apply under_apply)
open UnseenValues (expr)
open ScopedConstructors (Owners liftOwners)
open Determined (Telescope)
open CodedDerivations (Places)
open Ordinary (params)
open HeadLevels (spine)
open UnseenValues (head level)
open LevelTransport (assignment)
open PublicDirectory (Book)
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.MotiveTemplate (template)
open PublicPage (Page)
open Ordinary (From context)
open Files (Issued)
open DeclarationOrder (Library)
open UnseenValues (headSays)
open InductiveAdmission (declaration)
open RecursorAdmission (marking)
open JudgmentsWithProofs (exists_interpretation pageOf)
open FieldIndices.Scope (position)
open SpecializedOutput (typeQuestion ruleQuestion)
open UnseenValues (primitive saying convert)
open Spec
open ConstructorOrder (Slot)
open IssuedDirectory (arguments)
open CodedDerivations
open UnseenValues (sameLevel sameHead)
open QuotientMembers (member recursor)
open Spec.Recursors (Policy)

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {xs ys vs : List VLevel} {m l : VLevel} {j : Nat}

theorem decode {d : InductDecl} {p : Policy} (wf : HeadDirectory.Good U xs) (size : xs.length = p.arity d) :
    ∃ us m, xs = arguments p us m ∧ us.length = d.uvars ∧ HeadDirectory.Good U us ∧ m.WF U := by
  unfold arguments
  unfold Recursors.Policy.arity at size
  split at size
  · rename_i large
    simp only [large,ite_true]
    cases xs with
    | nil => cases size
    | cons h tail =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp wf
      exact ⟨tail,h,rfl,Nat.succ.inj size,rest,first⟩
  · rename_i small
    simp only [ite_eq_right small]
    exact ⟨xs,.zero,rfl,size,wf,trivial⟩

theorem elimination {g h : T (Names N) (params U) head} {x y : T (Names N) (params U) level} :
    From (Issued old) ⟨params U,context N U,
      sameHead (QuotientMembers.recursor (member g (position j)) x)
        (QuotientMembers.recursor (member h (position j)) y)⟩ ↔
      From (Issued old) ⟨params U,context N U,sameHead g h⟩ ∧
      From (Issued old) ⟨params U,context N U,sameLevel x y⟩ := by
  rw [HeadComparison.exact_at (ContextualAssumptions.initial N U),
    HeadComparison.exact_at (ContextualAssumptions.initial N U)]
  constructor
  · intro related
    cases related with
    | eliminate pair same =>
      cases pair with
      | former root => exact ⟨root,same⟩
  · exact fun ⟨root,same⟩ => .eliminate (.former root) same

theorem components (p : Policy) :
    List.Forall₂ (· ≈ ·) (arguments p us m) (arguments p vs l) ↔
      List.Forall₂ (· ≈ ·) us vs ∧
        MotiveSpecialization.target p m ≈ MotiveSpecialization.target p l := by
  unfold arguments MotiveSpecialization.target
  split
  · exact ⟨fun h => by cases h with | cons v w => exact ⟨w,v⟩,fun h => .cons h.2 h.1⟩
  · exact (and_iff_left (VLevel.equiv_def.mpr (fun _ => rfl))).symm

theorem valid_target (p : Policy) (valid : m.WF U) :
    (MotiveSpecialization.target p m).WF U := by
  unfold MotiveSpecialization.target
  split
  · exact valid
  · trivial

variable (known : Registered D a r.d page.policy) (inside : j < r.d.ntypes)
include known inside

theorem compare (old : Library N) (left : HeadDirectory.Good U us) (right : HeadDirectory.Good U vs) (first : m.WF U) (last : l.WF U) :
    From (Issued old) ⟨params U,context N U,sameHead
      ((D.scope M U).constantAt (r.d.recNameOf j) (arguments page.policy us m))
      ((D.scope M U).constantAt (r.d.recNameOf j) (arguments page.policy vs l))⟩ ↔
      a ∈ old.map Prod.fst ∧ List.Forall₂ (· ≈ ·)
        (arguments page.policy us m) (arguments page.policy vs l) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  rw [CallerLevels.recursor known U us m inside,CallerLevels.recursor known U vs l inside,components]
  exact (elimination (j := j) (g := owner M U a us) (h := owner M U a vs)
    (x := LevelFacts.read M U (MotiveSpecialization.target page.policy m))
    (y := LevelFacts.read M U (MotiveSpecialization.target page.policy l))).trans (by
      rw [owner,owner,RecursorHeads.agree M C left right,LevelFacts.levels M C old
        (valid_target _ first) (valid_target _ last)]
      simp only [true_and,and_assoc])

theorem compare_iff (old : Library N) (left : HeadDirectory.Good U xs) (right : HeadDirectory.Good U ys)
    (first : xs.length = page.policy.arity r.d) (last : ys.length = page.policy.arity r.d) :
    From (Issued old) ⟨params U,context N U,sameHead ((D.scope M U).constantAt (r.d.recNameOf j) xs)
      ((D.scope M U).constantAt (r.d.recNameOf j) ys)⟩ ↔
      a ∈ old.map Prod.fst ∧ List.Forall₂ (· ≈ ·) xs ys := by
  obtain ⟨us,m,rfl,_,a1,m1⟩ := decode left first
  obtain ⟨vs,l,rfl,_,a2,m2⟩ := decode right last
  exact compare known inside old a1 a2 m1 m2

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
