module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLicence
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From positional universes to a binding telescope

An application supplies arguments in declaration order. Opening the
nested binders consumes their innermost occurrences in the opposite
order. The permutation appears once at the publication boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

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

namespace LevelTransport

open Ordinary (params)
open Files (Names)
open UnseenValues (forAll forLevels)
open HeadInstantiation (Opens inContext openAt)
open ParametricSource (ParameterTerms)
open Articles (scheme)
open RecursorSubstitution (Map)
open FamilyIndices (R)
open Mettapedia.GSLT.LanguageDef
open LogicRange (numbers)

variable {N : Type} {n : Nat} {Γ : List (Ty H Empty)} {s : Ty H Empty}

abbrev index {Ω : List (Ty H Empty)} (x : Var Ω s) :=
  CommonABT.index (S := ParameterTerms Terms (Names Empty)) x

theorem bound (x : Var (params n) s) : index x < n := by
  have within := CommonABT.index_lt (S := ParameterTerms Terms (Names Empty)) x
  simpa only [Ordinary.params,List.append_nil,List.length_replicate] using within

theorem only (x : Var (params n) s) : s = level := by
  induction n with
  | zero => cases x
  | succ n ih =>
    cases x with
    | zero => rfl
    | succ y => exact ih y

def variableAt : ∀ (n i : Nat), i < n → Var (params n) level
  | 0,_,no => (Nat.not_lt_zero _ no).elim
  | Nat.succ _,0,_ => .zero
  | Nat.succ n,Nat.succ i,lt => .succ (variableAt n i (Nat.lt_of_succ_lt_succ lt))
termination_by structural n => n

theorem at_variable (i : Nat) (lt : i < n) :
    index (variableAt n i lt) = i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih i (Nat.lt_of_succ_lt_succ lt))

def reverse {N : Type} (n : Nat) : R (Names N) (params n) (params n) := by
  intro s x
  have inside := bound x
  obtain rfl := only x
  exact variableAt n (n - 1 - index x) (by omega)

theorem index_reverse {N : Type} (x : Var (params n) s) :
    index (reverse (N := N) n s x) = n - 1 - index x := by
  have inside := bound x
  obtain rfl := only x
  exact at_variable _ _

theorem twice {N : Type} (x : Var (params n) s) :
    reverse (N := N) n s (reverse (N := N) n s x) = x := by
  apply CommonABT.index_injective (S := ParameterTerms Terms (Names Empty))
  change index _ = index x
  rw [index_reverse,index_reverse]
  have lt := bound x
  omega

noncomputable section

/-- Slot zero is the first parameter of the caller and the last
bound variable of the telescope when read from the inside. -/
def publish (body : T (Names N) (params n) scheme) : Files.Says N :=
  forAll n (rename (reverse n) body)

def assignment (f : VLevel → T (Names N) Γ level) (ls : List VLevel)
    (n : Nat) : Map (Names N) (params n) Γ := by
  intro s x
  obtain rfl := only x
  exact f (ls[index x]?.getD .zero)

def image (f : VLevel → T (Names N) Γ level) (ls : List VLevel)
    (body : T (Names N) (params n) scheme) :=
  RecursorSubstitution.apply (assignment f ls n) body

end

theorem at_level (f : VLevel → T (Names N) Γ level) (ls : List VLevel) (x : Var (params n) level) :
    assignment f ls n level x = f (ls[index x]?.getD .zero) := rfl

theorem once (f : VLevel → T (Names N) Γ level) (ls : List VLevel) (l : VLevel)
    (body : T (Names N) (params (n+1)) scheme) :
    openAt (Mettapedia.OSLF.Binding.bind (liftSub (assignment f ls n) [level]) body) (f l) =
      image f (l :: ls) body := by
  unfold openAt inst image RecursorSubstitution.apply
  rw [bind_comp]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ body) ?_
  funext t x
  cases x with
  | zero => rfl
  | succ x =>
    obtain rfl := only (n := n) x
    exact inst_weaken (assignment f ls n _ x) (f l)

theorem open_all (f : VLevel → T (Names N) Γ level) (ls : List VLevel)
    (size : ls.length = n) (body : T (Names N) (params n) scheme) :
    Opens f (inContext Γ (forAll n body)) ls (image f ls body) := by
  induction ls generalizing n with
  | nil =>
    subst n
    change image f [] body = inContext Γ body
    unfold image RecursorSubstitution.apply inContext
    rw [← bind_var_eq_rename]
    refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ body) ?_
    funext s x
    cases x
  | cons l ls ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have prior := ih (Nat.succ.inj size) (forLevels body)
      exact ⟨_,prior,(once f ls l body).symm⟩


theorem sequence (f : VLevel → T (Names N) Γ level) (ls : List VLevel)
    (size : ls.length = n) (x : Var (params n) s) :
    assignment f ls.reverse n s (reverse (N := N) n s x) = assignment f ls n s x := by
  obtain rfl := only x
  rw [at_level,at_level,index_reverse]
  have lt := bound x
  rw [List.getElem?_reverse' (show n - 1 - index x + index x + 1 = ls.length by omega)]

theorem applied (f : VLevel → T (Names N) Γ level) (ls : List VLevel)
    (size : ls.length = n) (body : T (Names N) (params n) scheme) :
    Opens f (inContext Γ (publish body)) ls.reverse (image f ls body) := by
  have opened := open_all f ls.reverse (List.length_reverse.trans size) (rename (reverse n) body)
  have same : image f ls.reverse (rename (reverse n) body) = image f ls body := by
    unfold image RecursorSubstitution.apply
    rw [bind_rename]
    refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ body) ?_
    exact funext fun _ => funext (sequence f ls size)
  rw [same] at opened
  exact opened

variable (M : Places N)

theorem index_same {N : Type} {Ω : List (Ty H Empty)} (x : Var Ω s) :
    CommonABT.index (S := ParameterTerms Terms (Names N)) x = index x := by
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg Nat.succ ih

theorem recover_at (eq : LevelAgreement.context [] n = Γ) (x : Var Γ level) :
    LevelFacts.atScope M n eq (.param (index x)) = .var x := by
  subst Γ
  change LevelAgreement.parameters (B := Names N) noParameters M [] n (index x) = .var x
  have inside : index x < n := by
    have old := CommonABT.index_lt (S := ParameterTerms Terms (Names Empty)) x
    simpa only [LevelAgreement.context,List.nil_append,List.length_replicate] using old
  apply (coding (A := Names N) numbers noParameters M).tree_injective
  refine (LevelAgreement.code_parameter _ _ _ _ _).trans ?_
  rw [LevelAgreement.positions,ite_eq_left inside,List.length_nil,Nat.zero_add]
  exact congrArg SignatureIndexedABT.Term.idx (index_same (N := N) x).symm

theorem recover (x : Var (params n) level) :
    LevelFacts.read M n (.param (index x)) = .var x :=
  recover_at M (LevelFacts.order n) x

theorem identity (body : T (Names N) (params n) scheme) :
    image (LevelFacts.read M n) (VLevel.params n) body = body := by
  unfold image RecursorSubstitution.apply
  have original : assignment (LevelFacts.read M n) (VLevel.params n) n =
      (fun _ x => .var x) := by
    funext t x
    obtain rfl := only x
    rw [at_level]
    have read : (VLevel.params n)[index x]? = some (.param (index x)) := by
      simp [VLevel.params,bound x]
    rw [read]
    exact recover M x
  rw [original]
  exact Mettapedia.OSLF.Binding.bind_id body

theorem original (body : T (Names N) (params n) scheme) :
    Opens (LevelFacts.read M n) (inContext (params n) (publish body)) (VLevel.params n).reverse body := by
  have ok := applied (LevelFacts.read M n) (VLevel.params n) VLevel.params_length body
  rw [identity] at ok
  exact ok

end LevelTransport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
