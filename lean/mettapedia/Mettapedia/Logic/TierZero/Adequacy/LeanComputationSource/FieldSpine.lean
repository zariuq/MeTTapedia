module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldArguments
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AtMotive
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionTrace
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the ordered arguments of a constructor

The head may already contain the parameters of a type. Only applications beyond this head count. Equal arguments at distinct indices retain both occurrences.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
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

namespace FieldSpine

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open AppliedFamily (appAt field)
open FieldArguments (lengthAt argumentAt lengths_exact picks_exact)
open Introductions (Clear)
open FieldIndices.Scope (position)
open scoped UnseenValues

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {J₀ : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
  {e b a : T B Ω expr} {n : T B Ω pos}

noncomputable section

def spine (b : T B Ω expr) (args : List (T B Ω expr)) := args.foldl (appAt noSorts) b

theorem snoc (b : T B Ω expr) (args : List (T B Ω expr)) (a : T B Ω expr) :
    spine b (args ++ [a]) = appAt noSorts (spine b args) a := by
  simp [spine]

theorem growth (b : T B Ω expr) (args : List (T B Ω expr)) :
    sizeOf b ≤ sizeOf (spine b args) := by
  induction args using List.reverseRecOn with
  | nil => exact Nat.le_refl _
  | append_singleton data x ih => rw [snoc]; exact ih.trans (Nat.le_of_lt (AtMotive.longer ..))

theorem nonempty (b : T B Ω expr) (args : List (T B Ω expr)) (a : T B Ω expr) :
    spine b (args ++ [a]) ≠ b := by
  rw [snoc]
  exact fun eq => (ne_of_lt ((growth b args).trans_lt (AtMotive.longer ..))) (congrArg sizeOf eq.symm)

theorem unique {xs ys : List (T B Ω expr)} (same : spine b xs = spine b ys) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    induction ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys y _ => exact (nonempty b ys y same.symm).elim
  | append_singleton xs x ih =>
    induction ys using List.reverseRecOn with
    | nil => exact (nonempty b xs x same).elim
    | append_singleton ys y _ =>
      rw [snoc,snoc] at same
      obtain ⟨prior,last⟩ := AtMotive.app_injective same
      rw [ih prior,last]

variable [DecidableEq V]

theorem count (b : T B Ω expr) (xs : List (T B Ω expr)) :
    From J₀ ⟨Ω,hs,lengthAt noSorts b (spine b xs) (position xs.length)⟩ := by
  induction xs using List.reverseRecOn with
  | nil => exact lengths_exact.generate (pageOf logicText).derivesBy_closed (.start b)
  | append_singleton xs x ih =>
    rw [snoc,List.length_append,List.length_singleton]
    exact lengths_exact.generate (pageOf logicText).derivesBy_closed (.next _ _ _ _ ih)

theorem at_position (b : T B Ω expr) (xs : List (T B Ω expr)) (a : T B Ω expr)
    (ys : List (T B Ω expr)) :
    From J₀ ⟨Ω,hs,argumentAt noSorts b (spine b (xs ++ a :: ys)) (position xs.length) a⟩ := by
  induction ys using List.reverseRecOn with
  | nil =>
    rw [snoc]
    exact picks_exact.generate (pageOf logicText).derivesBy_closed (.last _ _ _ _ (count b xs))
  | append_singleton ys y ih =>
    rw [← List.cons_append,← List.append_assoc,snoc]
    exact picks_exact.generate (pageOf logicText).derivesBy_closed (.before _ _ _ _ _ ih)

def Size (q : Query Judged B) : Prop :=
  ∀ b e n, q.conclusion = lengthAt noSorts b e n →
    ∃ xs, e = spine b xs ∧ n = position xs.length

def Hit (q : Query Judged B) : Prop :=
  (∀ j ∈ q.hypotheses, Clear (judgment% "length") j) → ∀ b e n a, q.conclusion = argumentAt noSorts b e n a →
    ∃ xs ys, e = spine b (xs ++ a :: ys) ∧ n = position xs.length

theorem recovered (clean : ∀ j, J₀ j → Clear (judgment% "length") j)
    (quiet : ∀ j ∈ hs, Clear (judgment% "length") j)
    (proof : From J₀ ⟨Ω,hs,lengthAt noSorts b e n⟩) :
    ∃ xs, e = spine b xs ∧ n = position xs.length := by
  refine lengths_exact.induct clean Size ?_ proof quiet rfl b e n rfl
  intro q step
  cases step with
  | start =>
    intro _ _ b e n same
    cases same
    exact ⟨[],rfl,rfl⟩
  | next _ _ a _ given =>
    intro free _ b e n same
    cases same
    obtain ⟨xs,eq,index⟩ := given.2 free rfl _ _ _ rfl
    rw [eq,index]
    refine ⟨xs ++ [a],(snoc ..).symm,?_⟩
    rw [List.length_append,List.length_singleton]
    rfl

theorem picked (clean : ∀ j, J₀ j → Clear (judgment% "length") j ∧ Clear (judgment% "argument") j)
    (quiet : ∀ j ∈ hs, Clear (judgment% "length") j ∧ Clear (judgment% "argument") j)
    (proof : From J₀ ⟨Ω,hs,argumentAt noSorts b e n a⟩) :
    ∃ xs ys, e = spine b (xs ++ a :: ys) ∧ n = position xs.length := by
  refine picks_exact.induct (fun _ h => (clean _ h).2) Hit ?_ proof
    (fun _ h => (quiet _ h).2) rfl (fun _ m => (quiet _ m).1) b e n a rfl
  intro q step
  cases step with
  | last _ _ _ x given =>
    intro free _ sizes b e n a same
    cases same
    obtain ⟨xs,eq,index⟩ := recovered (fun _ h => (clean _ h).1) sizes given.1
    rw [eq,index]
    exact ⟨xs,[],(snoc ..).symm,rfl⟩
  | before _ _ d _ _ given =>
    intro free _ sizes b e n a same
    cases same
    obtain ⟨xs,ys,eq,index⟩ := given.2 free rfl sizes _ _ _ _ rfl
    rw [eq,index]
    refine ⟨xs,ys ++ [d],?_,rfl⟩
    rw [← List.cons_append,← List.append_assoc,snoc]

abbrev Separated (x : J B Ω) :=
  Clear (judgment% "length") x ∧ Clear (judgment% "argument") x

theorem lookup (clean : ∀ j, J₀ j → Separated j) (quiet : ∀ j ∈ hs, Separated j)
    (b : T B Ω expr) (args : List (T B Ω expr)) (i : Nat) (a : T B Ω expr) :
    From J₀ ⟨Ω,hs,argumentAt noSorts b (spine b args) (position i) a⟩ ↔
      args[i]? = some a := by
  constructor
  · intro step
    obtain ⟨xs,ys,eq,index⟩ := picked clean quiet step
    have place := ProjectionTrace.positions index
    rw [unique eq,place,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  · intro hit
    obtain ⟨lt,atIndex⟩ := List.getElem?_eq_some_iff.mp hit
    have parts := List.take_append_drop i args
    rw [List.drop_eq_getElem_cons lt,atIndex] at parts
    have proof := at_position (J₀ := J₀) (hs := hs) b (args.take i) a (args.drop (i+1))
    rw [List.length_take_of_le (Nat.le_of_lt lt),parts] at proof
    exact proof

open ProjectionInputs (selection project record)
open ConstructorLookup (eta)
open Articles (name)
variable {S A : T B Ω expr} {Y : T B (expr :: Ω) expr}
    {owner : T B Ω name} {k : T B Ω pos} {z : T B Ω eta}

theorem changed (clean : ∀ j, J₀ j → Separated j) (quiet : ∀ j ∈ hs, Separated j)
    (b : T B Ω expr) {x y : T B Ω expr} (different : x ≠ y) :
    ¬ From J₀ ⟨Ω,hs,argumentAt noSorts b (spine b [x,y]) first y⟩ :=
  fun proof => different (Option.some.inj ((lookup clean quiet b [x,y] 0 y).mp proof))

theorem duplicate (b x : T B Ω expr) :
    From J₀ ⟨Ω,hs,argumentAt noSorts b (spine b [x,x]) first x⟩ ∧
    From J₀ ⟨Ω,hs,argumentAt noSorts b (spine b [x,x]) (following first) x⟩ :=
  ⟨at_position b [] x [x],at_position b [x] x []⟩

theorem permits_first (head : From J₀ ⟨Ω,hs,record S owner k z b (field A Y)⟩)
    (e : T B Ω expr) :
    From J₀ ⟨Ω,hs,selection S owner k e first b A⟩ :=
  ProjectionSteps.selection_steps.generate (pageOf logicText).derivesBy_closed
    (.recordField _ _ _ _ _ _ _ _ _ head
      (ProjectionTrace.plain_of_walk (.here .absolute)))

theorem compute_first (head : From J₀ ⟨Ω,hs,record S owner k z b (field A Y)⟩)
    (a : T B Ω expr) (args : List (T B Ω expr))
    (typed : From J₀ ⟨Ω,hs,convert (spine b (a :: args)) (spine b (a :: args)) S⟩) :
    From J₀ ⟨Ω,hs,convert (project owner k first (spine b (a :: args))) a A⟩ :=
  FieldArguments.compute typed (permits_first head _) (at_position b [] a args)

end

end FieldSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
