module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedSuffix
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedProjectionExample

/-!
# A projection stored between two scheduled components

The positive article publishes a projected implication before the
later scheduled declarations. It remains usable after those
declarations, including at a fresh universe vector. A single
out-of-range field ordinal is rejected with all names unchanged.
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
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open SelectedSpine (Host)
open Files (Names)
open Ordinary (context)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (publications)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs ys : List Command} {old : Library N} {i : N} {S : Files.Says N}
    {ci : ConstInfo} {n : Name} {F : Host N}

open FieldDefinition (entry typeAt)
open NaturalEntailment (backward)
open NatLitArith (litE)
open PrintedNames (used)

def insertLine (f : Key → N) (large : Bool) (xs ys : List Command) (i : N) (S : Files.Says N) :=
  (article f large xs ++ [.publish i S]) ++ article f large ys

def insertEntry (large : Bool) (xs ys : List Command) (ci : ConstInfo) :=
  (actions large xs ++ [.publish (.constant ci)]) ++ actions large ys

variable {k : Nat}

theorem projection (M : Places N) (labels : Labels D f (xs ++ ys))
    (support : published (xs ++ ys) ⊆ fourTopics) (good : ordered [] (xs ++ ys) = true)
    (record : Entry.standard .equivalence ∈ published xs)
    (numbers : Entry.standard .natural ∈ published xs)
    (place : Direct (directory f large (xs ++ ys) D) i n)
    (fresh : n ∉ vocabulary (xs ++ ys)) (legal : isQuotFamily n = false)
    (U number : Nat) (outside : 2 ≤ k) :
    let R := directory f large (xs ++ ys) D
    let events := insertEntry large xs ys (entry n U number 1)
    ∃ positive negative,
      used negative = used positive ∧
      Input M R f large (xs ++ ys) (xs ++ ys) (insertLine f large xs ys i positive) events [] ∧
      (∀ C : GuardedPremises.Interpretation (Names N),
        Presented C .open (insertLine f large xs ys i positive) ∧
        ¬ Presented C .open (insertLine f large xs ys i negative)) ∧
      ∀ V (ls : List VLevel), (∀ l ∈ ls, l.WF V) → ls.length = U → ∀ F : Host N,
        Comparison F (after [] (insertLine f large xs ys i positive)) (current events) V
          (R.book.scope M V) (context N V) (.const n ls)
          ((backward (litE number)).instL ls) ((typeAt number).instL ls) := by
  let R := directory f large (xs ++ ys) D
  have before : List.IsPrefix xs (xs ++ ys) := ⟨ys,rfl⟩
  have full : List.IsPrefix (xs ++ ys) (xs ++ ys) := ⟨[],List.append_nil _⟩
  have ready := prepare labels large
  have partialSupport : published xs ⊆ fourTopics := fun _ h => support (included before h)
  have old := (order [] xs ys).mp good |>.1
  have address : Direct (directory f large xs R) i n := by
    rw [ready.fixed _ before]
    exact place
  have clear : ¬ exportedNames xs n := by
    intro hit
    apply fresh
    rw [vocabulary,published_append,List.flatMap_append]
    exact List.mem_append_left _ (List.mem_append_left _ hit)
  obtain ⟨p,q,yes,_,same,_,both,query⟩ := projection_publication M
    (ready.prefix_labels before) partialSupport old record numbers address clear legal U number outside
  rw [ready.fixed _ before] at yes query
  have original := Input.scheduled_input M R f large (xs ++ ys) xs
  have binding : Binding M R (Active (current (actions large xs))) i p (entry n U number 1) :=
    ⟨place,U,yes⟩
  have added := original.publish binding (FieldDefinition.policy legal _ _ _) fresh
  refine ⟨p,q,same,added.append ys,?_,?_⟩
  · intro C
    refine ⟨(added.scheduled_suffix ready (.four large support) full C).mpr ⟨(both C).1,good⟩,?_⟩
    rw [insertLine,List.append_assoc]
    exact (both C).2 _
  · intro V ls wf size F
    obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (Names N)
    have earlier := query V ls wf size F
    have read : Comparison F (after [] (article f large xs ++ [.publish i p]))
        (current (actions large xs ++ [.publish (.constant (entry n U number 1))])) V
        (R.book.scope M V) (context N V) (.const n ls) ((backward (litE number)).instL ls)
        ((typeAt number).instL ls) := by
      rw [current_append,publications,publications,one,NameTransport.after_append]
      exact earlier
    exact (added.retained ready (.four large support) full good C (both C).1 read F).2

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
