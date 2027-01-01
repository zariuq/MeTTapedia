module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptOrder

/-!
# Joining commitments modulo the installed equations

The ordered comparison list contains both exterior boundaries and
each intermediate join. Conversion can change the representative
at a join but contributes no committed step. A nonempty list of
successful receipts gives the corresponding emitted trace.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

open ContextualReduction (segment)
open EvaluationScopedValues (scope)
open Route (observation)

variable {E : RelationEnv} {L : LanguageDef.Source} {X Y : Setoid Pattern}
    {x y : Pattern} {cs : List Call}

abbrev Pairs := List (Pattern × Pattern)

def Satisfies (X : Setoid Pattern) (ps : Pairs) :=
  ∀ p ∈ ps, X.r p.1 p.2

def checkPairs (test : Conversion X) : ∀ ps, Test (Satisfies X ps)
  | [] => known (fun _ m => nomatch m)
  | p :: ps => ((test p.1 p.2).both (checkPairs test ps)).via (by
      simp only [Satisfies,List.forall_mem_cons])

def changes : Pattern → Pattern → List Call → Pairs
  | x,y,[] => [(x,y)]
  | x,y,c :: cs => (x,c.start) :: changes c.finish y cs

def Joins (X : Setoid Pattern) (x y : Pattern) (cs : List Call) :=
  cs ≠ [] ∧ Satisfies X (changes x y cs)

def joins (test : Conversion X) (x y : Pattern) (cs : List Call) :
    Test (Joins X x y cs) :=
  (exactTest (cs ≠ [])).both (checkPairs test _)

theorem exact_join (h : Connects x y cs) (X : Setoid Pattern) : Joins X x y cs := by
  obtain ⟨nonempty,fit⟩ := h
  refine ⟨nonempty,?_⟩
  clear nonempty
  induction cs generalizing x with
  | nil =>
    cases Option.some.inj fit
    exact List.forall_mem_singleton.mpr (X.iseqv.refl _)
  | cons c cs ih =>
    obtain ⟨rfl,tail⟩ := cons_boundary fit
    exact List.forall_mem_cons.mpr ⟨X.iseqv.refl _,ih tail⟩

theorem Joins.more (h : Joins X x y cs) (larger : ∀ a b, X.r a b → Y.r a b) :
    Joins Y x y cs := ⟨h.1,fun p mem => larger _ _ (h.2 p mem)⟩

def Admitted (E : RelationEnv) (L : LanguageDef.Source) (c : Call) :=
  StepValid E L c.start c.proof c.finish (.equational (equivalentSetoid E L))

theorem trace (connected : Joins (equivalentSetoid E L) x y cs)
    (steps : ∀ c ∈ cs, Admitted E L c)
    (order : Nat → Bool) (frames : Control.FrameSet) :
    ContextualReduction.Trace
      (segment .equational order frames (ScopedContexts.compile E L))
      (cs.map observation) (scope x) (scope y) := by
  apply (ContextualReduction.trace_iff E L .equational order frames _ _ _).mpr
  refine ⟨y,?_,rfl⟩
  induction cs generalizing x with
  | nil => exact (connected.1 rfl).elim
  | cons c cs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp connected.2
    have fire := steps c List.mem_cons_self
    rw [List.map_cons]
    by_cases empty : cs = []
    · subst cs
      have last := List.forall_mem_singleton.mp tail
      exact .cons ⟨c.start,c.finish,first,.root ⟨c.proof,⟨rfl,rfl,rfl⟩,fire⟩,last⟩ (.nil _)
    · exact .cons ⟨c.start,c.finish,first,.root ⟨c.proof,⟨rfl,rfl,rfl⟩,fire⟩,
        (equivalentSetoid E L).iseqv.refl _⟩
        (ih ⟨empty,tail⟩ (fun _ m => steps _ (List.mem_cons_of_mem _ m)))

structure Obligations where
  covered : Bool
  equalities : Pairs

namespace Obligations

def empty : Obligations := ⟨true,[]⟩
def append (a b : Obligations) :=
  Obligations.mk (a.covered && b.covered) (a.equalities ++ b.equalities)

def valid (X : Setoid Pattern) (a : Obligations) := a.covered ∧ Satisfies X a.equalities

def check (test : Conversion X) (a : Obligations) : Test (a.valid X) :=
  (exactTest _).both (checkPairs test _)

theorem append_valid {a b : Obligations} :
    (a.append b).valid X ↔ a.valid X ∧ b.valid X := by
  simp only [valid,append,Bool.and_eq_true,Satisfies,List.forall_mem_append]
  exact and_and_and_comm

end Obligations

def bridge (r : Interpretation) (c : Call) : Obligations :=
  ⟨!r.phases.isEmpty,changes (r.term c.start) (r.term c.finish) (r.steps c)⟩

theorem bridge_iff (r : Interpretation) (c : Call) :
    (bridge r c).valid X ↔ Joins X (r.term c.start) (r.term c.finish) (r.steps c) := by
  simp [bridge,Obligations.valid,Joins,Interpretation.steps]

#print axioms trace
#print axioms bridge_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
