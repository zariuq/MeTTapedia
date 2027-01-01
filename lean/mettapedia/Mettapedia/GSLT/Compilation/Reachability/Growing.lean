module

public import Mettapedia.GSLT.Compilation.Reachability.Extensions
public import Mettapedia.GSLT.Compilation.Reachability.NormalForms
public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceLimits

/-!
# Continuing a search after a language extension

A queue contains names of equation classes. A representative lets us
translate such a name even if the new reader numbers classes differently.
All visited and pending states are candidates for another visit. In
particular, the source of a known step may have acquired a second step.

At a cut, previously reached states remain reachable and any reported
normal form is justified in the new language. At completion the entire
table agrees up to row order with a new search, including the list of
target occurrences in each row. Neither the order of discoveries nor
an old assertion of completeness is used to infer a negative answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open BottomUp.ReferenceSearch (Row Search)
open Relation

universe u v
variable {K : Type u} {J : Type v} {old new : RelationEnv} {A B : CoreLanguageDef}

variable {s t : Pattern}

/-- The fixed target of a diamond may be named by any of its
equivalent spellings. -/
theorem Extension.possible (h : Extension A B old new) (l : StepLabel)
    (known : (referenceStructure old A.presentation).sat Env.closed (.possibly l (.is t)) s) :
    (referenceStructure new B.presentation).sat Env.closed (.possibly l (.is t)) s := by
  obtain ⟨y,edge,object,eq⟩ := known
  exact ⟨y,h.step edge,object,h.conversion eq⟩

/-- A positive path proof, including its final membership test, can
be reused even before either search has finished. -/
theorem Extension.reach (h : Extension A B old new) {goals : List Pattern}
    (known : (referenceStructure old A.presentation).sat Env.closed (reachFormula goals) s) :
    (referenceStructure new B.presentation).sat Env.closed (reachFormula goals) s := by
  rw [sat_reachFormula] at known ⊢
  induction known with
  | goal member =>
    obtain ⟨t,hit,object,eq⟩ := member
    exact .goal ⟨t,hit,object,h.conversion eq⟩
  | step edge _ ih =>
    obtain ⟨⟨a,b⟩,taken⟩ := edge
    exact Mettapedia.OSLF.Framework.BackwardSearch.Reaches.step
      (span := HigherOrder.stepSpan (referenceStructure new B.presentation))
      ⟨(a,b),h.step taken⟩ ih

/-- A universal question needs a complete list *at the new stage*.
The diamond can reuse one old edge, but the box must cover all edges. -/
theorem Catalogue.must_iff {env : RelationEnv} {L : LanguageDef.Source}
    {q : EquationReading} (D : Catalogue env L J q)
    {budget : Nat} {l : StepLabel} (hs : IsState s) (ht : IsState t)
    (full : (D.next budget l (D.key s)).complete = true) :
    (referenceStructure env L {equations := q}).sat Env.closed (.necessarily l (.is t)) s ↔
      ∀ y ∈ (D.next budget l (D.key s)).targets, y = D.key t := by
  constructor
  · intro box y inRow
    obtain ⟨z,edge,rfl⟩ := (D.at_source _ hs y).mp ((D.valid budget l _).sound _ inRow)
    exact (D.same edge.2.1 ht).mpr (box z edge).2
  · intro all z edge
    refine ⟨edge.2.1.2,(D.same edge.2.1 ht).mp (all _ ?_)⟩
    exact (D.valid budget l _).covers full _ ⟨s,z,rfl,rfl,edge⟩

/-- The representative is stored with the state. It need not be the
first spelling enumerated by the equation catalogue. -/
structure Representatives {env : RelationEnv} {L : LanguageDef.Source}
    (C : Catalogue env L K) where
  term : K → Pattern
  state : ∀ s, IsState s → IsState (term (C.key s))
  key : ∀ s, IsState s → C.key (term (C.key s)) = C.key s

namespace Representatives

variable {C : Catalogue old A.presentation K} (r : Representatives C)
    (D : Catalogue new B.presentation J)

def translate (x : K) : J := D.key (r.term x)

/-- Every spelling of an old state gives the same new key. This is
derived from the declaration and provider inclusions. -/
theorem translate_key (h : Extension A B old new) (hs : IsState s) :
    r.translate D (C.key s) = D.key s := by
  have state := r.state s hs
  exact (D.same state hs).mpr (h.conversion ((C.same state hs).mp (r.key s hs)))

theorem forward (h : Extension A B old new) (l : StepLabel) (x y : K)
    (edge : C.move l x y) : D.move l (r.translate D x) (r.translate D y) := by
  obtain ⟨a,b,rfl,rfl,step⟩ := edge
  exact ⟨a,b,(r.translate_key D h step.1).symm,(r.translate_key D h step.2.1).symm,h.step step⟩

variable {work : Search K}

/-- Recomputing a complete row can never lose the target of an old
occurrence, even when the earlier row was incomplete. -/
theorem recorded (h : Extension A B old new) (oldRun : work.Valid (C.move .any) (C.key s))
    {x y : K} {row : Row K} (seen : (x,row) ∈ work.rows) (edge : y ∈ row.targets)
    {budget : Nat} (done : (D.next budget .any (r.translate D x)).complete = true) :
    r.translate D y ∈ (D.next budget .any (r.translate D x)).targets :=
  (D.valid budget .any _).covers done _ (r.forward D h .any x y ((oldRun.localStep _ seen).sound y edge))

variable [DecidableEq J]

/-- The old positive information supplies the entire starting queue.
No old step is appended to the list of occurrences of a fresh row. -/
def continueAt (budget visits : Nat) (work : Search K) : Search J :=
  Search.run (D.next budget .any) visits (work.reopen (r.translate D))

theorem seeded (h : Extension A B old new) (hs : IsState s)
    (oldRun : work.Valid (C.move .any) (C.key s)) :
    (work.reopen (r.translate D)).Valid (D.move .any) (D.key s) := by
  have v := oldRun.reopen (r.translate D) (r.forward D h .any)
  rw [r.translate_key D h hs] at v
  exact v

/-- The prior search may itself be unfinished, or the result of earlier
extensions. This invariant can be used again at the very next stage. -/
theorem valid (h : Extension A B old new) (hs : IsState s)
    (oldRun : work.Valid (C.move .any) (C.key s)) (budget visits : Nat) :
    (r.continueAt D budget visits work).Valid (D.move .any) (D.key s) :=
  (r.seeded D h hs oldRun).run (D.valid budget .any) visits

theorem retained {x : K} (seen : x ∈ work.found) (budget visits : Nat) :
    r.translate D x ∈ (r.continueAt D budget visits work).found :=
  Search.found_subset_run _ _ _ ((Search.mem_reopen _).mpr ⟨x,seen,rfl⟩)

theorem establishes (h : Extension A B old new) (hs : IsState s) (ht : IsState t)
    (oldRun : work.Valid (C.move .any) (C.key s)) {budget visits : Nat}
    (found : D.key t ∈ (r.continueAt D budget visits work).forms) :
    (referenceStructure new B.presentation).sat Env.closed (normalForm t) s := by
  obtain ⟨path,quiet⟩ := (r.valid D h hs oldRun budget visits).form found
  exact (D.sat_normalForm hs ht).mpr ⟨(D.path_iff hs ht).mp path,(D.quiet_iff ht).mp quiet⟩

/-- With the same local reader a rescan and a fresh search need the
same allowance of visits for completion. There is no termination premise. -/
theorem finishes (h : Extension A B old new) (hs : IsState s)
    (oldRun : work.Valid (C.move .any) (C.key s)) (budget visits : Nat) :
    (r.continueAt D budget visits work).finished = true ↔
      (D.evaluate budget visits s).finished = true :=
  (r.seeded D h hs oldRun).finishes_as_fresh rfl (D.valid budget .any) visits

theorem as_fresh (h : Extension A B old new) (hs : IsState s)
    (oldRun : work.Valid (C.move .any) (C.key s)) {budget visits : Nat}
    (done : (r.continueAt D budget visits work).finished = true) :
    (r.continueAt D budget visits work).rows.Perm (D.evaluate budget visits s).rows :=
  (r.seeded D h hs oldRun).rows_as_fresh rfl (D.valid budget .any) done

theorem forms_as_fresh (h : Extension A B old new) (hs : IsState s)
    (oldRun : work.Valid (C.move .any) (C.key s)) {budget visits : Nat}
    (done : (r.continueAt D budget visits work).finished = true) :
    (r.continueAt D budget visits work).forms.Perm (D.evaluate budget visits s).forms :=
  ((r.as_fresh D h hs oldRun done).filter (fun p : J × Row J => p.2.complete && p.2.targets.isEmpty)).map Prod.fst

/-- In particular, the search of the larger language answers its own
generated native normal-form question, for every target. -/
theorem decides (h : Extension A B old new) (hs : IsState s) (ht : IsState t)
    (oldRun : work.Valid (C.move .any) (C.key s)) {budget visits : Nat}
    (done : (r.continueAt D budget visits work).finished = true) :
    D.key t ∈ (r.continueAt D budget visits work).forms ↔
      (referenceStructure new B.presentation).sat Env.closed (normalForm t) s := by
  rw [(r.valid D h hs oldRun budget visits).form_iff done, D.path_iff hs ht, D.quiet_iff ht]
  exact (D.sat_normalForm hs ht).symm

end Representatives
end Mettapedia.GSLT.Compilation.Reachability
