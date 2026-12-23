module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedStages
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Issued records for the two movement stages

The equation cites the installed declaration in the empty context.
The conditional step cites its own distinct declaration and uses
one scoped assumption at the exact presented guard. The off-index
raw row still needs a separate comparison against this guard.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Motion
open ModuleGrammar

variable (receiving : Bool)

def down : Motion.Query (theory receiving) :=
  ⟨0,.nil,[],.equation nat (succ zero) zero⟩

def guardQuery : Motion.Query (theory receiving) :=
  ⟨0,.nil,[guardCall receiving],.judgment (guardCall receiving)⟩

def ask : Motion.Query (theory receiving) :=
  ⟨0,.nil,[guardCall receiving],.step ⟨nat,zero⟩ ⟨nat,succ zero⟩⟩

def atDown : (theory receiving).Index := ⟨0,Nat.zero_lt_succ _⟩
def atAsk : (theory receiving).Index := ⟨1,by exact Nat.lt_succ_self 1⟩

def citeDown : Motion.Citation (theory receiving) := .site (atDown receiving) .nil [] ids
def citeAsk : Motion.Citation (theory receiving) := .site (atAsk receiving) .nil [guardCall receiving] ids
def citeGuard : Motion.Citation (theory receiving) := .assumption .nil [guardCall receiving] ⟨0,Nat.zero_lt_succ _⟩

def ready (c : Motion.Citation (theory receiving)) :=
  propose entry 10 (Motion.activate (theory receiving) c).obligations.checks

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem prepared :
    (ready receiving (citeDown receiving)).isSome ∧
    (ready receiving (citeAsk receiving)).isSome ∧
    (ready receiving (citeGuard receiving)).isSome := by
  cases receiving <;> (refine ⟨?_,?_,?_⟩ <;> kernel_reflexivity)

def ticket (c : Motion.Citation (theory receiving)) (ok : (ready receiving c).isSome) :
    Motion.Ticket (theory receiving) := ⟨c,(ready receiving c).get ok⟩

def equation : Motion.Record (theory receiving) :=
  [.enter (.inl (.inl (ticket receiving (citeDown receiving) (prepared receiving).1))),.test,.yield ()]

def firing : Motion.Record (theory receiving) :=
  [.enter (.inl (.inl (ticket receiving (citeAsk receiving) (prepared receiving).2.1))),.test,
    .push (guardQuery receiving),
    .enter (.inl (.inl (ticket receiving (citeGuard receiving) (prepared receiving).2.2))),.test,.yield (),
    .pop (),.yield ()]

def submitted (q : Motion.Query (theory receiving)) :=
  propose entry 10 ((theory receiving).declarations ++ q.requirements)

theorem boundaries :
    (submitted receiving (down receiving)).isSome ∧ (submitted receiving (ask receiving)).isSome := by
  cases receiving <;> (constructor <;> kernel_reflexivity)

def downCheck := (submitted receiving (down receiving)).get (boundaries receiving).1
def askCheck := (submitted receiving (ask receiving)).get (boundaries receiving).2

def issuedGuard (b : Bool) : Motion.Query (theory b) :=
  ⟨0,.nil,[guardCall b],.judgment ((guardCall b).atSub ids)⟩
theorem guard_eq (b : Bool) : issuedGuard b = guardQuery b := by
  exact congrArg (fun c : Call (sig b) 0 => Sequent.mk 0 .nil [guardCall b] (.judgment c))
    (show (guardCall b).atSub ids = guardCall b by
       apply congrArg (Call.mk _)
       funext i
       exact subst_ids _)

open Hosting.Premises
def examiner (b : Bool) := PathPremises.reader Motion.observe (Motion.source (theory b))
def first (b : Bool) := (firing b).take 2
def rest (b : Bool) := (firing b).drop 2
theorem enter (b : Bool) :
    ReturnReplay.replay (examiner b) #[] (fun _ _ => 1) (first b) ⟨.call (ask b),[]⟩ =
      some (⟨.run (.invoke (issuedGuard b) (fun _ => .yield ())),[]⟩,2) := by
  cases b <;> kernel_reflexivity
theorem after (b : Bool) :
    ReturnReplay.replay (examiner b) #[] (fun _ _ => 1) (rest b)
      ⟨.run (.invoke (guardQuery b) (fun _ => .yield ())),[]⟩ =
      some (⟨.returned (),[]⟩,6) := by
  cases b <;> kernel_reflexivity
theorem fired (b : Bool) : Motion.check (theory b) (ask b) (firing b) := by
  have finish := ReturnReplay.replay_append (examiner b) #[] (fun _ _ => 1)
    (first b) (rest b) ⟨.call (ask b),[]⟩
  rw [enter,guard_eq] at finish
  simp only [bind,Option.bind_some,after] at finish
  change ReturnReplay.replay _ _ _ (firing b) _ = some (⟨.returned (),[]⟩,8) at finish
  unfold Motion.check PathPremises.replay
  rw [show PathPremises.reader Motion.observe (Motion.source (theory b)) = examiner b from rfl,finish]

theorem accepted :
    Motion.accept (theory receiving) (down receiving) (downCheck receiving) (equation receiving) ∧
    Motion.accept (theory receiving) (ask receiving) (askCheck receiving) (firing receiving) := by
  refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨?_,fired receiving⟩⟩
  all_goals cases receiving <;> kernel_reflexivity

theorem swapped :
    Motion.check (theory receiving) (ask receiving) (equation receiving) = false ∧
    Motion.check (theory receiving) (down receiving) (firing receiving) = false := by
  cases receiving <;> (constructor <;> kernel_reflexivity)

theorem occurrences :
    Motion.Used (theory receiving) (down receiving) (atDown receiving) .nil [] ids ∧
    Motion.Used (theory receiving) (ask receiving) (atAsk receiving) .nil [guardCall receiving] ids := by
  have h := accepted receiving
  simp only [Motion.accept,Bool.and_eq_true] at h
  exact ⟨Motion.source_position (theory receiving) (rest := [.test,.yield ()])
      (h := (ready receiving (citeDown receiving)).get (prepared receiving).1) h.1.2,
    Motion.source_position (theory receiving) (rest := (firing receiving).tail)
      (h := (ready receiving (citeAsk receiving)).get (prepared receiving).2.1) h.2.2⟩

theorem derives :
    Motion.Derives (theory receiving) (down receiving) ∧ Motion.Derives (theory receiving) (ask receiving) :=
  ⟨((Motion.accept_iff ..).mp ⟨_,_,(accepted receiving).1⟩).2.2,
   ((Motion.accept_iff ..).mp ⟨_,_,(accepted receiving).2⟩).2.2⟩

#print axioms accepted
#print axioms occurrences
#print axioms swapped
#print axioms derives

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
