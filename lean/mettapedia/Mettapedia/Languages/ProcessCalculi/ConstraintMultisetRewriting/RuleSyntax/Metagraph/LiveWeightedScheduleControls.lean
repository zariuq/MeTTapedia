module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveWeightedSetReceive
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveCollectionBoundaries

/-!
# Controls for weight-sensitive scheduling

The receiver moves one of two equal outer atoms into a set whose
unweighted value does not change. The surviving root has weight five.
The existing set class rises from seven to nine. A distinct write may
read either location and affect neither. The raw scheduler sees the
same pair in every case.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.Controls

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Publication RulePositions RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues
open OuterCollectionMovement
open LiveCollectionBoundaries
open LiteralTakePlan (Plan)
open SetReceive (classCell)

def item := Pattern.apply "item" []
def full := Pattern.collection .hashSet [item] none
def room := Pattern.apply "room" [full]
def ready := Pattern.apply "ready" []
def marked := Pattern.apply "marked" []
def dst : Address Nat := (2,(CollectionWire.resolve room [0]).getD [])
def memberGrade := GradeKey.member dst (.memberClass item)

private theorem canonical_item : canon item = item := by simp [item,canon]

theorem member_key_exact : memberGrade = classCell dst item := by
  simp [memberGrade,classCell,canonical_item]
def carry (p : Pattern) := some p
def allow (_ _ _ : Pattern) : Bool := true
def arrive : Arrival := ⟨item,full⟩
theorem chooses : receive item carry allow item full .member = some arrive := by decide_cbv

def mark (i : Nat) : Plan Nat :=
  ⟨[((i,[]),wire ready)],[(.atTake 0,.output (i,[]),wire marked)]⟩

def rules : Rules Unit :=
  {clauses := (receivingRules item carry allow .member).clauses ∪ {(mark 3).clause}}

def authority : TracedFiringPolicy.Strategy Nat Unit where
  config := .pure ()
  descend := fun _ _ _ _ => .pure true
  contracts := fun _ _ _ => .pure true

def enter (permitted : Bool) : Checked.Item rules Unit :=
  receiveItem 0 dst (by decide +kernel) item carry allow .member
    (arr:=arrive) (value:=item) (before:=full) chooses (fun _ h => Or.inl h) authority
    (fun edit => .pure (match edit with | .erase _ => true | _ => permitted))

def signal (i : Nat) : Checked.Item rules Unit where
  plan := (mark i).prepare (Or.inr rfl) [.put (i,[]) (wire marked)]
    (by simp [mark,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed])
    (by simp [mark,Plan.selection,Plan.values,writes?,takeWrite,makeWrite])
  site := (i,[])
  policy := authority
  writer := fun _ => .pure true

abbrev Action := Fin 3

def choices (permitted : Bool) (i : Action) : Checked.Item rules Unit :=
  match i.1 with
  | 0 => enter permitted
  | 1 => signal 3
  | _ => signal 4

def source : Store Nat :=
  ⟨{0,1,2,3,4},fun i => match i with
    | 2 => wire room
    | 3 | 4 => wire ready
    | _ => wire item⟩

def grades : Space Nat GradeKey :=
  patch 0 [(.root 0,2),(.root 1,5),(memberGrade,7)]

def start : World Action GradeKey Nat := ⟨⟨[],source,[]⟩,grades,[]⟩

inductive Profile where | exact | lenient | unrelated
  deriving DecidableEq

def asks (p : Profile) (i : Action) : Query GradeKey Nat :=
  match i.1 with
  | 0 => SetReceive.queryAtClass 0 dst item 1
  | 1 =>
    match p with
    | .exact => .read memberGrade fun w => .pure (if w = 7 then some [] else none)
    | .lenient => .read memberGrade fun w => .pure (if 7 ≤ w then some [] else none)
    | .unrelated => .read (.root 1) fun w => .pure (if w = 5 then some [] else none)
  | _ => .pure (some [])

theorem receiver_query_exact (p : Profile) : asks p 0 = SetReceive.query 0 dst item 1 := by
  simp [asks,SetReceive.query,canonical_item]

def run (p : Profile) := JointRound.run (perform (choices true) (asks p)) start

def swap? (p : Profile) := certify (choices true) (asks p) start 0 1

local instance : DecidableEq Tree := Ground.structuralEq

/-- Check the actual published state: the source disappears, the equal
root survives with its own weight, and the room remains structurally
equal while its class gains weight. -/
theorem equal_set_changed_weight :
    (run .unrelated [0]).map (fun w => (
      (w.data.storage.read (0,[])).isNone,
      decide (w.data.storage.read (1,[]) = some (wire item)),
      decide (w.data.storage.read (2,[]) = some (wire room)),
      w.grades (.root 0),w.grades (.root 1),w.grades memberGrade)) =
      some (true,true,true,0,5,9) := by decide +kernel

/-- Both branches select the same physical firings. Reversing them
loses one successful result only when the guard reads the changed weight. -/
theorem raw_admission_misses_a_weight_conflict :
    Checked.certify (choices true) start.data 0 1 = true ∧
    (run .exact [1,0]).isSome = true ∧
    (run .exact [0,1]).isSome = false ∧
    swap? .exact = false ∧
    PrefixExchange.liveCertificate (perform (choices true) (asks .exact))
      (certify (choices true) (asks .exact)) start [1,0] [0] = none := by decide +kernel

/-- Keeping the Boolean guard true is not sufficient when the two read
words form part of the caller's observation. -/
theorem successful_orders_with_different_reads :
    (run .lenient [1,0]).map (fun w => w.log.lookup 1) = some (some [(memberGrade,7)]) ∧
    (run .lenient [0,1]).map (fun w => w.log.lookup 1) = some (some [(memberGrade,9)]) ∧
    swap? .lenient = false := by decide +kernel

private theorem agrees_on_unrelated :
    PrefixExchange.liveCertificate (perform (choices true) (asks .unrelated))
      (certify (choices true) (asks .unrelated)) start [0,1,2] [0,1,0] = some [2,1,0] := by decide +kernel

/-- Three executable exchanges certify reverse visitation in this case.
The theorem retains both stores and both multisets of labelled reads. -/
theorem unchanged_grade_allows_a_whole_word_exchange :
    (run .unrelated [0,1,2]).map observation = (run .unrelated [2,1,0]).map observation ∧
      (run .unrelated [2,1,0]).isSome = true :=
  ⟨certified_run (choices true) (asks .unrelated) agrees_on_unrelated,by decide +kernel⟩

/-- The receiving query has already authorized its two point assignments
but the physical writer refuses the destination. There is no successor
containing even just the source debit. -/
theorem late_denial_refuses_both_projections :
    (Mettapedia.Machines.ReadOnlyQuery.run start.grades (asks .unrelated 0)).answer.isSome = true ∧
    (perform (choices false) (asks .unrelated) start 0).isNone = true ∧
    (start.grades (.root 0),start.grades memberGrade) = (2,7) := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.Controls
