module

public import Mettapedia.Machines.MatchLoopScan
public import Mettapedia.Machines.TIsa.Questions.Images

/-!
# An indexed service for a loop using ordered pattern queries

Source answers are obtained by executing the ordinary choices and
returning their local frames. A reader can skip known losers and
reorder the remaining rows. A request for the first successful
activation uses source order when the index cannot establish a
singleton. A reader which cannot justify a projection can insist
on a singleton or decline the request altogether.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open OrderedPatternQuery

variable {Row A B Q : Type}

/-- Captured bindings are part of the question. Each occurrence
refines the same initial binding. -/
structure Request (Row A B : Type) where
  rows : List Row
  matcher : Matcher Row A
  seed : A
  want : Demand
  body : A → List B

namespace Request

def bindings (r : Request Row A B) :=
  memberAnswers r.matcher r.rows r.seed

def meaning (r : Request Row A B) : Result B :=
  observe r.want r.body (ScopedCommit.run
    (sourceBody r.matcher r.rows .done) r.seed ()).1

theorem meaning_eq (r : Request Row A B) :
    r.meaning = observe r.want r.body r.bindings := by
  rw [meaning, source_readout]
  rfl

end Request

/-- All restrictions are local to the space and bindings of this
request. The direct reader can be partial too. -/
structure Reader (r : Request Row A B) where
  keep : Row → Bool
  index : List Row
  probe : Row → Fit A
  direct : Row → Fit A
  skipped : ∀ i ∈ r.rows, keep i = false → r.matcher i r.seed = []
  visits : index.Perm (r.rows.filter keep)
  cheap : ∀ i ∈ index, Represents (probe i) (r.matcher i r.seed)
  ordered : ∀ i ∈ r.rows, Represents (direct i) (r.matcher i r.seed)

variable {r : Request Row A B}

theorem Reader.in_order (reader : Reader r) :
    (memberAnswers r.matcher reader.index r.seed).Perm r.bindings := by
  rw [Request.bindings, ← candidate_answers _ _ _ _ reader.skipped]
  exact reader.visits.flatMap_right _

/-- The singleton mode works even when the body can fail, including
for a Boolean observation that must then actually run the body. -/
def Reader.evaluate (reader : Reader r) (project : Bool) : Option (Result B) :=
  let q := if project then r.want else .one
  let selected := ask q reader.probe reader.direct reader.index r.rows
  selected.map fun a =>
    if project then resume r.want r.body a
    else observe r.want r.body a.toList

theorem Reader.exact_iff (reader : Reader r) {project : Bool} {v : Result B}
    (computed : reader.evaluate project = some v) :
    v = r.meaning ↔ (project = true → Permitted r.body r.bindings r.want) := by
  rw [Request.meaning_eq]
  obtain ⟨a, picked, rfl⟩ := Option.map_eq_some_iff.mp computed
  cases project with
  | true =>
    simp only [ite_true, forall_const]
    exact answered reader.cheap reader.ordered reader.in_order picked
  | false =>
    have one : r.bindings = a.toList :=
      ask_sound (q := .one) (hits := fun i => r.matcher i r.seed)
        reader.cheap reader.ordered reader.in_order picked
    simp [one]

/-- A service may refuse even to start, for example when it cannot
represent an operand. Each successful response still has to be exact. -/
structure Plan (r : Request Row A B) where
  reader : Reader r
  project : Bool
  valid : project = true → Permitted r.body r.bindings r.want

def service {requests : Q → Request Row A B}
    (plans : (q : Q) → Option (Plan (requests q))) (q : Q) : Option (Result B) :=
  (plans q).bind (fun p => p.reader.evaluate p.project)

theorem correct_service {requests : Q → Request Row A B}
    (plans : (q : Q) → Option (Plan (requests q))) :
    TIsa.Questions.Answers (fun q => (requests q).meaning) (service plans) := by
  intro q v got
  obtain ⟨plan, _, yes⟩ := Option.bind_eq_some_iff.mp got
  exact (plan.reader.exact_iff yes).mpr plan.valid

end Mettapedia.Machines.PreparedQuery
