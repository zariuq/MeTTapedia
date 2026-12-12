module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

/-!
# Ordered call enumeration

At each depth, enumerate rule occurrences in their given order and
visit every reply of each premise. Every finite walk appears at a
finite depth. A depth bound can exhaust work without exhausting a call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.Enumeration

variable {Request Value RuleId : Type}

abbrev Entries (Request Value RuleId : Type) := Request → List (RuleId × Body Request Value Empty)

def program (choose : Entries Request Value RuleId) : Program Request Value Empty RuleId where
  entry request id body := (id, body) ∈ choose request
  holds := Empty.elim

def bodyAnswers (call : Request → List Value) : Body Request Value Empty → List Value
  | .refuse | .fresh _ _ => []
  | .yield output => [output]
  | .check impossible _ => impossible.elim
  | .invoke question resume => (call question).flatMap (fun reply => bodyAnswers call (resume reply))

/-- Give each member its own call continuation and collect its reply.
The enclosing continuation sees the replies in member order. -/
def traverse {Member Reply : Type}
    (serve : Member → (Reply → Body Request Value Empty) → Body Request Value Empty) :
    List Member → (List Reply → Body Request Value Empty) → Body Request Value Empty
  | [], finish => finish []
  | member :: later, finish =>
    serve member (fun reply => traverse serve later (fun tail => finish (reply :: tail)))

theorem traverse_answers {Member Reply : Type}
    (call : Request → List Value)
    (serve : Member → (Reply → Body Request Value Empty) → Body Request Value Empty)
    (menu : Member → List Reply)
    (returns : ∀ member next, bodyAnswers call (serve member next) =
      (menu member).flatMap (fun reply => bodyAnswers call (next reply)))
    (members : List Member) (finish : List Reply → Body Request Value Empty) :
    bodyAnswers call (traverse serve members finish) =
      (members.foldr (fun member rest => (menu member).flatMap (fun reply => rest.map (reply :: ·))) [[]]).flatMap
        (fun replies => bodyAnswers call (finish replies)) := by
  induction members generalizing finish with
  | nil => simp [traverse]
  | cons member later ih =>
    simp only [traverse, returns, ih, List.foldr_cons, List.flatMap_assoc, List.flatMap_map]

def scan (choose : Entries Request Value RuleId) (call : Request → List Value) (request : Request) :
    List Value :=
  (choose request).flatMap (fun entry => bodyAnswers call entry.2)

/-- Replies to nonrecursive reads may be available at depth zero. Every
such reply still needs an entry that yields it in the call semantics. -/
def answersFrom (choose : Entries Request Value RuleId) (initial : Request → List Value) :
    Nat → Request → List Value
  | 0, request => initial request
  | depth+1, request => scan choose (answersFrom choose initial depth) request

def answersAt (choose : Entries Request Value RuleId) : Nat → Request → List Value :=
  answersFrom choose (fun _ => [])

private theorem body_evaluated {P : Program Request Value Empty RuleId} (call : Request → List Value)
    (child : ∀ q v, v ∈ call q → ∃ trace, Evaluation P (.call q) v trace)
    (body : Body Request Value Empty) (answer : Value) :
    answer ∈ bodyAnswers call body → ∃ trace, Evaluation P (.run body) answer trace := by
  induction body with
  | refuse | fresh => simp [bodyAnswers]
  | yield output =>
    intro found
    obtain rfl : answer = output := List.mem_singleton.mp found
    exact ⟨_, .yield _⟩
  | check impossible _ _ => exact impossible.elim
  | invoke question resume ih =>
    intro found
    obtain ⟨value, atCall, afterReturn⟩ := List.mem_flatMap.mp found
    obtain ⟨_, ran⟩ := child question value atCall
    obtain ⟨_, later⟩ := ih value afterReturn
    exact ⟨_, .invoke ran later⟩

theorem evaluated_of_mem_answersFrom (choose : Entries Request Value RuleId)
    (initial : Request → List Value)
    (read : ∀ q v, v ∈ initial q → ∃ id, (id, .yield v) ∈ choose q) (depth : Nat)
    (q : Request) (v : Value) :
    v ∈ answersFrom choose initial depth q → ∃ trace, Evaluation (program choose) (.call q) v trace := by
  induction depth generalizing q v with
  | zero =>
    intro found
    obtain ⟨_, entry⟩ := read q v found
    exact ⟨_, .enter entry (.yield _)⟩
  | succ depth ih =>
    intro found
    obtain ⟨⟨id, body⟩, atEntry, after_⟩ := List.mem_flatMap.mp found
    obtain ⟨_, ran⟩ := body_evaluated (answersFrom choose initial depth) ih body v after_
    exact ⟨_, .enter atEntry ran⟩

theorem evaluated_of_mem_answersAt (choose : Entries Request Value RuleId) (depth : Nat)
    (q : Request) (v : Value) :
    v ∈ answersAt choose depth q → ∃ trace, Evaluation (program choose) (.call q) v trace :=
  evaluated_of_mem_answersFrom choose _ (fun _ _ absent => False.elim (List.not_mem_nil absent)) depth q v

private def within (choose : Entries Request Value RuleId) (depth : Nat)
    (initial : Request → List Value)
    (control : Control Request Value Empty) (answer : Value) : Prop :=
  match control with
  | .call request => answer ∈ answersFrom choose initial depth request
  | .run body => answer ∈ bodyAnswers (answersFrom choose initial depth) body
  | .returned value => value = answer

private theorem evaluation_at {choose : Entries Request Value RuleId}
    (initial : Request → List Value)
    {focus : Control Request Value Empty} {answer trace}
    (evaluated : Evaluation (program choose) focus answer trace) :
    ∀ n, trace.length ≤ n → within choose n initial focus answer := by
  induction evaluated with
  | enter atEntry _ ih =>
    intro n bound
    cases n with
    | zero => simp at bound
    | succ depth =>
      have after_ := ih depth (by simpa using bound)
      exact List.mem_flatMap.mpr ⟨_, atEntry, after_⟩
  | @check guard _ _ _ _ _ _ => cases guard
  | invoke asked later first rest =>
    intro n bound
    simp only [List.length_cons, List.length_append] at bound
    exact List.mem_flatMap.mpr ⟨_, first n (by omega), rest n (by omega)⟩
  | fresh enabled _ _ _ _ _ => cases enabled
  | yield value => intro n bound; exact List.mem_singleton_self value
  | returned value => intro n bound; rfl

theorem evaluated_mem_answersAt {choose : Entries Request Value RuleId} {request : Request} {answer trace}
    (evaluated : Evaluation (program choose) (.call request) answer trace) {n : Nat}
    (bound : trace.length ≤ n) : answer ∈ answersAt choose n request :=
  evaluation_at _ evaluated n bound

theorem walk_iff_finite_answers_from (choose : Entries Request Value RuleId) (initial : Request → List Value)
    (read : ∀ q v, v ∈ initial q → ∃ id, (id, .yield v) ∈ choose q) (request : Request) (answer : Value) :
    (∃ trace, Walk (program choose) ⟨.call request, []⟩ trace ⟨.returned answer, []⟩) ↔
      ∃ n, answer ∈ answersFrom choose initial n request := by
  constructor
  · rintro ⟨trace, walk⟩
    exact ⟨trace.length, evaluation_at initial ((walk_iff _).mp walk) _ (Nat.le_refl _)⟩
  · rintro ⟨n, seen⟩
    obtain ⟨trace, run⟩ := evaluated_of_mem_answersFrom choose initial read n request answer seen
    exact ⟨trace, (walk_iff _).mpr run⟩

theorem walk_iff_finite_answers (choose : Entries Request Value RuleId) (request : Request) (answer : Value) :
    (∃ trace, Walk (program choose) ⟨.call request, []⟩ trace ⟨.returned answer, []⟩) ↔
      ∃ n, answer ∈ answersAt choose n request :=
  walk_iff_finite_answers_from choose _ (fun _ _ absent => False.elim (List.not_mem_nil absent)) request answer

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.Enumeration
