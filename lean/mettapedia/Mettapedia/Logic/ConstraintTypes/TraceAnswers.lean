module

public import Mettapedia.Logic.ConstraintTypes.Execution

/-! Finite answer words and answer provenance in a trace. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ConstraintTypes.Trace

variable {A B F E : Type}

def mapFault {G : Type} (label : F → G) : Trace A F E → Trace A G E
  | .done => .done
  | .answer value rest => .answer value (mapFault label rest)
  | .effect event rest => .effect event (mapFault label rest)
  | .fault error => .fault (label error)

theorem mapFault_keeps_answers {G : Type} (label : F → G) (trace : Trace A F E) :
    (mapFault label trace).answers = trace.answers := by
  induction trace <;> simp_all [mapFault, answers]

theorem mapFault_reads_fault {G : Type} (label : F → G) (trace : Trace A F E) :
    (mapFault label trace).terminalFault = trace.terminalFault.map label := by
  induction trace <;> simp_all [mapFault, terminalFault]

/-- Replace only a terminal fault, keeping the prefix of answers and effects.
The continuation decides which faults are suspensions and which stay final. -/
def continueFault (onFault : F → Trace A F E) : Trace A F E → Trace A F E
  | .done => .done
  | .answer value rest => .answer value (continueFault onFault rest)
  | .effect event rest => .effect event (continueFault onFault rest)
  | .fault reason => onFault reason

theorem continueFault_append_mapFault {G : Type} (onFault : F → Trace A F E)
    (label : G → F) (first : Trace A G E) (rest : Trace A F E)
    (settled : ∀ reason, onFault (label reason) = .fault (label reason)) :
    continueFault onFault ((first.mapFault label).append rest) =
    (first.mapFault label).append (continueFault onFault rest) := by
  induction first with
  | done => rfl
  | fault reason => exact settled reason
  | answer value _ ih => exact congrArg (Trace.answer value) ih
  | effect event _ ih => exact congrArg (Trace.effect event) ih

def ofAnswers : List A → Trace A F E
  | [] => .done
  | first :: rest => .answer first (ofAnswers rest)

theorem answers_append_ofAnswers (word : List A) (tail : Trace A F E) :
    (append (ofAnswers word) tail).answers = word ++ tail.answers := by
  induction word with
  | nil => rfl
  | cons first rest ih => simp [ofAnswers, append, answers, ih]

theorem effects_append_ofAnswers (word : List A) (tail : Trace A F E) :
    (append (ofAnswers word) tail).effects = tail.effects := by
  induction word with
  | nil => rfl
  | cons first rest ih => exact ih

theorem fault_append_ofAnswers (word : List A) (tail : Trace A F E) :
    (append (ofAnswers word) tail).terminalFault = tail.terminalFault := by
  induction word with
  | nil => rfl
  | cons first rest ih => exact ih

theorem mem_answers_of_append {left right : Trace A F E} {result : A} (present : result ∈ (left.append right).answers) :
    result ∈ left.answers ∨ result ∈ right.answers := by
  induction left with
  | done => exact Or.inr present
  | fault _ => exact (List.not_mem_nil present).elim
  | effect _ _ ih => exact ih present
  | answer head _ ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact Or.inl List.mem_cons_self
    · exact (ih later).imp (List.mem_cons_of_mem head) id

/-- Only a visited continuation can contribute an answer. The converse is
not unconditional: an earlier fatal continuation can prevent a visit. -/
theorem mem_answers_of_bind {trace : Trace A F E} {continuation : A → Trace B F E} {result : B}
    (found : result ∈ (trace.bind continuation).answers) :
    ∃ source ∈ trace.answers, result ∈ (continuation source).answers := by
  induction trace with
  | done | fault _ => exact (List.not_mem_nil found).elim
  | effect _ _ ih => exact ih found
  | answer head tail ih =>
    rcases mem_answers_of_append found with first | rest
    · exact ⟨head, List.mem_cons_self, first⟩
    · obtain ⟨source, present, leaves⟩ := ih rest
      exact ⟨source, List.mem_cons_of_mem _ present, leaves⟩

end Mettapedia.Logic.ConstraintTypes.Trace
