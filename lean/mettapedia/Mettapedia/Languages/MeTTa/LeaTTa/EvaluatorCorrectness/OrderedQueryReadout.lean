module

public import Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.QueryOpBridge

@[expose] public section

namespace Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.QueryOpBridge

open Metta
open Metta.Minimal

/-- Items read at the original candidate counters, in order and with repetitions. -/
def orderedQueryItems (prev : Stack) (target : Atom) (incoming : Bindings)
    (counter : Nat) (candidates : List (Atom × Atom)) : List Item :=
  (candidates.zipIdx counter).flatMap fun (rule, index) =>
    queryOpItemsOfRule prev target incoming index rule

/-- The candidate fold leaves the world unchanged and advances the counter
even when the candidate supplies no result. -/
theorem queryOpFold_eq_orderedQueryItems (prev : Stack) (target : Atom) (incoming : Bindings)
    (candidates : List (Atom × Atom)) (acc : List Item) (st : St) :
    candidates.foldl (Metta.Minimal.queryOpFoldStep prev target incoming) (acc, st) =
      (acc ++ orderedQueryItems prev target incoming st.counter candidates,
        { st with counter := st.counter + candidates.length }) := by
  induction candidates generalizing acc st with
  | nil => simp [orderedQueryItems]
  | cons rule tail ih =>
      simp only [List.foldl_cons, Metta.Minimal.queryOpFoldStep, freshenRuleAvoiding_counter]
      rw [ih]
      simp [orderedQueryItems, List.append_assoc, Nat.add_assoc, Nat.add_comm (1 : Nat)]

/-- The final query observer keeps the ordered items, or the executable's
single fallback when all candidate rows are empty. -/
theorem queryOp_eq_orderedQueryItems (env : MinEnv) (st : St) (prev : Stack)
    (target : Atom) (incoming : Bindings) (head : isVariableHeaded target = false) :
    let candidates := candidatesW env st.world target
    let items := orderedQueryItems prev target incoming st.counter candidates
    queryOp env st prev target incoming =
      ((if items.isEmpty then [finItem prev notReducibleA incoming] else items),
       { st with counter := st.counter + candidates.length }) := by
  simp only [queryOp, head, Bool.false_eq_true, ↓reduceIte, queryOpFold_eq_orderedQueryItems,
    List.nil_append]
  split <;> rfl

example (prev : Stack) (target : Atom) (incoming : Bindings) (counter : Nat) (rule : Atom × Atom) :
    orderedQueryItems prev target incoming counter [rule, rule] =
      queryOpItemsOfRule prev target incoming counter rule ++
        queryOpItemsOfRule prev target incoming (counter + 1) rule := by
  simp [orderedQueryItems]

#print axioms queryOpFold_eq_orderedQueryItems
#print axioms queryOp_eq_orderedQueryItems

end Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.QueryOpBridge
