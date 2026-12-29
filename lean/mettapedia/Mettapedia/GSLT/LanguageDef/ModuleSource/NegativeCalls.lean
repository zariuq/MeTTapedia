module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode

/-!
# Negative calls in a declaration telescope

The call `not J(a)` names a new judgment on the inputs of `J`. Resolve
that name from the selected declarations before inferring any signatures
for external relations. Otherwise a misspelling can be mistaken for an
empty relation. A premise beneath a binder, a local assumption or a
collection test asks the same judgment in its own local context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.NegativeCalls

open ParametricDecode (Hypothesis Judgment)
open Judgments.Notation (denialName denied?)
open LbnfDecode (Decode)
open Parametric (Sorts Scheme)

mutual
def asked {S : Type} : Hypothesis S → List String
  | .call c => (denied? c.head).toList
  | .fresh _ _ body | .assuming _ body => askedIn body
  | .each _ _ p => asked p
  | .absent .. | .proving .. => []
termination_by structural p => p

def askedIn {S : Type} : List (Hypothesis S) → List String
  | [] => []
  | p :: ps => asked p ++ askedIn ps
termination_by structural ps => ps
end

theorem askedIn_eq {S : Type} (ps : List (Hypothesis S)) : askedIn ps = ps.flatMap asked := by
  induction ps <;> simp [askedIn, *]

/-- Take one copy per requested judgment. Declarations with no negative
calls require no change to the signature. -/
def additions {α : Type} (head : α → String) (copy : α → α)
    (decls : List α) (names : List String) : Decode (List α) := do
  names.eraseDups.mapM fun j => do
    let some d := decls.find? (fun h => head h == j)
      | throw s!"not asks an undeclared judgment {j}"
    return copy d

def inputs {H : Sorts} (j : Scheme H Judgment) : Scheme H Judgment :=
  ⟨j.names,j.distinct,⟨⟨denialName j.body.form.label,j.body.form.inputs,[]⟩,.ordinary⟩⟩

theorem inputs_only {H : Sorts} (j : Scheme H Judgment) :
    (inputs j).body.form.inputs = j.body.form.inputs ∧
      (inputs j).body.form.outputs = [] ∧ (inputs j).names = j.names := ⟨rfl,rfl,rfl⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.NegativeCalls
