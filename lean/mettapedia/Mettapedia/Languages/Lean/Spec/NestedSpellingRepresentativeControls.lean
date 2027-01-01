module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRepresentativeWalk
public import Mettapedia.Languages.Lean.Spec.NestedSpellingControls
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Controls for first use, capture, indices and metadata

Inspect both fields of the constructor after the traversal. Their
temporary heads select the recorded parameter terms. Reverse the
source order to distinguish first use from a preferred binder name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Examples

def selected (q : Book) : Expr → Option Term
  | .const n [] => do
    let row ← q.entries.find? (fun e => nameEqB n e.request.temporary)
    match row.written with
    | [a] => return a
    | _ => none
  | _ => none

def representatives (v : Revision) (left right : Argument) : Option (Term × Term) := do
  let src := source left right
  let c ← (declaredBodies src).head?
  let raw ← ((inputs current left right).source src c).toOption
  let (body,q) ← ((visit env src (issue env v 16) 0 raw).run {}).toOption
  match body with
  | .forallE A (.forallE B _) => return (← selected q A,← selected q B)
  | _ => none

def first : Term := .forallE (some (`x,.default)) (.const natName []) (.const `Across [])
def second : Term := .forallE (some (`y,.implicit)) (.const natName []) (.const `Across [])

theorem first_wins :
    representatives .v436 x (.pi `y .implicit) = some (first,first) ∧
    representatives .v436 (.pi `y .implicit) x = some (second,second) ∧
    representatives .v438 x (.pi `y .implicit) = some (first,second) ∧
    representatives .v438 (.pi `y .implicit) x = some (second,first) := by
  decide +kernel

/-- Discovery has one installed parameter and one independent index.
The source contributes one common parameter. Two additional binders
are local to the constructor. -/
def indexed : Env :=
  let ty := Expr.sort (.succ .zero)
  Check.extendN env (.inductInfo `Indexed 0 (.forallE ty (.forallE (.const natName []) ty))
    1 1 0 [`Indexed] [] false false false)

def withParameter : InductDecl :=
  let ty := Expr.sort (.succ .zero)
  ⟨0,[ty],[⟨`Across,.forallE ty ty,[],.succ .zero,[],none⟩]⟩

def piAt (domain param : Nat) : Term :=
  .forallE (some (`z,.default)) (.bvar domain) (.app (.const `Across []) (.bvar param))

def atIndex (arg : Term) (i : Nat) : Term :=
  .app (.app (.const `Indexed []) arg) (.bvar i)

theorem index_is_local (i : Nat) :
    query indexed withParameter 2 (atIndex (piAt 2 3) i) =
      .ok (some ⟨⟨`Indexed,[],[piAt 0 1]⟩,[.bvar i]⟩) := by rfl

theorem capture_refused :
    query indexed withParameter 2 (atIndex (piAt 0 3) 1) = .error .localParameter := by rfl

/-- A wrapper in function position is different from a wrapper
inside a parameter. The head of this raw application is not a
constant. Erasing before recognition exposes a different spine. -/
def hiddenHead : Term :=
  .app (.mdata [] (.const listName [.zero])) (.const `Across [])

theorem head_exposure :
    hiddenHead.visible = false ∧ query env (source x y) 0 hiddenHead = .ok none ∧
    occurrence env (source x y) 0 hiddenHead.erase =
      .ok (some ⟨⟨listName,[.zero],[.const `Across []]⟩,[]⟩) := by
  exact ⟨rfl,rfl,rfl⟩

def marked (a b : _root_.Lean.Name) : Raw :=
  .mdata ⟨[(a,.ofBool true),(b,.ofBool false)]⟩ (.const `Across [])

theorem ordered_metadata (v : Revision) :
    read ⟨v,.object⟩ [] 0 (marked `x `y) ≠ read ⟨v,.object⟩ [] 0 (marked `y `x) ∧
    read ⟨v,.archive⟩ [] 0 (marked `x `y) = read ⟨v,.archive⟩ [] 0 (marked `y `x) ∧
    read ⟨v,.archive⟩ [] 0 (marked `x `y) ≠ read ⟨v,.archive⟩ [] 0 (.const `Across []) := by
  cases v <;> decide +kernel

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Examples
