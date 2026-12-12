module

public import Mettapedia.Languages.Lean.Declarations.Profile
public import Mettapedia.Languages.Lean.Declarations.Reader
public import Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveMeTTaData

public meta import Mettapedia.Languages.Lean.Declarations.Profile
public meta import Mettapedia.Languages.Lean.Declarations.Reader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveMeTTaData

@[expose] public section

/-!
# Dependent law fields retain their binding and erasure information

An algebraic structure's universally quantified law must remain a proposition
about its operation. Its admission inventory keeps the law as a scoped guard;
this does not by itself provide a target interpretation of that guard.
-/

namespace Mettapedia.Languages.Lean.Declarations.DependentFieldControls

open _root_.Lean Meta
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

structure AssociativeOperation (α : Type) where
  operation : α → α → α
  associative : ∀ a b c, operation (operation a b) c = operation a (operation b c)

structure UnitalOperation (α : Type) extends AssociativeOperation α where
  unit : α
  leftIdentity : ∀ a, operation unit a = a

structure ReflexiveLaw (α : Type) where
  reflexive : ∀ a : α, a = a

run_meta do
  let .ok reading ← read ``AssociativeOperation
    | throwError "dependent law field was not read"
  let [constructor] := reading.family.constructors
    | throwError "expected one structure constructor"
  let [_, ⟨_, .pi _ _ (.pi _ _ (.pi _ _ _))⟩] := constructor.fields
    | throwError "the universally quantified law lost a binder"
  unless reading.keptFields == [[true, false]] do
    throwError "the operation must be retained and its proof erased"
  match Profile.admit Profile.Model.syntactic reading.family reading.proofFields reading.keptFields with
  | .ok _ => pure ()
  | .error reason => throwError "quantified constructor guard was refused: {repr reason}"

run_meta do
  let .ok reading ← read ``UnitalOperation
    | throwError "inherited operation and law were not read"
  unless reading.keptFields == [[true, true, false]] do
    throwError "the parent and unit must be retained and the law erased"
  match Profile.guards Profile.Model.syntactic reading.family reading.proofFields with
  | .ok [[_]] => pure ()
  | _ => throwError "the inherited-operation law was not retained as a guard"

run_meta do
  let .ok reading ← read ``ReflexiveLaw
    | throwError "closed quantified law was not read"
  match Profile.guards Profile.Model.syntactic reading.family reading.proofFields with
  | .ok [[guard]] =>
      unless guard.depth == 0 do throwError "the closed law invented a free constructor field"
  | _ => throwError "a quantified law without data fields must remain a guard"

def lawSyntax : InductiveSyntax.Term :=
  .pi "x" (.name "A") (.app (.name "P") (.name "x"))

example : InductiveMeTTaData.readTerm (InductiveMeTTaData.termData lawSyntax) = some lawSyntax :=
  InductiveMeTTaData.readTerm_termData lawSyntax

/-- A binder name must be an identifier, not an expression. -/
example : InductiveMeTTaData.readTerm
    (.expression [.symbol "Pi", .expression [], .symbol "A", .symbol "P"]) = none := by
  simp [InductiveMeTTaData.readTerm]

/-- The binder scopes over the body, not its own domain. -/
example : Profile.mentions "x" (.pi "x" (.name "A") (.name "x")) = false := by decide
example : Profile.mentions "x" (.pi "x" (.name "x") (.name "x")) = true := by decide

/-- A proof field that depends on an earlier field, referred to by a later field and by the
result's index (as in a `below` family of structural recursion over a proposition). -/
inductive Climb : (n : Nat) → n ≤ n + 1 → Prop where
  | base : Climb 0 (Nat.le_succ 0)
  | step (m : Nat) (h : m ≤ m + 1) (ih : Climb m h) : Climb (m + 1) (Nat.succ_le_succ h)

/-- A data field and a proof field about it, both written `a`: the reader names them apart. -/
inductive Hidden : Prop where
  | mk (a : Nat) (a : a = a) : Hidden

/-- Whether an index term refers to an erased proof field. -/
def refersToProof {depth : Nat} : Profile.IndexTerm depth → Bool
  | .proof => true
  | .app function argument => refersToProof function || refersToProof argument
  | _ => false

run_meta do
  let .ok reading ← read ``Climb
    | throwError "the family with a dependent proof field was not read"
  match Profile.lowerGuarded Profile.Model.syntactic reading.family reading.proofFields reading.keptFields with
  | .ok [_, (⟨_, .data _ (.recursive [.var _, .proof] (.result [_, index]))⟩, [guard])] =>
      unless refersToProof index do
        throwError "the result's index lost its reference to the erased proof field"
      unless guard.field == "h" do throwError "the dependent proof field is not the guard"
  | .ok _ => throwError "a reference to the erased proof field was not read as a proof"
  | .error reason => throwError "the family with a dependent proof field was refused: {repr reason}"

run_meta do
  let .ok reading ← read ``Hidden
    | throwError "the family with a hiding proof field was not read"
  let [constructor] := reading.family.constructors | throwError "expected one constructor"
  let [first, second] := constructor.fields | throwError "expected two fields"
  if first.name == second.name then throwError "the reader gave two fields one name"
  match Profile.lowerGuarded Profile.Model.syntactic reading.family reading.proofFields reading.keptFields with
  | .ok [(_, [_])] => pure ()
  | _ => throwError "the proof field about the data field is not its guard"
  -- Written with one name, a later reference could not tell the two apart: refused.
  let hidden := { reading.family with
    constructors := [{ constructor with fields := [first, { second with name := first.name }] }] }
  match Profile.lowerGuarded Profile.Model.syntactic hidden reading.proofFields reading.keptFields with
  | .error (.shadowingProofField _ name) =>
      unless name == first.name do throwError "refused, naming another field: {name}"
  | .error reason => throwError "refused for another reason: {repr reason}"
  | .ok _ => throwError "a proof field hiding an earlier field was admitted"

/-- Projection positions are natural numbers; a negative field is malformed. -/
example : InductiveMeTTaData.readTerm (.expression [.symbol "Projection", .symbol "Parent",
    .grounded (.int (-1)), .symbol "record"]) = none := by
  simp [InductiveMeTTaData.readTerm]

end Mettapedia.Languages.Lean.Declarations.DependentFieldControls

end
