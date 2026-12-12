module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeFieldSchema

@[expose] public section

/-!
# A field index with ten fields

The ten fields of a native kernel's state record, in the order its state nests them: its context, names,
type rows, term rows, database rows, theorem rows, name map, type map, drops and policy. The controls
of the record stack run on this index; the theory is stated for every field index.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeRecordFields

open NativeFieldSchema (FieldIndex)

inductive Field where
  | context | names | typeRows | termRows | dbRows | theoremRows
  | nameMap | typeMap | drops | policy
  deriving DecidableEq, Repr

instance : FieldIndex Field where
  front := [.context, .names, .typeRows, .termRows, .dbRows, .theoremRows, .nameMap, .typeMap, .drops]
  last := .policy
  nodup := by decide
  complete := by intro field; cases field <;> decide

/-- Every field, in nesting order. -/
theorem all_eq : (FieldIndex.all : List Field) =
    [.context, .names, .typeRows, .termRows, .dbRows, .theoremRows, .nameMap, .typeMap, .drops, .policy] :=
  rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeRecordFields
