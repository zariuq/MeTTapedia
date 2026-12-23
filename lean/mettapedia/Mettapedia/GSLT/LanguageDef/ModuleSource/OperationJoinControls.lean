module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.OperationsReaderControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedOperations

@[expose] public section

/-! # Operation interfaces under theory joins

Sharing an operation along both arms yields one profile. Two distinct
profiles for the same qualified name survive the raw join and the
dependent-signature checker rejects their combined interface.
-/
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.OperationJoinControls
open ContextualOperationDeclarations
open scoped Commands ContextualOperationDeclarations.Text

Module InterfaceJoin {
  Theory First() { Operations { Emit () : Nat; } }
  Theory Second() { Operations { Emit (x : Nat) : Nat; } }
  Theory Bad() { First() \/ Second() }
  Theory Good() { let shared = First() in (shared \/ shared) }
  Theory Nested() { let n = First() in n \/ let m = n in m \/ n }
  Theory Right() { First() \/ Second() \/ First() }
  Theory Left() { (First() \/ Second()) \/ First() }
  theory Bad()
}

theorem join_scope :
    (InterfaceJoin.module.theories[4]?).map Theory.body =
      some (.letIn "n" (.apply ["First"] []) (.join (.ref "n")
        (.letIn "m" (.ref "n") (.join (.ref "m") (.ref "n"))))) ∧
    (InterfaceJoin.module.theories[5]?).map Theory.body =
      some (.join (.apply ["First"] []) (.join (.apply ["Second"] []) (.apply ["First"] []))) ∧
    (InterfaceJoin.module.theories[6]?).map Theory.body =
      some (.join (.join (.apply ["First"] []) (.apply ["Second"] [])) (.apply ["First"] [])) := by
  decide_cbv

def singleRow := contextual_operations% "Operations { Emit () : Nat; }"
def otherRow := contextual_operations% "Operations { Emit (x : Nat) : Nat; }"

def good := {InterfaceJoin.module with entry := some (["Good"],[])}

theorem conflict_visible : InterfaceJoin.operations.toOption = some (singleRow ++ otherRow) := by decide_cbv

theorem shared_once : (elaborateOperations [] good).toOption = some singleRow := by decide_cbv

theorem nested_once :
    (elaborateOperations [] {InterfaceJoin.module with entry := some (["Nested"],[])}).toOption =
      some singleRow := by decide_cbv

def group (rows : List Operation) :=
  profiles (H := Unit) (fun name => if name = "Nat" then some (.const `Nat) else none)
    (fun _ _ => none) Lean.Name.mkSimple [] rows

theorem both_separately_valid : (group singleRow).isSome ∧ (group otherRow).isSome := by decide_cbv

theorem conflicting_link_refused : (InterfaceJoin.operations.toOption.bind group).isNone := by
  rw [conflict_visible]; decide_cbv

#module_roundtrip InterfaceJoin

end Mettapedia.GSLT.LanguageDef.ModuleSource.OperationJoinControls

end
