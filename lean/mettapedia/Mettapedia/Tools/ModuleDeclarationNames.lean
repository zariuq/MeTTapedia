module

public import Lean.Environment
import Mettapedia.Data.List.FirstByKey

/-! # Declaration occurrences exposed by a compiled module -/

namespace Mettapedia.Tools

/-- Kernel constants followed by additional compiler names, in first-occurrence order. -/
@[expose] public def moduleDeclarationNames (data : Lean.ModuleData) : List Lean.Name :=
  (data.constNames ++ data.extraConstNames).toList.eraseDups

public def indexedDeclarationNames (data : Lean.ModuleData) : List Lean.Name :=
  List.FirstByKey.select id (data.constNames ++ data.extraConstNames).toList

@[csimp] public theorem compile_moduleDeclarationNames :
    moduleDeclarationNames = indexedDeclarationNames :=
  funext fun data => (List.FirstByKey.select_id (data.constNames ++ data.extraConstNames).toList).symm

/-- The two observations required by an audit that distinguishes a missing
kernel constant from a compiler-only declaration. -/
public structure DeclarationInventory where
  names : List Lean.Name
  isExtra : Lean.Name → Bool

@[expose] public def declarationInventory (data : Lean.ModuleData) : DeclarationInventory :=
  ⟨moduleDeclarationNames data, data.extraConstNames.contains⟩

public def indexedInventory (data : Lean.ModuleData) : DeclarationInventory :=
  let extra := Std.HashSet.ofArray data.extraConstNames
  ⟨moduleDeclarationNames data, extra.contains⟩

@[csimp] public theorem compile_declarationInventory : declarationInventory = indexedInventory := by
  funext data
  have same : data.extraConstNames.contains = (Std.HashSet.ofArray data.extraConstNames).contains := by
    funext name
    simp [Std.HashSet.ofArray_eq_ofList]
  exact congrArg (DeclarationInventory.mk (moduleDeclarationNames data)) same

end Mettapedia.Tools
