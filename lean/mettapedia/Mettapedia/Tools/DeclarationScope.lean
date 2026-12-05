module

public import Lean.Environment
import Mettapedia.Data.List.FirstByKey

/-! # Declaration selection for audits spanning modules and namespaces -/

namespace Mettapedia.Tools

public structure DeclarationScope where
  names : List Lean.Name
  required : Lean.NameSet

/-- In the requested module order, gather the kernel and compiler names,
then declarations matching the caller's environment predicate. A kernel name
is required even when its first occurrence was a compiler name. -/
public def declarationScope (env : Lean.Environment) (modules : Array Lean.Name)
    (includeName : Lean.Name → Bool) : Except Lean.Name DeclarationScope := do
  let mut names := #[]
  let mut required : Lean.NameSet := {}
  for owner in modules do
    let some index := env.getModuleIdx? owner | throw owner
    let data := env.header.moduleData[index.toNat]!
    names := names ++ data.constNames ++ data.extraConstNames
    for name in data.constNames do required := required.insert name
  -- SMap.toList prepends in fold order. Preserve that order while allocating
  -- list cells only for names that pass the predicate.
  let localNames := env.constants.fold (init := []) fun selected name _ =>
    if includeName name then name :: selected else selected
  for name in localNames do
    names := names.push name
    required := required.insert name
  return ⟨List.FirstByKey.select id names.toList, required⟩

end Mettapedia.Tools
