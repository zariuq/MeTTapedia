module

/-! # Resolving authored module import paths -/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Loader.Resolution

/-- Distinct search roots may resolve to the same canonical file. Missing
imports go through the ordinary filesystem read with their sibling path. -/
def importPath (parent : System.FilePath) (file : String) (roots : List System.FilePath) : IO System.FilePath := do
  let metadata? (p : System.FilePath) : IO (Option IO.FS.Metadata) := do
    try return some (← p.metadata)
    catch
      | .noFileOrDirectory .. => return none
      | e => throw e
  let localPath := parent / file
  if roots.isEmpty || (System.FilePath.mk file).isAbsolute then return localPath
  if (← metadata? localPath).isSome then return localPath
  let mut candidates : Array System.FilePath := #[]
  for r in roots do
    let candidate := r / file
    if let some m ← metadata? candidate then
      if m.type == .file then
        let actual ← IO.FS.realPath candidate
        unless candidates.contains actual do candidates := candidates.push actual
  match candidates.toList with
  | [] => return localPath
  | [actual] => return actual
  | paths => throw (IO.userError s!"ambiguous module import \"{file}\" from {parent}: {", ".intercalate (paths.map (·.toString))}")

end Mettapedia.GSLT.LanguageDef.ModuleSource.Loader.Resolution
