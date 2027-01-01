module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-! # Checking two authored module applications for static signature inclusion -/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface
/-- The expected and supplied theories are applied with their actual arguments.
Both sides undergo the same representation pass used by module elaboration. -/
def checkApplication (library : List (String × Module)) (m : Module)
    (required supplied : Path) (requiredArgs suppliedArgs : List Expr) : Except Error Bool := do
  let (r,x) ← applyTheory library m required requiredArgs
  let (s,y) ← applyTheory library m supplied suppliedArgs
  return check (represent r x) (represent s y)

/-- The supplying argument contributes its type and constructor tables to
an identity formation check. This small view can be certified once for
all rows of a required interface. -/
def suppliedSignature (library : List (String × Module)) (m : Module) (path : Path) (args : List Expr) :=
  (applyTheory library m path args).toOption.map fun (name,value) =>
    let l := represent name value
    { Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source.empty "signature" with «types» := l.types, terms := l.terms }

theorem check_with_supplied {library : List (String × Module)} {m : Module} {target : Path} {args : List Expr}
    {supplied : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source} (known : suppliedSignature library m target args = some supplied)
    (required : Path) (requiredArgs : List Expr) :
    (checkApplication library m required target requiredArgs args).toOption =
      (applyTheory library m required requiredArgs).toOption.map (fun v => check (represent v.1 v.2) supplied) := by
  unfold suppliedSignature at known
  cases hs : applyTheory library m target args with
  | error e => simp [hs,Except.toOption] at known
  | ok pair =>
    obtain ⟨name,val⟩ := pair
    simp only [hs,Except.toOption,Option.map_some,Option.some.injEq] at known
    cases known
    cases hr : applyTheory library m required requiredArgs <;>
      simp [checkApplication,hr,hs,Except.toOption,bind,Except.bind,pure,Except.pure,check]

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface
