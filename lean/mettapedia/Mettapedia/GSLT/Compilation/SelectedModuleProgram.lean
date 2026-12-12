module

public import Mettapedia.GSLT.Compilation.ModuleProgram

/-! # Compiling a named theory in a module library

A library may intentionally omit its default entry. Supplying a theory path
and its arguments selects an ordinary application in the same source scope.
The file's imports and definitions determine that application.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ModuleProgram
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module Path Expr ApplicationPolicy applyTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)

def selectEntry (m : Module) (path : Path) (args : List Expr) : Module :=
  {m with entry := some (path,args)}

/-- Entry selection changes the requested application and preserves the
scope in which every theory application is resolved. -/
theorem applyTheory_selectEntry (library : Library) (m : Module) (path other : Path) (args rest : List Expr)
    (policy : ApplicationPolicy) :
    applyTheory library (selectEntry m path args) other rest policy = applyTheory library m other rest policy := by
  rfl

def compileTheoryAt (library : Library) (m : Module) (path : Path) (args : List Expr)
    (type : TypeExpr) (supply : List String) (policy : ApplicationPolicy := .nominal) :=
  compileAt library (selectEntry m path args) type supply policy

theorem selected_application {library : Library} {m : Module} {path : Path} {args : List Expr}
    {type : TypeExpr} {supply : List String} {policy : ApplicationPolicy} {out : Output type}
    (ok : compileTheoryAt library m path args type supply policy = .ok out) :
    ∃ name value, ∃ input : Mettapedia.GSLT.LanguageDef.LogicExtension.layer.Total,
      applyTheory library m path args policy = .ok (name,value) ∧
      LanguageDef.ModuleSource.inferSorts (LanguageDef.ModuleSource.represent name value) = .ok input ∧
      LanguageDef.ModuleSource.CheckedBindingRead.Installed input.2.1.relationDeclarations input.1 out.entry.language := by
  obtain ⟨reading,_,_⟩ := (compileAt_iff (policy := policy) ..).mp ok
  obtain ⟨p,as,n,v,t,chosen,applied,_,sorted,installed,_⟩ := binding_evidence reading
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj chosen)
  exact ⟨n,v,t,by simpa only [applyTheory_selectEntry] using applied,sorted,installed⟩

end Mettapedia.GSLT.Compilation.ModuleProgram
