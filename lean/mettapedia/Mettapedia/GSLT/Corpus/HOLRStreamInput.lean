module

public import Mettapedia.GSLT.Corpus.HOLRStreamImports
public meta import Mettapedia.GSLT.Corpus.HOLRStreamImports

/-! # The nominal input instance of the HOL reader -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000

namespace Mettapedia.GSLT.Corpus.HOLRStream
open Mettapedia.GSLT.LanguageDef.ModuleSource
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews

abbrev ScopeList := List (Path × Closure)
def allTheories : ScopeList := (theoriesOf library (library.length + 1) module).toOption.getD []
def importsOnly : ScopeList :=
  (theoriesOf library (library.length + 1) {module with theories := []}).toOption.getD []

theorem scope_found : (theoriesOf library (library.length + 1) module).toOption.isSome = true := by decide +kernel

theorem ok_of_toOption {E A : Type} {result : Except E A} {a : A} (h : result.toOption = some a) :
    result = .ok a := by
  cases result with
  | error err => contradiction
  | ok val => exact congrArg Except.ok (Option.some.inj h)

theorem allTheories_loaded : theoriesOf library (library.length + 1) module = .ok allTheories := by
  apply ok_of_toOption
  unfold allTheories
  generalize he : (theoriesOf library (library.length + 1) module).toOption = value
  have found := scope_found
  rw [he] at found
  cases value <;> simp_all

def inputExpr : Expr := .apply ["records","Data"] [.apply ["scalars","Values"] []]

def inputState : Value × Nat := module_value_state% ((evalExpr ⟨allTheories,[]⟩ 0 inputExpr).run 0).toOption

theorem input_checked : (evalExpr ⟨allTheories,[]⟩ 0 inputExpr).run 0 = .ok inputState := by
  apply ok_of_toOption
  decide +kernel

end Mettapedia.GSLT.Corpus.HOLRStream

