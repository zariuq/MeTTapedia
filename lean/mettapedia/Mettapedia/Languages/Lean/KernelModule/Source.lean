module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-!
# The Lean kernel module, read from its file

`KernelPrim.module` and `LeanKernel.module` are read by `#module_file`, the first before the second,
which imports it. The kernel module defines a theory `Kernel(p: prim.Prim)`, the parameter `p`
extended by the kernel's sorts, constructors and rewrites, and its entry `Standalone()` is
`Kernel(prim.Prim())`. Its rewrites are therefore `Prim`'s followed by `Kernel`'s own.

`rows` is that list, extracted from the modules' data by pattern matching on their shape, which the
kernel checks (`primRows_read`, `kernelRows_read`): an edit that changes the shape, adds an import
or an equation, makes the extraction fail and these theorems with it. `rows_length` pins the
number of rows read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../../metta/gslt/module/KernelPrim.module"
#module_file "../../../../../../metta/gslt/module/LeanKernel.module"
end

open Mettapedia.GSLT.LanguageDef.ModuleSource (Module Expr Block)
open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)

/-- The rewrites of `KernelPrim`'s one theory, `Prim()`, with no import and no equation. -/
def primRows? (m : Module) : Option (List RewriteRule) :=
  match m with
  | ⟨[], "KernelPrim",
      [⟨"Prim", [], .extend (some (.extend none [])) [.types _, .terms _ [], .rewrites rows]⟩],
      some (["Prim"], [])⟩ => some rows
  | _ => none

/-- The rewrites of `LeanKernel`'s theory `Kernel(p: prim.Prim)`, the parameter extended by one
block of sorts, one of constructors and one of rewrites, with the entry `Standalone()` =
`Kernel(prim.Prim())`, and `KernelPrim.module` its one import. -/
def kernelRows? (m : Module) : Option (List RewriteRule) :=
  match m with
  | ⟨[⟨"KernelPrim.module", "prim"⟩], "LeanKernel",
      [⟨"Kernel", [⟨"p", ["prim", "Prim"]⟩],
          .extend (some (.ref "p")) [.types _, .terms _ [], .rewrites rows]⟩,
       ⟨"Standalone", [], .apply ["Kernel"] [.apply ["prim", "Prim"] []]⟩],
      some (["Standalone"], [])⟩ => some rows
  | _ => none

/-- `Prim`'s rewrites, read from `KernelPrim.module`. -/
def primRows : List RewriteRule := (primRows? KernelPrim.module).getD []

/-- `Kernel`'s own rewrites, read from `LeanKernel.module`. -/
def kernelRows : List RewriteRule := (kernelRows? LeanKernel.module).getD []

/-- The rewrites of `Standalone()`: `Prim`'s, then `Kernel`'s. -/
def rows : List RewriteRule := primRows ++ kernelRows

theorem primRows_read : (primRows? KernelPrim.module).isSome = true := by decide +kernel

theorem kernelRows_read : (kernelRows? LeanKernel.module).isSome = true := by decide +kernel

theorem primRows_length : primRows.length = 27 := by decide +kernel

theorem kernelRows_length : kernelRows.length = 1495 := by decide +kernel

theorem rows_length : rows.length = 1522 := by decide +kernel

end Mettapedia.Languages.Lean.KernelModule
