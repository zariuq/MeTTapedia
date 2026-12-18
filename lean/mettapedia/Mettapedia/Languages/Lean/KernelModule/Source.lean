module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricBodies
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-!
# The Lean kernel module, read from its file

`KernelPrim.module` and `LeanKernel.module` are read by `#module_file`, the first before the second,
which imports it. The kernel module defines a theory `Kernel(p: prim.Prim)`, the parameter `p`
extended by the kernel's sorts, constructors and rewrites, and its entry `Standalone()` is
`Kernel(prim.Prim())`. Its rewrites are therefore `Prim`'s followed by `Kernel`'s own.

The signature and the sort arguments remain available in `LeanKernel.source`.
The value interpretation uses the projected rule bodies. The checks below
fix the section structure and verify that the projection retains all
premises in order, together with the original conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../../metta/gslt/module/KernelPrim.module"
#module_file "../../../../../../metta/gslt/module/LeanKernel.module"
end

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module)
open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)

/-- The rewrites of `KernelPrim`'s one theory, `Prim()`, with no import and no equation. -/
def primRows? (m : Module) : Option (List RewriteRule) :=
  match m with
  | ⟨[], "KernelPrim",
      [⟨"Prim", [], .extend (some (.extend none [])) [.types _, .terms _ [], .rewrites rows]⟩],
      some (["Prim"], [])⟩ => some rows
  | _ => none

/-- The selected theory imports the primitive signature once. Its
two local layers belong to the extension and the entry, respectively.
The operational interpretation retains the ordered proof bodies. -/
def kernelLayer? (m : ParametricAssembly.Entry ParametricDeclarations.Batch) :
    Option ParametricDeclarations.Block :=
  match m with
  | ⟨["Standalone"], [(⟨1,[]⟩,.imported "KernelPrim.module" "Prim"),
      (⟨2,[1]⟩,.own [.extend b]),(⟨0,[2]⟩,.own [])],[]⟩ => some b
  | _ => none

def kernelRows? (m : ParametricAssembly.Entry ParametricDeclarations.Batch) : Option (List RewriteRule) :=
  (kernelLayer? m).bind fun b => ParametricBodies.rewrites? b.rules

theorem kernelRows_read : (kernelRows? LeanKernel.module).isSome = true := by decide +kernel

/-- After checking the whole list, the reader may reduce just the
prefix needed for one declaration. Every element has an image. -/
def checkedBodies (m : ParametricAssembly.Entry ParametricDeclarations.Batch)
    (_ : (kernelRows? m).isSome) : List RewriteRule :=
  (kernelLayer? m).toList.flatMap fun b => b.rules.filterMap ParametricBodies.rewrite?

private theorem bodies_exact (m : ParametricAssembly.Entry ParametricDeclarations.Batch)
    (ok : (kernelRows? m).isSome) : (kernelRows? m).getD [] = checkedBodies m ok := by
  unfold checkedBodies
  have complete {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
      (checked : xs.mapM f = some ys) : ys = xs.filterMap f := by
    induction xs generalizing ys with
    | nil => simpa using checked.symm
    | cons x xs ih =>
      rw [List.mapM_cons] at checked
      obtain ⟨y,h,next⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨zs,hs,last⟩ := Option.bind_eq_some_iff.mp next
      have eq : y :: zs = ys := Option.some.inj last
      simp [← eq, h, ← ih zs hs]
  cases found : kernelLayer? m with
  | none => simp [kernelRows?, found] at ok
  | some b =>
    cases all : ParametricBodies.rewrites? b.rules with
    | none => simp [kernelRows?, found, all] at ok
    | some rs =>
      simpa only [kernelRows?, found, Option.bind_some, all, Option.getD_some,
        Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        using complete ParametricBodies.rewrite? b.rules rs all

/-- Check the authored imports, theory applications, and section kinds
before using the computational interpretation of the selected theory. -/
def kernelSourceShape (s : ParametricDeclarations.Source) : Bool :=
  match s with
  | ⟨⟨[⟨"KernelPrim.module", "prim"⟩], "LeanKernel",
       [⟨"Kernel", [⟨"p", ["prim", "Prim"]⟩], .ref "p"⟩,
        ⟨"Standalone", [], .apply ["Kernel"] [.apply ["prim", "Prim"] []]⟩],
       some (["Standalone"], [])⟩,
     [("Kernel", [.types _, .terms _, .rewrites _]), ("Standalone", [])]⟩ => true
  | _ => false

theorem kernelSourceShape_read : kernelSourceShape LeanKernel.source = true := by decide +kernel

/-- `Prim`'s rewrites, read from `KernelPrim.module`. -/
def primRows : List RewriteRule := (primRows? KernelPrim.module).getD []

/-- `Kernel`'s own rewrites, read from `LeanKernel.module`. -/
def kernelRows : List RewriteRule := checkedBodies LeanKernel.module kernelRows_read

/-- The rewrites of `Standalone()`: `Prim`'s, then `Kernel`'s. -/
def rows : List RewriteRule := primRows ++ kernelRows

theorem primRows_read : (primRows? KernelPrim.module).isSome = true := by decide +kernel


theorem primRows_length : primRows.length = 27 := by decide +kernel

theorem kernelRows_length : kernelRows.length = 1539 := by decide +kernel

theorem rows_length : rows.length = 1566 := by decide +kernel

private theorem kernel_parts (entry : ParametricAssembly.Entry ParametricDeclarations.Batch)
    (ok : (kernelRows? entry).isSome) :
    (do let parts ← entry.layers.mapM (ParametricBodies.layer? [(("KernelPrim.module", "Prim"), primRows)])
        pure parts.flatten : Option (List RewriteRule)) = some (primRows ++ (kernelRows? entry).getD []) := by
  unfold kernelRows? kernelLayer? at ok ⊢
  split
  next b =>
    change (do
      let parts ← ([.imported "KernelPrim.module" "Prim",.own [.extend b],.own []] :
        List (ParametricAssembly.Layer ParametricDeclarations.Batch)).mapM
          (ParametricBodies.layer? [(("KernelPrim.module", "Prim"), primRows)])
      pure parts.flatten : Option (List RewriteRule)) = _
    cases h : ParametricBodies.rewrites? b.rules with
    | none => simp [h] at ok
    | some rs =>
      simp [ParametricBodies.layer?, ParametricBodies.batchRules, List.mapM_cons, h, show ParametricBodies.rewrites? [] = some [] from rfl]
  next => simp at ok

private theorem projected_of_selected {source : ParametricDeclarations.Source}
    {entry : ParametricAssembly.Entry ParametricDeclarations.Batch}
    (read : ParametricDeclarations.assemble source = .ok entry)
    (ok : (kernelRows? entry).isSome) :
    ParametricBodies.projected? [(("KernelPrim.module", "Prim"), primRows)] source =
      some (primRows ++ (kernelRows? entry).getD []) := by
  unfold ParametricBodies.projected?
  rw [read]
  exact kernel_parts entry ok

/-- The computational list is exactly the ordered projection of the
selected, typed source including its imported primitives. -/
theorem rows_projected :
    ParametricBodies.projected? [(("KernelPrim.module", "Prim"), primRows)] LeanKernel.source =
      some rows := by
  unfold rows kernelRows
  rw [← bodies_exact]
  exact projected_of_selected (source := LeanKernel.source) (entry := LeanKernel.module)
    (ParametricDeclarations.selected_exact _ _) kernelRows_read

theorem rows_in_source_order :
    ∃ e groups, ParametricDeclarations.assemble LeanKernel.source = .ok e ∧
      List.Forall₂ (ParametricBodies.SameLayer [(("KernelPrim.module", "Prim"), primRows)]) e.layers groups ∧
      groups.flatten = rows :=
  (ParametricBodies.projected_iff _ _ _).mp rows_projected

#print axioms rows_in_source_order

#print axioms rows_projected
#print axioms rows_length

end Mettapedia.Languages.Lean.KernelModule
