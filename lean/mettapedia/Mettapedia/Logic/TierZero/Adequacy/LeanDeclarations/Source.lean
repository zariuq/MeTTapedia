module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedAlternatives
meta import Mettapedia.GSLT.Compilation.Correctness.GuardedAlternatives
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.CheckedPages
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.Logic.TierZero.Adequacy.LeanPages
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands

/-! # The declaration interface, read from the authored theory -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open GuardedAlternatives

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#judgment_module_file "../../../../../../../metta/gslt/module/LeanDeclarations.module"
namespace LeanDeclarations
#joined_theory "../../../../../../../metta/gslt/module/LeanDeclarations.module" Declarations
end LeanDeclarations
end

namespace LeanDeclarations

def source : Option Judgments.Blocks := do
  let ⟨[], "LeanDeclarations", [⟨"Declarations", [], .extend (some (.extend none []))
    [.types [⟨"Declaration", .ast⟩]]⟩], some (["Declarations"], [])⟩ := LeanDeclarations.module | none
  let [("Declarations",b)] := LeanDeclarations.judgments | none
  return b

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def interface : Interface :=
  ⟨"Declaration","admit",module_data_view%
    ((source.getD {}).declarations.tail.map Judgments.Declaration.name)⟩

def alternatives : List GuardedAlternatives.Alternative :=
  module_data_view% (project (source.getD {}))

theorem read_source : source = some (interface.page alternatives) := by kernel_reflexivity

theorem declared : interface.valid alternatives = true := by decide +kernel

/-- Independently check the sort-directed reading used to generate proof syntax. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] Declarations.module).toOption.get (by decide +kernel)).declarations

theorem page_read :
    ParametricDeclarations.readNamed [] Declarations.module = .ok ⟨["Declarations"],page⟩ := by
  kernel_reflexivity

theorem read_inferences :
    (FamilyFormation.readings page.signature).toOption.map List.length = some alternatives.length := by
  kernel_reflexivity

theorem fits : JudgmentsWithProofs.fits page.signature = true := by kernel_reflexivity

variable {D : Type}

/-- The premises come from the interpretation of the current theory.
Only the caller's declaration may satisfy the requested conclusion. -/
def Answers (knows : String → D → Prop) (d : D) : Prop :=
  ∃ b, source = some b ∧ interface.answers b knows d

theorem answers_iff (knows : String → D → Prop) (d : D) :
    Answers knows d ↔ ∃ c ∈ alternatives, ∀ k ∈ c.needs, knows k d := by
  constructor
  · rintro ⟨b,h,e⟩
    rw [read_source,Option.some.injEq] at h
    subst b
    exact (interface.answers_iff declared).mp e
  · exact fun h => ⟨_,read_source,(interface.answers_iff declared).mpr h⟩

end LeanDeclarations
end Mettapedia.Logic.TierZero.Adequacy
