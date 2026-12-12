module

public import Mettapedia.Machines.TIsa.BundleJsonImport
public import Mettapedia.Machines.TIsa.ImportedTheory
public import Mettapedia.Tools.KernelReflexivity

public meta import Mettapedia.Machines.TIsa.BundleJsonImport
import all Mettapedia.Machines.TIsa.ProgramCapture
import all Mettapedia.Machines.TIsa.SourceSyntax
import all Mettapedia.Machines.TIsa.ImportedTheory
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Extra
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.BitVec.Basic
import all Init.Data.UInt.Basic
import all Init.Data.ByteArray.Basic

@[expose] public section

/-!
# Kernel checks of the current t-ISA source/image boundary

The current t-ISA v2 bundle supplies every source constructor, region and entry
field alongside its raw image. These checks preserve that association and the
span-to-source paths. They do not assert C printer correctness, semantic
admission, source specialization correctness or complete native execution.
The old p0 bundle and its branch certificates remain distinct.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Mettapedia.Machines.TIsa.ImportedBundle

open ProgramCapture SourceSyntax

noncomputable def capturedAllowance : AllowanceBundle :=
  tisa_allowance_bundle% "../../../tcalc/tisa/manifests/tisa_x86_programs_v2.json"

noncomputable def captured : Bundle := capturedAllowance.bundle

noncomputable def programs : List ProgramCapture.Program := captured.programs

theorem abi_boundary_checked : captured.boundary.checkAllowance capturedAllowance.allowanceRegister = true := by
  kernel_reflexivity

theorem exact_count : captured.declaredCount = 15 ∧ programs.length = 15 := by
  constructor <;> kernel_reflexivity

theorem export_ids : programs.map ProgramCapture.Program.id = List.range 15 := by kernel_reflexivity

/-- Source rule names associate the eleven premise rows; export positions are not rule IDs. -/
theorem premise_name_inventory :
    (programs.take 11).map ProgramCapture.Program.name =
      (ImportedTheory.entries.filter fun entry => entry.role == .premise).map TheoryData.Entry.name := by
  kernel_reflexivity

theorem all_source_fields_checked : programs.all ProgramCapture.Program.sourceCheck = true := by kernel_reflexivity

theorem all_image_layouts_checked : programs.all ProgramCapture.Program.allowanceImageCheck = true := by kernel_reflexivity

theorem exact_byte_count : (programs.map ProgramCapture.Program.size).sum = 19571 := by kernel_reflexivity

theorem all_source_spellings_exact (program : ProgramCapture.Program) (member : program ∈ programs) :
    SourceSyntax.encodeProgram program.source = some program.printed :=
  program.printed_exact (List.all_eq_true.mp all_source_fields_checked program member)

theorem all_cost_fields_exact (program : ProgramCapture.Program) (member : program ∈ programs) :
    program.source.body.fundPoints = program.fundPoints ∧
      program.source.body.reportedBound = program.maximumReceipt ∧
      program.source.body.boundFits = program.maximumFits :=
  program.cost_exact (List.all_eq_true.mp all_source_fields_checked program member)

def wrongCondition (values : List ProgramCapture.Program) : Bool :=
  match values with
  | [] => true
  | program :: _ => match program.source.body with
    | .seq first (.branch condition yes no) =>
        let source := { program.source with body := .seq first (.branch (condition + 1) yes no) }
        ({ program with source := source } : ProgramCapture.Program).sourceCheck
    | _ => true

theorem changed_condition_rejected : wrongCondition programs = false := by kernel_reflexivity

def wrongRegion (values : List ProgramCapture.Program) : Bool :=
  match values with
  | [] => true
  | program :: _ => match program.regions with
    | [] => true
    | region :: later =>
        ({ program with regions := { region with minimum := region.minimum + 1 } :: later } :
          ProgramCapture.Program).sourceCheck

theorem changed_region_rejected : wrongRegion programs = false := by kernel_reflexivity

def wrongCost (values : List ProgramCapture.Program) : Bool :=
  match values with
  | [] => true
  | program :: _ => ({ program with maximumReceipt := program.maximumReceipt + 1 } :
      ProgramCapture.Program).sourceCheck

theorem changed_cost_rejected : wrongCost programs = false := by kernel_reflexivity

def wrongPath (values : List ProgramCapture.Program) : Bool :=
  match values with
  | [] => true
  | program :: _ => match program.spans with
    | first :: second :: later =>
        ({ program with spans := first :: { second with path := some [1] } :: later } :
          ProgramCapture.Program).allowanceImageCheck
    | _ => true

theorem changed_path_rejected : wrongPath programs = false := by kernel_reflexivity

def wrongWrapper (values : List ProgramCapture.Program) : Bool :=
  match values with
  | [] => true
  | program :: _ =>
      let view : NativeImage.View := ⟨program.size, fun offset =>
        if offset = 0 then some 0x90 else program.view.read offset⟩
      program.allowanceImageCheckOn view

theorem changed_wrapper_byte_rejected : wrongWrapper programs = false := by kernel_reflexivity

theorem changed_abi_map_rejected :
    ({ captured.boundary with registers := ["rax", "rsi", "rdx", "rcx", "r8", "r9", "r10", "r11", "rdi", "rbx", "r12", "r13"] } :
      Boundary).checkAllowance capturedAllowance.allowanceRegister = false := by kernel_reflexivity

theorem changed_allowance_register_rejected : captured.boundary.checkAllowance "r15" = false := by
  kernel_reflexivity

#print axioms all_source_fields_checked
#print axioms all_image_layouts_checked
#print axioms premise_name_inventory
#print axioms all_source_spellings_exact
#print axioms all_cost_fields_exact
#print axioms changed_allowance_register_rejected

end Mettapedia.Machines.TIsa.ImportedBundle

end
