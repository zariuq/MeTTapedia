module

public import Mettapedia.Languages.Lean.KernelModule.AssembleHeads

/-! # The common interpretation satisfies every family of specifications -/

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
@[expose] public section
namespace Mettapedia.Languages.Lean.KernelModule

def formers (h : Host) : Heads := kernel_formers% h
def specs (h : Host) : Heads := kernel_heads% h (formers h)

def hostRelations (h : Host) : HostRels
  | "text-eq" => HostRel.textEq h
  | "env-const" => HostRel.envConst h
  | "quot-init" => HostRel.quotInit h
  | "lean-name" => HostRel.leanName h
  | "text-codes" => HostRel.textCodes h
  | "rec-name" => HostRel.recName h
  | "eqns-for" => HostRel.eqnsFor h
  | _ => fun _ => False

variable (h : Host)

instance : HostRel.Rels (hostRelations h) h := by constructor <;> rfl

instance : Prim.Heads (specs h) := by constructor <;> rfl
instance : Data.Heads (specs h) := by constructor <;> rfl
instance : Level.Heads (specs h) := by constructor <;> rfl
instance : Term.Heads (specs h) h := by constructor <;> rfl
instance : Consts.Heads (specs h) h := by constructor <;> rfl
instance : Tel.Heads (specs h) h := by constructor <;> rfl
instance : BlockData.Heads (specs h) h := by constructor <;> rfl
instance : Blocks.Heads (specs h) h := by constructor <;> rfl
instance : DeclData.Heads (specs h) h := by constructor <;> rfl
instance : Answers.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Conv.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Proj.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Cong.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Eqn.Heads (specs h) h := by constructor <;> rfl
instance : Rewrite.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Head.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Step.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Eta.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Infer.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Claims.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Declarations.Heads (specs h) h (formers h) := by constructor <;> rfl
instance : Diagnoses.Heads (specs h) h := by constructor <;> rfl

end Mettapedia.Languages.Lean.KernelModule
end
