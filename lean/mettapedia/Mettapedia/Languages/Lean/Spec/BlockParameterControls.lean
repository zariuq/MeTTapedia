module

public import Mettapedia.Languages.Lean.Spec.Admission
public import Mettapedia.Languages.Lean.Spec.CheckDecl

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec
open Check

/-! ## Parameters written in the type, and hidden behind a definition

`Box` has the parameter `α : Type` and the constructor `Box.mk : (α : Type) → α → Box α`. Declared at
the type `Type → Type` it is an ordinary block. Declared at `Arrow`, where `Arrow := Type → Type`, all
its terms pass the check, and yet it is not a declaration of Lean: its type does not show the
parameter. -/

namespace BlockParameters

def type : Expr := .sort (.succ .zero)
def arrow : Expr := .forallE type type

/-- The environment with `Arrow := Type → Type`. -/
def before : Env :=
  extendN Env.empty (.defnInfo `Arrow 0 (.sort (.succ (.succ .zero))) arrow .safe)

/-- The block of `Box`, declared at the type `T`. -/
def block (T : Expr) : InductDecl :=
  ⟨0, [type], [⟨`Box, T, [], .succ .zero,
    [⟨`Box.mk, [type], [⟨.bvar 0, .bvar 0, .succ .zero, .nonrecursive⟩], []⟩], none⟩]⟩

def written : Decl := .inductDecl false (block arrow)
def hidden : Decl := .inductDecl false (block (.const `Arrow []))

/-- The parameter condition for `checkDecl_sound` holds for `Box : Type → Type`. -/
theorem written_checked :
    checkDecl false .strictNeverZero {} before [] [] 60 written = true ∧
      written.parametersB = true := by decide +kernel

/-- The check passes for `Box : Arrow` too, and the hypothesis is false. -/
theorem hidden_checked :
    checkDecl false .strictNeverZero {} before [] [] 60 hidden = true ∧
      hidden.parametersB = false := by decide +kernel

/-- The record of `Box : Arrow`: one parameter, and a type that shows none. -/
theorem hidden_record (E : Env) : (hidden.env E).lookup `Box =
    some (.inductInfo `Box 0 (.const `Arrow []) 1 0 0 [`Box] [`Box.mk] false false false) :=
  Env.lookup_foldl_extend_of_mem
    (ci := .inductInfo `Box 0 (.const `Arrow []) 1 0 0 [`Box] [`Box.mk] false false false)
    (nodup_of_namesNodupB (by decide +kernel)) List.mem_cons_self

/-- **No history from the empty environment contains `Box : Arrow`.** -/
theorem hidden_never_installed {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E : Env}
    {eqs : Equation → Prop} :
    ¬ TypedEnvExt ext pg policy (Env.empty, fun _ => False) (hidden.env E, eqs) := by
  intro history
  obtain ⟨Δ, B, count, shown⟩ := history.parametersWritten_of_empty (hidden_record E) rfl
  cases Δ with
  | nil => cases count
  | cons _ _ => cases shown

/-! ## Kernel type annotations (`outParam`, `semiOutParam`, `optParam`) on written parameters

Lean's kernel keeps `outParam`/`semiOutParam`/`optParam` on the type former and constructor
parameter binders, while stripping them via `consume_type_annotations` for the recursor
(`decl.params`). `Block.parametersB` must accept stripped `decl.params` against annotated
written parameter binders, while still rejecting genuinely mismatched parameter types and
non-annotation transparent aliases. -/

def type1 : Expr := .sort (.succ (.succ .zero))

def outParamDef : ConstInfo :=
  .defnInfo ``outParam 1 (.forallE (.sort (.param 0)) (.sort (.param 0)))
    (.lam (.sort (.param 0)) (.bvar 0)) .safe

def semiOutParamDef : ConstInfo :=
  .defnInfo ``semiOutParam 1 (.forallE (.sort (.param 0)) (.sort (.param 0)))
    (.lam (.sort (.param 0)) (.bvar 0)) .safe

def optParamDef : ConstInfo :=
  .defnInfo ``optParam 1 (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.sort (.param 0))))
    (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 1))) .safe

def aliasTypeDef : ConstInfo :=
  .defnInfo `AliasType 0 type1 type .safe

def annotEnv : Env :=
  [outParamDef, semiOutParamDef, optParamDef, aliasTypeDef].foldl extendN Env.empty

def outParamType : Expr := .app (.const ``outParam [.succ (.succ .zero)]) type
def semiOutParamType : Expr := .app (.const ``semiOutParam [.succ (.succ .zero)]) type
def optParamType : Expr := .app (.app (.const ``optParam [.succ (.succ .zero)]) type) (.sort .zero)

/-- `Selected` / `HAdd` style block: `t.type` and `c.params` keep the annotated domain
`writtenParam`, while `decl.params` holds the stripped recursor parameter domain
`strippedParam`. -/
def annotatedBlock (nm ctorNm : Lean.Name) (writtenParam strippedParam : Expr) : InductDecl :=
  ⟨0, [strippedParam], [⟨nm, .forallE writtenParam type, [], .succ .zero,
    [⟨ctorNm, [writtenParam], [⟨.bvar 0, .bvar 0, .succ .zero, .nonrecursive⟩], []⟩], none⟩]⟩

def outParamDecl : Decl := .inductDecl false (annotatedBlock `OutBox `OutBox.mk outParamType type)
def semiOutParamDecl : Decl :=
  .inductDecl false (annotatedBlock `SemiOutBox `SemiOutBox.mk semiOutParamType type)
def optParamDecl : Decl := .inductDecl false (annotatedBlock `OptBox `OptBox.mk optParamType type)

/-- Positive controls: `outParam`, `semiOutParam`, and `optParam` on a written parameter binder
pass both `checkDecl` and `parametersB`, installing a valid `TypedDeclStep`. -/
theorem outParam_admitted :
    checkDecl false .strictNeverZero {} annotEnv [] [] 60 outParamDecl = true ∧
      outParamDecl.parametersB = true := by decide +kernel

theorem outParam_step :
    TypedDeclStep false .strictNeverZero {} (annotEnv, fun _ => False)
      (outParamDecl.env annotEnv, outParamDecl.eqs (fun _ => False)) :=
  checkDecl_sound (by simp) (by simp) outParam_admitted.1 outParam_admitted.2

theorem semiOutParam_admitted :
    checkDecl false .strictNeverZero {} annotEnv [] [] 60 semiOutParamDecl = true ∧
      semiOutParamDecl.parametersB = true := by decide +kernel

theorem optParam_admitted :
    checkDecl false .strictNeverZero {} annotEnv [] [] 60 optParamDecl = true ∧
      optParamDecl.parametersB = true := by decide +kernel

/-- Negative control 1: a genuinely mismatched stripped parameter (`Prop` vs `outParam Type`)
is refused by `parametersB`. -/
def mismatchedOutParamDecl : Decl :=
  .inductDecl false (annotatedBlock `BadOutBox `BadOutBox.mk outParamType (.sort .zero))

theorem mismatched_outParam_refused :
    mismatchedOutParamDecl.parametersB = false := by decide +kernel

/-- Negative control 2: a non-annotation transparent alias (`AliasType := Type`) on a written
parameter binder is still refused by `parametersB` when `decl.params` unwraps it. -/
def aliasParamDecl : Decl :=
  .inductDecl false (annotatedBlock `AliasBox `AliasBox.mk (.const `AliasType []) type)

theorem alias_param_refused :
    aliasParamDecl.parametersB = false := by decide +kernel

#print axioms written_checked
#print axioms hidden_checked
#print axioms hidden_never_installed
#print axioms outParam_admitted
#print axioms outParam_step
#print axioms semiOutParam_admitted
#print axioms optParam_admitted
#print axioms mismatched_outParam_refused
#print axioms alias_param_refused

end BlockParameters
end Mettapedia.Languages.Lean.Spec
