module

public import Mettapedia.Tools.Formats.Lean.KernelEnv
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
public meta import Mettapedia.Tools.Formats.Lean.KernelEnv

/-!
# Controls for reading Lean's kernel declarations

Prelude constants as Lean's environment holds them, quoted (`kernel_const%`, `kernel_block%`) and
read by the kernel's evaluation of the reader:

* `Nat` and `Eq` read as the blocks the specification's controls declare by hand (`natDecl`,
  `eqDecl`), each field's level as Lean infers it (`nat_read`, `eq_read`), and `PProd`, a
  structure in `Sort (max (max 1 u) v)`, as its block (`pprod_read`);
* `Nat.add` read as its record, the metadata on its type dropped (`nat_add_read`), and
  `Nat.succ` as its constructor record (`nat_succ_read`);
* `Nat.rec` read as the recursor the specification generates from `Nat`'s block, its type and
  its computation rules (`nat_rec_read`);
* `Nat.add._unsafe_rec`, the `partial` definition Lean declares beside `Nat.add` for compiled
  code, read as a block of one (`nat_add_unsafeRec_read`), and the two `partial` definitions
  behind `Lean.Syntax.getTailPos?` read as their block of two (`getTailPos_block_read`);
* type annotations consumed as the kernel consumes them, `outParam T` and `optParam T d` giving
  `T`, again while one of them is the head (`outParam_consumed`, `optParam_consumed`,
  `annotations_consumed`), and `HXor`'s parameter `γ : outParam (Type w)` read as `Type w`, its
  declared type keeping the annotation (`hxor_params_consumed`).

Negative controls: a free variable, a metavariable and an undeclared universe parameter are
refused (`fvar_refused`, `mvar_refused`, `param_refused`), a constructor is not read as a
declaration of its own (`ctor_decl_refused`), nor is a member of a block of two definitions
(`block_member_refused`), and `Lean.Syntax`, a nested block, is refused
(`syntax_nested_refused`). An annotation applied to more or fewer arguments than it takes, another
constant, and an annotation below the head are left as they are (`outParam_two_args_kept`,
`optParam_one_arg_kept`, `other_head_kept`, `annotation_under_binder_kept`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Lean.KernelReadControls

open Mettapedia.Languages.Lean.Spec Lean4Lean Block
open Mettapedia.Tools.Formats.Lean.KernelRead

/-- A constant of the environment, quoted. -/
scoped elab "kernel_const% " c:ident : term => do
  let n ← _root_.Lean.Elab.realizeGlobalConstNoOverloadWithInfo c
  match KernelEnv.quoteConst (← _root_.Lean.getConstInfo n) with
  | .ok e => return e
  | .error m => throwError m

/-- The block of an inductive type of the environment, quoted. -/
scoped elab "kernel_block% " c:ident : term => do
  let n ← _root_.Lean.Elab.realizeGlobalConstNoOverloadWithInfo c
  match KernelEnv.quoteBlock (← KernelEnv.blockInput n) with
  | .ok e => return e
  | .error m => throwError m

/-- The block of mutual definitions a definition's `all` names, its members quoted. -/
scoped elab "kernel_defns% " c:ident : term => do
  let n ← _root_.Lean.Elab.realizeGlobalConstNoOverloadWithInfo c
  let .defnInfo v ← _root_.Lean.getConstInfo n | throwError "{n} is not a definition"
  let qs ← v.all.mapM fun m => do
    match KernelEnv.quoteConst (← _root_.Lean.getConstInfo m) with
    | .ok e => pure e
    | .error msg => throwError msg
  return KernelEnv.quoteList (_root_.Lean.mkConst ``_root_.Lean.ConstantInfo) qs

/-! ## Equality the kernel decides -/

instance (priority := high) nameDecEq : DecidableEq Name :=
  fun _ _ => decidable_of_iff _ nameEqB_iff
instance literalDecEq : DecidableEq _root_.Lean.Literal := fun _ _ => decidable_of_iff _ litEqB_iff
instance exprDecEq : DecidableEq Expr := fun _ _ => decidable_of_iff _ Expr.eqB_iff
instance constInfoDecEq : DecidableEq ConstInfo :=
  fun _ _ => decidable_of_iff _ Check.ConstInfo.eqB_iff

instance safetyDecEq : DecidableEq _root_.Lean.DefinitionSafety :=
  fun _ _ => decidable_of_iff _ Check.safetyEqB_iff

deriving instance DecidableEq for FieldKind, Field, Constructor, Container, InductiveType,
  InductDecl, Check.Decl, Except

/-! ## Positive controls -/

theorem nat_read : readBlock (kernel_block% Nat) = .ok (.inductDecl false natDecl) := by
  decide +kernel

theorem eq_read : readBlock (kernel_block% Eq) = .ok (.inductDecl false eqDecl) := by
  decide +kernel

/-- `structure PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v)` with fields
`fst : α` and `snd : β`. -/
def pprodDecl : InductDecl where
  uvars := 2
  params := [.sort (.param 0), .sort (.param 1)]
  types := [{ name := `PProd,
              type := .forallE (.sort (.param 0)) (.forallE (.sort (.param 1))
                (.sort (.max (.max (.succ .zero) (.param 0)) (.param 1)))),
              indices := [], level := .max (.max (.succ .zero) (.param 0)) (.param 1),
              ctors := [⟨`PProd.mk, [.sort (.param 0), .sort (.param 1)],
                [⟨.bvar 1, .bvar 1, .param 0, .nonrecursive⟩,
                 ⟨.bvar 1, .bvar 1, .param 1, .nonrecursive⟩], []⟩] }]

theorem pprod_read : readInduct [`u, `v] 2 (kernel_block% PProd).types
    (kernel_block% PProd).levels = .ok pprodDecl := by
  decide +kernel

def natT : Expr := .const natName []

theorem nat_add_read : readConst (kernel_const% Nat.add) =
    .ok (.defnInfo `Nat.add 0 (.forallE natT (.forallE natT natT))
      (.lam natT (.lam natT (.app (.app (.app (.app (.const `Nat.brecOn [.succ .zero])
        (.lam natT (.forallE natT natT))) (.bvar 0)) (.const `Nat.add._f [])) (.bvar 1))))
      .safe) := by
  decide +kernel

theorem nat_succ_read : readConst (kernel_const% Nat.succ) =
    .ok (.ctorInfo natSuccName 0 (.forallE natT natT) natName 1 0 1 false) := by
  decide +kernel

/-- `Nat.rec` as Lean's kernel generated it is the recursor the specification generates from
`Nat`'s block. -/
theorem nat_rec_read : readConst (kernel_const% Nat.rec) =
    .ok (recInfo natDecl false 0) := by
  decide +kernel

/-- The universe parameters, the safety and the names of a block of definitions read. -/
def blockShape :
    Except String Check.Decl → Option (Nat × _root_.Lean.DefinitionSafety × List Name)
  | .ok (.mutualDecl U s defs) => some (U, s, defs.map (·.1))
  | _ => none

theorem nat_add_unsafeRec_read :
    blockShape (readDecl (kernel_const% Nat.add._unsafe_rec)) =
      some (0, .partial, [`Nat.add._unsafe_rec]) := by
  decide +kernel

theorem getTailPos_block_read :
    (blockShape (readDefns (kernel_defns% _root_.Lean.Syntax.getTailPos?._unsafe_rec))).map
      (fun (U, s, ns) => (U, s, ns.length)) = some (0, .partial, 2) := by
  decide +kernel

/-- A type and a default, as the controls of annotations use them. -/
def typeW : Expr := .sort (.succ (.param 0))
def dflt : Expr := .const `d []

theorem outParam_consumed :
    Expr.consumeTypeAnnotations (.app (.const ``outParam [.succ (.succ (.param 0))]) typeW) = typeW := by
  decide +kernel

theorem optParam_consumed :
    Expr.consumeTypeAnnotations (.app (.app (.const ``optParam [.succ (.succ (.param 0))]) typeW) dflt) = typeW := by
  decide +kernel

theorem annotations_consumed :
    Expr.consumeTypeAnnotations (.app (.const ``outParam [.succ (.succ (.param 0))])
      (.app (.app (.const ``optParam [.succ (.succ (.param 0))]) typeW) dflt)) = typeW := by
  decide +kernel

/-- A block's parameters as read, and the binder types of its first type former's declared
type. -/
def paramsAndDomains : Except String Check.Decl → Option (List Expr × List Expr)
  | .ok (.inductDecl _ d) => d.types.head?.map fun t => (d.params, (peelAll t.type).1)
  | _ => none

/-- `class HXor (α : Type u) (β : Type v) (γ : outParam (Type w))`: the parameters read with the
annotation consumed, the type former's declared type keeping it. -/
theorem hxor_params_consumed :
    paramsAndDomains (readBlock (kernel_block% HXor)) =
      some ([.sort (.succ (.param 0)), .sort (.succ (.param 1)), .sort (.succ (.param 2))],
        [.sort (.succ (.param 0)), .sort (.succ (.param 1)),
          .app (.const ``outParam [.succ (.succ (.param 2))]) (.sort (.succ (.param 2)))]) := by
  decide +kernel

/-! ## Negative controls -/

theorem outParam_two_args_kept :
    Expr.consumeTypeAnnotations (.app (.app (.const ``outParam [.succ .zero]) typeW) dflt) =
      .app (.app (.const ``outParam [.succ .zero]) typeW) dflt := by
  decide +kernel

theorem optParam_one_arg_kept :
    Expr.consumeTypeAnnotations (.app (.const ``optParam [.succ .zero]) typeW) =
      .app (.const ``optParam [.succ .zero]) typeW := by
  decide +kernel

theorem other_head_kept : Expr.consumeTypeAnnotations (.app (.const natSuccName []) typeW) =
    .app (.const natSuccName []) typeW := by
  decide +kernel

theorem annotation_under_binder_kept :
    Expr.consumeTypeAnnotations (.forallE (.app (.const ``outParam [.succ .zero]) typeW) typeW) =
      .forallE (.app (.const ``outParam [.succ .zero]) typeW) typeW := by
  decide +kernel

theorem fvar_refused : (readExpr [] (.fvar ⟨`x⟩)).toOption = none := by decide +kernel

theorem mvar_refused : (readExpr [] (.mvar ⟨`m⟩)).toOption = none := by decide +kernel

theorem param_refused : (readLevel [`u] (.param `v)).toOption = none := by decide +kernel

theorem ctor_decl_refused : (readDecl (kernel_const% Nat.succ)).toOption.isNone = true := by
  decide +kernel

theorem block_member_refused :
    (readDecl (kernel_const% _root_.Lean.Syntax.getTailPos?._unsafe_rec)).toOption.isNone =
      true := by
  decide +kernel

theorem syntax_nested_refused :
    readBlock (kernel_block% _root_.Lean.Syntax) = .error nestedMsg := by
  decide +kernel

end Mettapedia.Tools.Formats.Lean.KernelReadControls
