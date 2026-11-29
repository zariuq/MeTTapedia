import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeFieldSchema

/-! Reconstruction of the source case formula from its typed field schema. -/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldSchema

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open NativeClauseData

def pack (ops : Operations) {context : HOL.Ctx AtomicTy}
    (fields : (field : Field) → HOL.Term Symbol context (field.type ops)) :
    HOL.Term Symbol context (signature ops).state :=
  (.app (.app (.const (.constant ops.c4 (t45 ops) (t45_meaning ops))) (fields .context)) (.app (.app (.const (.constant ops.c4 (t47 ops) (t47_meaning ops))) (fields .names)) (.app (.app (.const (.constant ops.c4 (t49 ops) (t49_meaning ops))) (fields .typeRows)) (.app (.app (.const (.constant ops.c4 (t51 ops) (t51_meaning ops))) (fields .termRows)) (.app (.app (.const (.constant ops.c4 (t53 ops) (t53_meaning ops))) (fields .dbRows)) (.app (.app (.const (.constant ops.c4 (t55 ops) (t55_meaning ops))) (fields .theoremRows)) (.app (.app (.const (.constant ops.c4 (t57 ops) (t57_meaning ops))) (fields .nameMap)) (.app (.app (.const (.constant ops.c4 (t59 ops) (t59_meaning ops))) (fields .typeMap)) (.app (.app (.const (.constant ops.c4 (t61 ops) (t61_meaning ops))) (fields .drops)) (fields .policy))))))))))

def appendRightVar {context tail : HOL.Ctx AtomicTy} {type : HOL.Ty AtomicTy} :
    HOL.Var context type → HOL.Var (context ++ tail) type
  | .vz => .vz
  | .vs previous => .vs (appendRightVar previous)

def prependVar (front : HOL.Ctx AtomicTy) {tail : HOL.Ctx AtomicTy} {type : HOL.Ty AtomicTy}
    (entry : HOL.Var tail type) : HOL.Var (front ++ tail) type :=
  match front with
  | [] => entry
  | _ :: rest => .vs (prependVar rest entry)

def conjunction (ops : Operations) {context : HOL.Ctx AtomicTy}
    (left right : HOL.Formula Symbol context) : HOL.Formula Symbol context :=
  .app (.app (.const (.constant ops.c3 (.function Ty.bool (.function Ty.bool Ty.bool))
    (by simp only [Ty.toHOL_function, Ty.toHOL_bool]))) left) right

def existsOne (ops : Operations) (type : Ty) {context : HOL.Ctx AtomicTy}
    (body : HOL.Formula Symbol (type.toHOL :: context)) : HOL.Formula Symbol context :=
  .app (.const (.constant ops.c2 (.function (.function type Ty.bool) Ty.bool)
    (by simp only [Ty.toHOL_function, Ty.toHOL_bool]))) (.lam body)

def existsMany (ops : Operations) (locals : List Ty) {context : HOL.Ctx AtomicTy} :
    HOL.Formula Symbol (locals.map Ty.toHOL ++ context) → HOL.Formula Symbol context :=
  match locals with
  | [] => fun body => body
  | first :: rest => fun body => existsMany ops rest (existsOne ops first body)

def Syntax.sourceClause {ops : Operations} (spec : Syntax ops) : (signature ops).Clause :=
  existsMany ops spec.locals
    (conjunction ops
      (.eq (.var (prependVar (spec.locals.map Ty.toHOL) (.vs (.vs .vz))))
        (HOL.rename appendRightVar (pack ops spec.before)))
      (conjunction ops
        (.eq (.var (prependVar (spec.locals.map Ty.toHOL) (.vs .vz)))
          (HOL.rename appendRightVar spec.record))
        (conjunction ops
          (.eq (.var (prependVar (spec.locals.map Ty.toHOL) .vz))
            (HOL.rename appendRightVar (pack ops spec.after)))
          (HOL.rename appendRightVar spec.guard))))

open Lean Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open NativeClauseData

declare_syntax_cat nativeSchemaWrite
syntax ident " := " term : nativeSchemaWrite
syntax "native_record_literal%" term:max "[" term,* "]" "[" nativeSchemaWrite,* "]"
    term:max term:max : term

/-- Expand the fixed typed field layout and write table before checking the
native clause. The record's field eliminator remains part of the result. -/
macro_rules
  | `(native_record_literal% $ops [$introduced,*] [$updates,*] $record $guard) => do
      let fields := #[`context, `names, `typeRows, `termRows, `dbRows, `theoremRows,
        `nameMap, `typeMap, `drops, `policy]
      let mut values : NameMap Term := {}
      let mut writes : Array Term := #[]
      for update in updates.getElems do
        match update with
        | `(nativeSchemaWrite| $name:ident := $value) =>
          let key := name.getId
          unless fields.contains key do
            Macro.throwErrorAt name "unknown native record field"
          if values.contains key then
            Macro.throwErrorAt name "duplicate native record write"
          values := values.insert key value
          writes := writes.push ⟨mkIdent (``Field ++ key)⟩
        | _ => Macro.throwUnsupported
      let mut before : Array Term := #[]
      let mut after : Array Term := #[]
      for key in fields do
        let position := before.size
        let mut index ← `(.vz)
        for _ in [:introduced.getElems.size + fields.size - 1 - position] do
          index ← `(.vs $index)
        let value ← `(.var $index)
        before := before.push value
        after := after.push ((values.find? key).getD value)
      let #[b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] := before | Macro.throwUnsupported
      let #[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] := after | Macro.throwUnsupported
      let suffix ← `([t5 $ops, t12 $ops, t13 $ops, t13 $ops, t12 $ops,
        t8 $ops, t11 $ops, t8 $ops, t4 $ops, t1 $ops])
      let `([$locals,*]) := suffix | Macro.throwUnsupported
      let locals := introduced.getElems ++ locals.getElems
      `(({
          locals := [$locals,*],
          before := fun
            | .context => $b0
            | .names => $b1
            | .typeRows => $b2
            | .termRows => $b3
            | .dbRows => $b4
            | .theoremRows => $b5
            | .nameMap => $b6
            | .typeMap => $b7
            | .drops => $b8
            | .policy => $b9,
          after := fun
            | .context => $a0
            | .names => $a1
            | .typeRows => $a2
            | .termRows => $a3
            | .dbRows => $a4
            | .theoremRows => $a5
            | .nameMap => $a6
            | .typeMap => $a7
            | .drops => $a8
            | .policy => $a9,
          record := $record,
          guard := $guard,
          writes := [$writes,*],
          writes_distinct := by decide,
          unchanged := by
            intro field absent
            cases field <;> simp_all } : Syntax $ops))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldSchema
