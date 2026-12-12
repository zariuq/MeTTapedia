module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeFieldSchema

@[expose] public section

/-! Reconstruction of the source case formula from its typed field schema: the state is the fields
nested by the source pair, and a case is the existential closure over its locals of the conjunction of
its three equations and its guard. -/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldSchema

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

variable {Field : Type} [FieldIndex Field] (R : RecordSignature Field)

/-- The source pair constructor at a field and the nesting of the fields after it. -/
def pairConstant {context : HOL.Ctx AtomicTy} (field : Field) (rest : List Field) :
    HOL.Term Symbol context
      ((R.type field).toHOL.arr ((R.nest rest).toHOL.arr (R.nest (field :: rest)).toHOL)) :=
  .const (.constant R.pair (.function (R.type field) (.function (R.nest rest) (R.nest (field :: rest))))
    (by simp only [Ty.toHOL_function]))

/-- The fields `fields`, then the last field, nested by the source pair. -/
def packFrom {context : HOL.Ctx AtomicTy}
    (values : (field : Field) → HOL.Term Symbol context (R.fieldType field)) :
    (fields : List Field) → HOL.Term Symbol context (R.nest fields).toHOL
  | [] => values FieldIndex.last
  | field :: rest => .app (.app (pairConstant R field rest) (values field)) (packFrom values rest)

/-- **The packed state**: every field, nested in order by the source pair. -/
def pack {context : HOL.Ctx AtomicTy}
    (fields : (field : Field) → HOL.Term Symbol context (R.fieldType field)) :
    HOL.Term Symbol context R.signature.state :=
  packFrom R fields FieldIndex.front

def appendRightVar {context tail : HOL.Ctx AtomicTy} {type : HOL.Ty AtomicTy} :
    HOL.Var context type → HOL.Var (context ++ tail) type
  | .vz => .vz
  | .vs previous => .vs (appendRightVar previous)

def prependVar (front : HOL.Ctx AtomicTy) {tail : HOL.Ctx AtomicTy} {type : HOL.Ty AtomicTy}
    (entry : HOL.Var tail type) : HOL.Var (front ++ tail) type :=
  match front with
  | [] => entry
  | _ :: rest => .vs (prependVar rest entry)

def conjunction {context : HOL.Ctx AtomicTy}
    (left right : HOL.Formula Symbol context) : HOL.Formula Symbol context :=
  .app (.app (.const (.constant R.conjunction (.function Ty.bool (.function Ty.bool Ty.bool))
    (by simp only [Ty.toHOL_function, Ty.toHOL_bool]))) left) right

def existsOne (type : Ty) {context : HOL.Ctx AtomicTy}
    (body : HOL.Formula Symbol (type.toHOL :: context)) : HOL.Formula Symbol context :=
  .app (.const (.constant R.existential (.function (.function type Ty.bool) Ty.bool)
    (by simp only [Ty.toHOL_function, Ty.toHOL_bool]))) (.lam body)

def existsMany (locals : List Ty) {context : HOL.Ctx AtomicTy} :
    HOL.Formula Symbol (locals.map Ty.toHOL ++ context) → HOL.Formula Symbol context :=
  match locals with
  | [] => fun body => body
  | first :: rest => fun body => existsMany rest (existsOne R first body)

variable {R} [DecidableEq Field]

def Syntax.sourceClause (spec : Syntax R) : R.signature.Clause :=
  existsMany R spec.locals
    (conjunction R
      (.eq (.var (prependVar (spec.locals.map Ty.toHOL) (.vs (.vs .vz))))
        (HOL.rename appendRightVar (pack R spec.before)))
      (conjunction R
        (.eq (.var (prependVar (spec.locals.map Ty.toHOL) (.vs .vz)))
          (HOL.rename appendRightVar spec.record))
        (conjunction R
          (.eq (.var (prependVar (spec.locals.map Ty.toHOL) .vz))
            (HOL.rename appendRightVar (pack R spec.after)))
          (HOL.rename appendRightVar spec.guard))))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldSchema
