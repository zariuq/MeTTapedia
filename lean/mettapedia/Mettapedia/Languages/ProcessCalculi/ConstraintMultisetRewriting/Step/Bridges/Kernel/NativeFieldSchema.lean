module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeClauseReadback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.PreparedRules
public import Mettapedia.Languages.HOLLight.ExportCodec

@[expose] public section

/-!
# Interpreted field schemas for a record specification

A record specification has two parts. Its field index (`FieldIndex`) names the fields of the state record
and the order in which the state nests them. Its source signature (`RecordSignature`) gives the source
type of each field, the source product operator with its pair constructor and projections, the record
type of a case, and the constants of the case theorem. Every definition and theorem here is stated for
an arbitrary specification; a native kernel's record is one instance.

A schema retains its typed source expressions for the old fields, new fields, record and guard. Its
interpreted transform rule reads every unchanged field and takes every changed field. This
conservative footprint is explicit; no concurrency or word-layout optimization is inferred from it.

The schemas are a semantic presentation. Their guard denotation uses the source model's constants.
Executing those operators on arrays and producing the witness certificate are separate refinement
obligations.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldSchema

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

universe w

/-- **A field index**: the fields of a state record, each once, in the order the state nests them: the
front fields, outermost first, then the last field. -/
class FieldIndex (Field : Type) where
  front : List Field
  last : Field
  nodup : (front ++ [last]).Nodup
  complete : ∀ field, field ∈ front ++ [last]

namespace FieldIndex

variable {Field : Type} [FieldIndex Field]

/-- Every field, in nesting order. -/
def all : List Field := front ++ [last]

theorem mem_all (field : Field) : field ∈ (all : List Field) := complete field

theorem all_nodup : (all : List Field).Nodup := nodup

end FieldIndex

/-- **The source signature of a field record**: the source type of each field; the source product
operator with its pair constructor and its first and second projections, which nest the fields into the
state; the record type of a case; and the constants of the case theorem: its step, the disjunction of
its cases, and the conjunction and existential of each case. -/
structure RecordSignature (Field : Type) where
  type : Field → Ty
  product : TypeOp
  pair : Const
  first : Const
  second : Const
  record : Ty
  step : Const
  disjunction : Const
  conjunction : Const
  existential : Const

namespace RecordSignature

variable {Field : Type} [FieldIndex Field] (R : RecordSignature Field)

/-- The HOL type of a field. -/
def fieldType (field : Field) : HOL.Ty AtomicTy := (R.type field).toHOL

/-- The source type that nests the fields `fields`, then the last field, as pairs. -/
def nest : List Field → Ty
  | [] => R.type FieldIndex.last
  | field :: rest => .op R.product [R.type field, nest rest]

/-- The source type of the state: every field, nested in order. -/
def state : Ty := R.nest FieldIndex.front

/-- **The case-table signature of the specification**: the state, the record, the step constant at
`state → record → state → bool` and the disjunction at `bool → bool → bool`. -/
def signature : NativeClauseReadback.Signature where
  state := R.state.toHOL
  record := R.record.toHOL
  step := .const (.constant R.step (.function R.state (.function R.record (.function R.state .bool)))
    (by simp only [Ty.toHOL_function, Ty.toHOL_bool]))
  disjunction := .const (.constant R.disjunction (.function .bool (.function .bool .bool))
    (by simp only [Ty.toHOL_function, Ty.toHOL_bool]))

end RecordSignature

variable {Field : Type} [DecidableEq Field] [FieldIndex Field]

/-- **A typed field-update case**: its local unknowns; the old and the new value of every field, the
record and the guard, as typed source expressions over the locals; and the fields it writes, each
once. Every other field keeps its value. -/
structure Syntax (R : RecordSignature Field) where
  locals : List Ty
  before : (field : Field) → HOL.Term Symbol (locals.map Ty.toHOL) (R.fieldType field)
  after : (field : Field) → HOL.Term Symbol (locals.map Ty.toHOL) (R.fieldType field)
  record : HOL.Term Symbol (locals.map Ty.toHOL) R.signature.record
  guard : HOL.Formula Symbol (locals.map Ty.toHOL)
  writes : List Field
  writes_distinct : writes.Nodup
  unchanged : ∀ field, field ∉ writes → after field = before field

/-- The fields a case reads: those it does not write, in nesting order. -/
def Syntax.reads {R : RecordSignature Field} (spec : Syntax R) : List Field :=
  FieldIndex.all.filter (fun field => field ∉ spec.writes)

variable {R : RecordSignature Field} {n : Nat}

abbrev Value (table : Fin n → Syntax R)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) :=
  (Σ field : Field, HOL.Ty.denote.{0,w+1} model.Carrier (R.fieldType field)) ⊕
    ((Σ index : Fin n, model.Valuation ((table index).locals.map Ty.toHOL)) ⊕ Prop)

def localFrame (table : Fin n → Syntax R)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol)
    (domains : model.InhabitedDomains) (index : Fin n) : InterpretedFrames.Frame.{w+1} where
  Carrier := model.Valuation ((table index).locals.map Ty.toHOL)
  nonempty := ⟨fun {type} _ => domains.witness type⟩

def cell (table : Fin n → Syntax R)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) {context : HOL.Ctx AtomicTy}
    (fields : (field : Field) → HOL.Term Symbol context (R.fieldType field))
    (field : Field) (values : model.Valuation context) : Value table model :=
  .inl ⟨field, model.denote (fields field) values⟩

def schema (table : Fin n → Syntax R)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol)
    (domains : model.InhabitedDomains) (index : Fin n) :
    PreparedRules.Schema (Value table model) where
  locals := localFrame table model domains index
  certificate values := .inr (.inl ⟨index, values⟩)
  certificate_injective := by
    intro first second same
    apply eq_of_heq
    exact (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj same))).2
  proposition proposition := .inr (.inr proposition)
  proposition_injective := by
    intro first second same
    simpa only [Sum.inr.injEq] using same
  take := (table index).writes.map (cell table model (table index).before)
  read := (table index).reads.map (cell table model (table index).before)
  produce := (table index).writes.map (cell table model (table index).after)
  guard values := (model.denote (table index).guard values).down

def program (table : Fin n → Syntax R)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) (domains : model.InhabitedDomains) :
    RuleSyntax.Program (InterpretedFrames.Terms (Value table model)) :=
  ⟨Fin n, fun index => (schema table model domains index).rule⟩

theorem program_finite (table : Fin n → Syntax R)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) (domains : model.InhabitedDomains) :
    Finite (program table model domains).Site :=
  inferInstanceAs (Finite (Fin n))

/-- The site of the schema of a table entry: its index. -/
def ruleSite (table : Fin n → Syntax R)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol)
    (domains : model.InhabitedDomains) (index : Fin n) :
    (program table model domains).Occurrences (schema table model domains index).rule :=
  ⟨index, rfl⟩

theorem all_fields_accounted (spec : Syntax R) (field : Field) :
    field ∈ spec.writes ∨ field ∈ spec.reads := by
  by_cases written : field ∈ spec.writes
  · exact Or.inl written
  · right
    exact List.mem_filter.mpr ⟨FieldIndex.mem_all field, by simpa using written⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldSchema
