module

public import Mettapedia.Languages.Lean.KernelModule.Coverage
public import Mettapedia.Languages.Lean.Spec.DeclarationFinality

/-!
# Declaration verdicts from the written kernel

A request fixes both the check and its diagnostic call. A failed check
requires a diagnosis of the same input at the same fuel. A verdict requires a derivation,
successful decoding and an explicit host contract.
The statements concern derivations of the rules read from the two source
files. The export reader, host implementation and lowering are separate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open NatLitArith (NatOp)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)

abbrev Facts := Set (FAtom (Fin rows.length))

/-- A call and result derived from the actual rule list, observed at ground values. -/
def Returns (facts : Facts) (head : String) (args : List KVal) (result : KVal) : Prop :=
  ∃ ts w, Derives (rowRule rows) facts (mkApp head ts) w ∧
    sequenceOption (ts.map (evalTerm kEval)) = some args ∧ evalTerm kEval w = some result

variable {facts : Facts} {h : Host}

theorem Returns.sound {head : String} {args : List KVal} {result : KVal}
    (host : HostOK (hostRelations h) facts) (run : Returns facts head args result) :
    specs h head args result := by
  obtain ⟨ts, w, der, read, ans⟩ := run
  have ok := (callSound_mkApp_iff _ _ _ _ _).mp (source_sound h host der) args read
  rwa [ans, strictHS_some] at ok

structure Request where
  ext : KVal
  pg : KVal
  policy : KVal
  env : KVal
  eqns : KVal
  ops : KVal
  fuel : KVal
  decl : KVal

namespace Request

def inputs (r : Request) : List KVal :=
  [r.ext, r.pg, r.policy, r.env, r.eqns, r.ops, r.fuel, r.decl]

def diagnosticInputs (r : Request) : List KVal :=
  [r.ext, r.pg, r.env, r.eqns, r.ops, r.fuel, r.decl]

structure Reads (h : Host) (r : Request) (ext : Bool) (pg : ProjGuardPolicy)
    (policy : AxiomPolicy) (E : Env) (eqL : List Equation) (ops : List NatOp)
    (fuel : ℕ) (d : Decl) : Prop where
  extension : Read.bool r.ext = some ext
  guardPolicy : Read.pg r.pg = some pg
  admission : Read.policy h r.policy = some policy
  environment : Read.env h r.env = some E
  equations : Read.eqns h r.eqns = some eqL
  arithmetic : Read.ops r.ops = some ops
  budget : Read.num r.fuel = some fuel
  declaration : Read.decl h r.decl = some d

variable {r : Request} {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
  {E : Env} {eqL : List Equation} {ops : List NatOp} {fuel : ℕ} {d : Decl}

theorem check_result (host : HostOK (hostRelations h) facts)
    (rd : Reads h r ext pg policy E eqL ops fuel d) {w : KVal}
    (run : Returns facts "decl.check" r.inputs w) :
    Read.bool w = some (checkDecl ext pg policy E eqL ops fuel d) := by
  have ok := run.sound host
  rw [Declarations.Heads.declCheck (S := specs h) (h := h) (F := formers h)] at ok
  exact ok ext pg policy E eqL ops fuel d rd.extension rd.guardPolicy rd.admission
    rd.environment rd.equations rd.arithmetic rd.budget rd.declaration

theorem diagnosis_result (host : HostOK (hostRelations h) facts)
    (rd : Reads h r ext pg policy E eqL ops fuel d) {w : KVal}
    (run : Returns facts "decl.diagnose" r.diagnosticInputs w) :
    Read.diag w = some (diagnose ext pg E eqL ops fuel d) := by
  have ok := run.sound host
  rw [Diagnoses.Heads.declDiagnose (S := specs h) (h := h)] at ok
  exact ok ext pg E eqL ops fuel d rd.extension rd.guardPolicy rd.environment
    rd.equations rd.arithmetic rd.budget rd.declaration

/-- Combine the observable results of the two calls. An absent derivation is
different from a derivation returning an explicit exhaustion diagnosis. -/
inductive Reports (facts : Facts) (r : Request) : Res Unit → Prop where
  | admitted (run : Returns facts "decl.check" r.inputs (.atom "bool.t")) :
      Reports facts r (.ok ())
  | failed {w : KVal} {why : Diagnosis}
      (run : Returns facts "decl.check" r.inputs (.atom "bool.f"))
      (diag : Returns facts "decl.diagnose" r.diagnosticInputs w)
      (read : Read.diag w = some why) :
      Reports facts r (if why.exhausted then .out else .no)

theorem verdict_eq (host : HostOK (hostRelations h) facts)
    (rd : Reads h r ext pg policy E eqL ops fuel d) {a : Res Unit}
    (reported : Reports facts r a) : verdict ext pg policy E eqL ops fuel d = a := by
  cases reported with
  | admitted run =>
    apply verdict_ok_iff.mpr
    exact (Option.some.inj (check_result host rd run)).symm
  | failed run diag read =>
    have hb : checkDecl ext pg policy E eqL ops fuel d = false :=
      (Option.some.inj (check_result host rd run)).symm
    rw [verdict, hb, Option.some.inj ((diagnosis_result host rd diag).symm.trans read)]
    rfl

theorem final_answer (host : HostOK (hostRelations h) facts)
    (rd : Reads h r ext pg policy E eqL ops fuel d) {a : Res Unit}
    (reported : Reports facts r a) (settled : a ≠ .out) :
    Res.Final (fun k => verdict ext pg policy E eqL ops k d) a :=
  ⟨settled, fuel, verdict_eq host rd reported⟩

theorem admission_sound (host : HostOK (hostRelations h) facts)
    (rd : Reads h r ext pg policy E eqL ops fuel d)
    (run : Returns facts "decl.check" r.inputs (.atom "bool.t"))
    {eqs : Equation → Prop} (equations : ∀ df ∈ eqL, eqs df)
    (arithmetic : ∀ U s, ∀ op ∈ ops, op.Family ext pg E eqs U s) :
    TypedDeclStep ext pg policy (E, eqs) (d.env E, d.eqs eqs) :=
  final_ok_sound equations arithmetic (final_answer host rd (.admitted run) (by nofun))

theorem refusal_final (host : HostOK (hostRelations h) facts)
    (rd : Reads h r ext pg policy E eqL ops fuel d) (reported : Reports facts r .no)
    (k : ℕ) : checkDecl ext pg policy E eqL ops k d = false :=
  no_admission (verdict_eq host rd reported) k

#print axioms verdict_eq
#print axioms admission_sound
#print axioms refusal_final

end Request
end Mettapedia.Languages.Lean.KernelModule
