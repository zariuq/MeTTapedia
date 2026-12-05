import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportChainControls

/-! Replay original named applications at every reached prefix, including
the decision made by C after it reads A. The expected roots are assembled
directly from the named participants and their allocation tickets. -/
namespace MixedScopedCheck
open Lean
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open ScopedOpening ScopedOpening.Export
open ScopedOpening.Chain
open ScopedOpening.Controls (Slot D E scope lam caller exportAt blank)
local instance : DecidableEq Controls.S.Srt := inferInstanceAs (DecidableEq Unit)
structure Plan where
  name : String
  source : List (Nat × Nat)
  target : List (Nat × Nat)
  swaps : List Nat
  certificate : Bool
  deriving FromJson
structure PolicyPlan extends Plan where
  registered : Bool
  sourceRuns : Bool
  targetRuns : Bool
  deriving FromJson
structure Order where
  word : List Nat
  admitted : Bool
  deriving FromJson
structure DataSet where
  format : String
  plans : List Plan
  policies : List PolicyPlan
  orders : List Order
  probes : List Json
  deriving FromJson

abbrev W := ScopedTransfers.Schedules.World Controls.S D Controls.outer (Nat × Nat)
def require (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg
def matchOpt {Γ : Ctx E} (x y : Option (Term E Γ ())) := match x,y with
  | none,none => true
  | some a,some b => sameTerm a b
  | _,_ => false

def runWord (w : List (Nat × Nat)) : IO (Option W) := do
  let mut m := start
  let mut a : Option Nat := none
  let mut b := blank
  let mut c := blank
  for z in w do
    let issued := ScopedTransfers.Schedules.step (Single.original book) m z
    if z.1==2 && a.isNone then
      require issued.isNone "C fired before its source was present"
      return none
    let some after := issued | throw <| IO.userError s!"unexpected refusal {z}"
    let some (which,e) := after.history.head? | throw <| IO.userError "missing event"
    require (which==z) "assignment belonged to a different activation"
    if z.1==0 then a := some z.2
    if z.1==1 then b := product z.2
    if z.1==2 then
      let some seen := a | throw <| IO.userError "missing producer"
      let val := Controls.pair (Controls.pair (exportAt seen) (exportAt seen)) (Controls.pair (.var .zero) caller)
      require (sameTerm (e.answer (Activation.key z.2 Slot.matcher)) val) "consumer lost the original producer or caller"
      require (e.demandReads.map Prod.fst == [leftPort] && e.writerReads.map Prod.fst == [leftPort,rightPort])
        "missing or reordered decision"
      c := consumption seen z.2
    else
      require (sameTerm (e.answer (Activation.key z.2 Slot.matcher)) seed && e.demandReads.isEmpty && e.writerReads.isEmpty)
        "wrong producer capture or fabricated reads"
    require (matchOpt (after.roots 0) (some (root ((a.map product).getD blank) b c)) &&
      matchOpt (after.roots 3) (some (lam (exportAt 41))) && (after.roots 4).isNone) "wrong current roots"
    m := after
  return some m

def checkPlan (z : Plan) : IO Unit := do
  let cert := verify z.source z.target z.swaps
  require (cert.isSome == z.certificate) s!"incorrect certificate: {z.name}"
  let some swaps := cert | return ()
  let π := NameAlignment.perm swaps
  let left ← runWord z.source
  let right ← runWord z.target
  match left,right with
  | none,none => pure ()
  | some l,some r =>
    require (matchOpt (r.roots 0) (roots π l.roots 0) && matchOpt (r.roots 3) (roots π l.roots 3) &&
      l.history.length==r.history.length) "misaligned endpoint"
    for (old,e) in l.history do
      let z' := tag π old
      let some (_,e') := r.history.find? (fun en => en.1==z') | throw <| IO.userError "missing original event"
      let expected := record π (readback (Activation.key old.2 Slot.matcher) e)
      require (sameTerm expected.body (e'.answer (Activation.key z'.2 Slot.matcher)) &&
        sameReads expected.demandReads e'.demandReads && sameReads expected.writerReads e'.writerReads) "wrong transported receipt"
  | _,_ => throw <| IO.userError "acceptance changed"

def later (a b c : Nat) : Assignment D D
  | .inl ⟨n,.output⟩ =>
    if n=a then Controls.marker .left else if n=b then Controls.marker .right else if n=c then Controls.marker .caller
    else generator D (Activation.key n Slot.output)
  | .inr 9 => Controls.pair (Controls.marker .right) (Controls.marker .left)
  | other => generator D other

def mark {Γ : Ctx E} : String → IO (Term E Γ ())
  | "a" => pure (Controls.marker .left)
  | "b" => pure (Controls.marker .right)
  | "c" => pure (Controls.marker .caller)
  | "caller" => pure (Controls.pair (Controls.marker .right) (Controls.marker .left))
  | bad => throw <| IO.userError s!"bad label {bad}"

def checkFuture (st : W) (probes : List Json) : IO Unit := do
  let lookup (i : Nat) := (st.history.find? (fun en => en.1.1 == i)).map (fun en => en.1.2)
  let some a := lookup 0 | throw <| IO.userError "missing a"
  let some b := lookup 1 | throw <| IO.userError "missing b"
  let some c := lookup 2 | throw <| IO.userError "missing c"
  let h := later a b c
  let some t := st.roots 0 | throw <| IO.userError "missing root"
  let out := instantiate h t
  for probe in probes do
    let strings : List String ← IO.ofExcept (probe.getObjValAs? _ "values")
    let ok : Bool ← IO.ofExcept (probe.getObjValAs? _ "matches")
    let [xa,ya,xb,yb,x,y,z,cc] := strings | throw <| IO.userError "expected eight observed leaves"
    let pr (l r : String) : IO (Term E scope ()) := do
      return lam (Controls.pair (Controls.pair (← mark l) (← mark r)) (Controls.pair (.var .zero) (← mark "caller")))
    let pc := Controls.pair (Controls.pair (← mark x) (← mark y)) (Controls.pair (← mark z) (← mark cc))
    -- The seed retains its binder references; its original caller was grounded too.
    let expected := Controls.pair (lam (instantiate h seed))
      (Controls.pair (lam (← pr xa ya)) (Controls.pair (lam (← pr xb yb)) (lam pc)))
    require (sameTerm out expected == ok) "future aliases differ"

def check (d : DataSet) : IO Unit := do
  require (d.format=="mixed-scoped-runs-v1" && reservedScopes==({7,41} : Finset Nat)) "wrong specimen inventory"
  for p in d.plans do checkPlan p
  for row in d.orders do
    let word := row.word.zipIdx.map fun (i,j) => (i,j+10)
    let out ← runWord word
    require (out.isSome==row.admitted) "wrong causal order"
    if let some r := out then checkFuture r d.probes
  let raw := JointRound.run (ScopedTransfers.Schedules.step (Single.original numberedBook)) start
  for p in d.policies do
    let cert := Single.check numberedBook (numberedPolicies p.registered) initial reservedScopes p.source p.target p.swaps
    require (cert.isSome == p.certificate && (raw p.source).isSome == p.sourceRuns &&
      (raw p.target).isSome == p.targetRuns) s!"scope-sensitive authority: {p.name}"
  IO.println s!"{d.plans.length} certificates, {d.policies.length} policy footprints, {d.orders.length} orders; checked every admitted future."

end MixedScopedCheck
def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected mixed-scoped-runs.json"
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  MixedScopedCheck.check (← IO.ofExcept (Lean.fromJson? data))
