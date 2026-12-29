module

public import Mettapedia.Tools.Formats.Lean.KernelEnv
public import Mettapedia.Languages.Lean.Spec.CheckCache
public meta import Mettapedia.Tools.Formats.Lean.KernelEnv
public meta import Mettapedia.Languages.Lean.Spec.CheckCache
public meta import Lean.Util.FoldConsts

/-!
# `Init.Prelude` through the checker

Every declaration of `Init.Prelude`, as Lean's kernel received it, read (`KernelRead`) and checked
by `Check.checkDecl` (or, under `cache`, by the cached search `Check.checkDeclC`, which decides
exactly as `Check.checkDecl` does: `Check.checkDeclC_eq`) in an order in which each declaration
follows those it mentions, the environment extended by each declaration admitted. A `partial` or
`unsafe` definition is read with the block of mutual definitions its `all` names, as one
declaration.

An admission is the checker's verdict computed by Lean's evaluation of its code, not a theorem:
`checkDecl_sound` turns the same verdict into the specification's admission once the kernel
computes it, as the replays do, if the parameters of a block are written in the type of its first
type former, which is tested too (`Check.Decl.parametersB`). Each declaration is checked at the fuels
of a ladder in turn, until the checker admits it or refuses it with fuel to spare: the searches of a
declaration answered with fuel to spare are answered alike at every larger fuel (`Check.sortRes_mono`,
`Check.checkRes_mono`, and for a block's claims `Check.blockClaims_mono`), so only the end of the
fuel climbs the ladder.
A refusal is classified: a reader gap, a nested block (which the reader does not take),
declarations that mention each other, a declaration that mentions a refused one, a block the
block check refuses, or a type or a value the checker refuses with fuel to spare, with the
smallest subterm the checker does not type. A refusal with fuel to spare is the checker's
incompleteness or the declaration's error, never the fuel's. The end of the fuel at the ladder's
last fuel, in the search for the type's sort, the value's type, or a block's sorts or claims, is no
refusal: such declarations, and those that mention them, are reported apart, each with its size.
An admitted declaration whose records differ from Lean's is reported.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PreludeRun

open _root_.Lean Meta
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.KernelRead Mettapedia.Tools.Formats.Lean.KernelEnv

/-! ## 1. Declarations in an order the kernel accepts -/

/-- A declaration as the kernel receives it: a constant, the inductive block of a type former,
the block of mutual `partial` or `unsafe` definitions a definition's `all` names, or the
quotient. -/
inductive Group where
  | const (n : Name)
  | block (n : Name)
  | defns (n : Name)
  | quot
  deriving BEq, Hashable, Inhabited

def Group.name : Group → Name
  | .const n | .block n | .defns n => n
  | .quot => `Quot

def groupOf (env : Environment) (n : Name) : Option Group :=
  match env.find? n with
  | some (.inductInfo v) => some (.block (v.all.headD n))
  | some (.ctorInfo v) =>
    match env.find? v.induct with
    | some (.inductInfo w) => some (.block (w.all.headD v.induct))
    | _ => none
  | some (.recInfo v) => some (.block (v.all.headD n))
  | some (.quotInfo _) => some .quot
  | some (.defnInfo v) =>
    if v.safety matches .safe then some (.const n) else some (.defns (v.all.headD n))
  | some _ => some (.const n)
  | none => none

/-- The members of the block of mutual definitions that `n`'s `all` names. -/
def defnsOf (env : Environment) (n : Name) : List ConstantInfo :=
  (match env.find? n with
    | some (.defnInfo v) => v.all
    | _ => [n]).filterMap env.find?

/-- The terms the kernel receives for a declaration. -/
def terms (env : Environment) : Group → List Expr
  | .const n =>
    match env.find? n with
    | some ci => ci.type :: (ci.value? (allowOpaque := true)).toList
    | none => []
  | .defns n =>
    (defnsOf env n).flatMap fun ci => ci.type :: (ci.value? (allowOpaque := true)).toList
  | .block n =>
    match env.find? n with
    | some (.inductInfo v) => v.all.flatMap fun t =>
      match env.find? t with
      | some (.inductInfo w) => w.type :: w.ctors.filterMap fun c => (env.find? c).map (·.type)
      | _ => []
    | _ => []
  | .quot =>
    [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind].filterMap fun c => (env.find? c).map (·.type)

/-- The declarations a declaration rests on: those of the constants its terms mention, and those
its literals need, as the kernel needs them declared first. A string literal is typed through
`String.ofList` and `Char.ofNat`, whose own declarations bring `String`, `List` and `Char`; a
natural-number literal is typed `Nat`. -/
def deps (env : Environment) (g : Group) : List Group :=
  let ts := terms env g
  let names := ts.foldl (fun s e => s ++ e.getUsedConstantsAsSet) ({} : NameSet)
  let names :=
    if ts.any fun e => (e.find? fun x => x matches .lit (.strVal _)).isSome then
      (names.insert ``String.ofList).insert ``Char.ofNat
    else names
  let names :=
    if ts.any fun e => (e.find? fun x => x matches .lit (.natVal _)).isSome then
      names.insert ``Nat
    else names
  names.toList.filterMap fun n =>
    match groupOf env n with
    | some g' => if g' == g then none else some g'
    | none => none

/-- The declarations of the module `m`, each after those it mentions; the declarations met again
while their own are being placed lie on a cycle. -/
partial def kernelOrder (env : Environment) (m : Name) : Array Group × Array Group := Id.run do
  let some idx := env.getModuleIdx? m | return (#[], #[])
  let names := (env.header.moduleData[idx.toNat]!.constNames).qsort (·.toString < ·.toString)
  let mut state : Std.HashMap Group Bool := {}
  let mut order : Array Group := #[]
  let mut cycles : Array Group := #[]
  let rec visit (g : Group) (st : Std.HashMap Group Bool) (ord cyc : Array Group) :
      Std.HashMap Group Bool × Array Group × Array Group :=
    match st[g]? with
    | some true => (st, ord, cyc)
    | some false => (st, ord, cyc.push g)
    | none =>
      let (st, ord, cyc) := (deps env g).foldl (fun (st, ord, cyc) d => visit d st ord cyc)
        (st.insert g false, ord, cyc)
      (st.insert g true, ord.push g, cyc)
  for n in names do
    if let some g := groupOf env n then
      (state, order, cycles) := visit g state order cycles
  return (order, cycles)

/-! ## 2. The run -/

inductive Verdict where
  | admitted (fuel : Nat)
  | reader (msg : String)
  | nested
  | mutual
  | dependent (on : Name)
  | waits (on : Name)
  | block
  | type (witness : String)
  | value (witness : String)
  | exhausted (part : String)
  | side
  deriving Inhabited

def Verdict.cls : Verdict → String
  | .admitted _ => "admitted"
  | .reader _ => "reader gap"
  | .nested => "nested block"
  | .mutual => "mutual declarations"
  | .dependent _ => "mentions a refused declaration"
  | .waits _ => "mentions a declaration whose fuel ended"
  | .block => "block check refused"
  | .type _ => "type's sort not established"
  | .value _ => "value not checked"
  | .exhausted _ => "fuel ended"
  | .side => "side condition"

def Verdict.detail : Verdict → String
  | .reader m | .type m | .value m => m
  | .exhausted p => s!"in the {p}"
  | .dependent n | .waits n => s!"on {n}"
  | .admitted f => s!"at fuel {f}"
  | _ => ""

structure State where
  rcis : List Spec.ConstInfo := []
  q : Bool := false
  eqL : List Spec.Equation := []
  refused : NameSet := {}
  pending : NameSet := {}

def policy : Spec.AxiomPolicy := { allowUnsafe := true, allowPartial := true }

def safetyOf : Spec.Check.Decl → DefinitionSafety
  | .axiomDecl _ _ _ u | .inductDecl u _ => if u then .unsafe else .safe
  | .defnDecl _ _ _ _ .unsafe => .unsafe
  | .mutualDecl _ s _ => s
  | .defnDecl .. | .opaqueDecl .. | .thmDecl .. | .quotDecl => .safe

def levelStr : Lean4Lean.VLevel → String
  | .zero => "0"
  | .succ l => s!"{levelStr l}+1"
  | .max a b => s!"max({levelStr a},{levelStr b})"
  | .imax a b => s!"imax({levelStr a},{levelStr b})"
  | .param i => s!"u{i}"

/-- A term, abbreviated below depth `d`. -/
def exprStr : Nat → Spec.Expr → String
  | 0, _ => "…"
  | _ + 1, .bvar i => s!"#{i}"
  | _ + 1, .sort l => s!"Sort {levelStr l}"
  | _ + 1, .const c ls => if ls.isEmpty then c.toString else s!"{c}.{ls.map levelStr}"
  | d + 1, .app f a => s!"({exprStr d f} {exprStr d a})"
  | d + 1, .lam A b => s!"(λ {exprStr d A}, {exprStr d b})"
  | d + 1, .forallE A b => s!"(Π {exprStr d A}, {exprStr d b})"
  | d + 1, .letE A v b => s!"(let {exprStr d A} := {exprStr d v}; {exprStr d b})"
  | _ + 1, .lit (.natVal n) => toString n
  | _ + 1, .lit (.strVal x) => x.quote
  | d + 1, .proj t i x => s!"{exprStr d x}.{t}.{i}"

/-- The smallest subterm of `e`, in its context, to which the checker gives no type while it gives
one to each of the subterm's own parts: where the checker's incompleteness, or the term's error,
lies. `none` when the checker types `e`. -/
partial def smallestFailure (st : State) (U : Nat) (s : DefinitionSafety) (fuel : Nat)
    (Γ : List Spec.LocalDecl) (e : Spec.Expr) : Option (List Spec.LocalDecl × Spec.Expr) :=
  let E := Spec.Check.envOf st.rcis st.q
  match Spec.Check.synth true .semEqZero E st.eqL [] U s fuel Γ e e with
  | some _ => none
  | none =>
    let parts : List (List Spec.LocalDecl × Spec.Expr) :=
      match e with
      | .app f a => [(Γ, f), (Γ, a)]
      | .lam A b | .forallE A b => [(Γ, A), (.cdecl A :: Γ, b)]
      | .letE A v b => [(Γ, A), (Γ, v), (.ldecl A v :: Γ, b)]
      | .proj _ _ x => [(Γ, x)]
      | _ => []
    match parts.findSome? fun (Γ', x) => smallestFailure st U s fuel Γ' x with
    | some r => some r
    | none => some (Γ, e)

def Res.isOut {α : Type} : Spec.Check.Res α → Bool
  | .out => true
  | _ => false

/-- Why the checker refuses a declaration at `fuel`, and whether the refusal is the same at every
larger fuel: it is when the searches it rests on ended with fuel to spare (`Check.sortRes_mono`,
`Check.checkRes_mono`; for a block, `Check.checkB_true_mono` when the block passes its check and
a side condition refuses it, `Check.checkB_eq_false_of_no` when its claims are refused, and
`Check.checkB_mono` when a claim is refused). Under `cache` the searches run by the cached
search, which gives the same answers (`Check.sortResC_eq`, `Check.checkResC_eq`,
`Check.sortOfC_eq`, `Check.checkBC_eq`). -/
def diagnose (st : State) (fuel : Nat) (d : Spec.Check.Decl) (cache : Bool := false) :
    Verdict × Bool :=
  let E := Spec.Check.envOf st.rcis st.q
  let s := safetyOf d
  let claim (E : Spec.Env) (c : Spec.Block.Claim) : Spec.Check.Res Unit :=
    if cache then
      Spec.Check.checkResC true .semEqZero E st.eqL [] c.1 s fuel (c.2.1.map .cdecl) c.2.2.1
        c.2.2.2.1 c.2.2.2.2
    else Spec.Check.claimRes true .semEqZero E st.eqL s fuel c
  let sortOf (E : Spec.Env) : Spec.Block.SortOracle :=
    if cache then Spec.Check.sortOfC true .semEqZero E st.eqL s fuel
    else Spec.Check.sortOf true .semEqZero E st.eqL s fuel
  let fieldOracle (E : Spec.Env) : Spec.Block.FieldOracle :=
    if cache then Spec.Check.fieldOracleC true .semEqZero E st.eqL s fuel
    else Spec.Check.fieldOracle true .semEqZero E st.eqL s fuel
  let witness (st : State) (U : Nat) (e : Spec.Expr) : String :=
    match smallestFailure st U s fuel [] e with
    | some (Γ, x) => s!"at depth {Γ.length}: {exprStr 6 x}"
    | none => "every subterm typed; the type comparison fails"
  -- each declared constant's universe parameters, type and value
  let tvs : List (Nat × Spec.Expr × Option Spec.Expr) :=
    match d with
    | .axiomDecl _ U ty _ => [(U, ty, none)]
    | .defnDecl _ U ty v _ | .thmDecl _ U ty v | .opaqueDecl _ U ty v _ => [(U, ty, some v)]
    | .mutualDecl U _ defs => defs.map fun (_, ty, v) => (U, ty, some v)
    | _ => []
  -- values are checked with an `unsafe` definition, or a block of definitions, declared
  let stV : State := match d with
    | .defnDecl nm U ty v .unsafe => { st with rcis := .defnInfo nm U ty v .unsafe :: st.rcis }
    | .mutualDecl U s defs =>
      { st with rcis := (Spec.Check.mutualRecords U s defs).reverse ++ st.rcis }
    | _ => st
  match d with
  | .inductDecl u b =>
    let ET := (Spec.Block.typeInfos b u).foldl Spec.Check.extendN E
    if (if cache then Spec.Check.checkBC true .semEqZero E st.eqL s fuel ET b
        else Spec.Check.checkB true .semEqZero E ET st.eqL s fuel b) then (.side, true)
    else
      match Spec.Block.blockClaims (sortOf E) (fieldOracle ET) b with
      | .ok (cs, csT) =>
        if cs.any (fun c => Res.isOut (claim E c)) || csT.any (fun c => Res.isOut (claim ET c))
        then (.exhausted "block's claims", false)
        else (.block, true)
      | .no => (.block, true)
      | .out => (.exhausted "block's sorts", false)
  | _ =>
    let sorts := tvs.findSome? fun (U, ty, _) =>
      match (if cache then Spec.Check.sortResC true .semEqZero E st.eqL [] U s fuel [] ty
          else Spec.Check.sortRes true .semEqZero E st.eqL [] U s fuel ty) with
      | .out => some (Verdict.exhausted "type's sort", false)
      | .no => some (.type (witness st U ty), true)
      | .ok _ => none
    let values := fun (_ : Unit) => tvs.findSome? fun (U, ty, v?) => v?.bind fun v =>
      match (if cache then
          Spec.Check.checkResC true .semEqZero (Spec.Check.envOf stV.rcis stV.q) st.eqL [] U s
            fuel [] v v ty
        else
          Spec.Check.checkRes true .semEqZero (Spec.Check.envOf stV.rcis stV.q) st.eqL [] U s
            fuel [] v v ty) with
      | .ok _ => none
      | .out => some (Verdict.exhausted "value's type", false)
      | .no => some (.value (witness stV U v), true)
    match sorts with
    | some r => r
    | none => (values ()).getD (.side, true)

/-- The verdict on `d` and the fuel it is reached at: admitted at the first fuel of `fuels` at
which the checker admits it, if the parameters of a block are written in its type, or refused at
the first fuel at which no search ends with the fuel, or at the last; under `cache`, by the cached
search, with the same verdicts
(`Check.checkDeclC_eq`). -/
def climb (st : State) (d : Spec.Check.Decl) (fuels : List Nat) (cache : Bool := false) :
    Verdict × Nat :=
  match fuels with
  | [] => (.exhausted "empty ladder", 0)
  | f :: fs =>
    let E := Spec.Check.envOf st.rcis st.q
    if d.parametersB && (if cache then Spec.Check.checkDeclC true .semEqZero policy E st.eqL [] f d
        else Spec.Check.checkDecl true .semEqZero policy E st.eqL [] f d)
    then (.admitted f, f)
    else
      match diagnose st f d cache, fs with
      | (v, true), _ | (v, _), [] => (v, f)
      | (_, false), _ :: _ => climb st d fs cache

/-- The records Lean holds for the names of `d`'s records, against `d`'s. -/
def recordsDiffer (env : Environment) (d : Spec.Check.Decl) : List Name :=
  d.infos.filterMap fun ci =>
    match env.find? ci.name with
    | some lci =>
      match readConst lci with
      | .ok r => if Spec.Check.ConstInfo.eqB r ci then none else some ci.name
      | .error _ => some ci.name
    | none => some ci.name

/-- The size of a declaration's terms, for choosing the smallest witness of a class. -/
def size (env : Environment) (g : Group) : Nat :=
  (terms env g).foldl (fun n e => n + e.sizeWithoutSharing) 0

/-- Whether a verdict admits the declaration, refuses it, or leaves it pending on the fuel. -/
def Verdict.kind : Verdict → String
  | .admitted _ => "admitted"
  | .exhausted _ | .waits _ => "pending"
  | _ => "refused"

/-- A declaration's verdict, the fuel it was reached at (`0` when the checker did not run), the
time to reach it and the declaration's size. -/
structure Entry where
  name : Name
  verdict : Verdict
  fuel : Nat
  ms : Nat
  size : Nat

structure Report where
  read : Nat := 0
  verdicts : Array Entry := #[]
  records : Array Name := #[]
  cycles : Array Name := #[]
  totalMs : Nat := 0

/-- The declaration a verdict on `n` traces back to, through declarations that mention refused or
pending ones, within `k` links. -/
def Report.root (byName : Std.HashMap Name Verdict) : Nat → Name → Name
  | 0, n => n
  | k + 1, n =>
    match byName[n]? with
    | some (.dependent d) | some (.waits d) => Report.root byName k d
    | _ => n

def Report.print (r : Report) (examples : Nat := 5) : IO Unit := do
  IO.println s!"declarations read: {r.read}; time {r.totalMs} ms"
  let fuels := r.verdicts.foldl (fun (acc : Std.HashMap Nat Nat) e =>
    match e.verdict with
    | .admitted f => acc.insert f (acc.getD f 0 + 1)
    | _ => acc) {}
  IO.println s!"admitted by fuel: {fuels.toList.mergeSort (·.1 ≤ ·.1)}"
  let byName : Std.HashMap Name Verdict :=
    r.verdicts.foldl (fun acc e => acc.insert e.name e.verdict) {}
  let classes := r.verdicts.foldl (fun (acc : Array String) e =>
    if acc.contains e.verdict.cls then acc else acc.push e.verdict.cls) #[]
  for c in classes do
    let vs := r.verdicts.filter fun e => e.verdict.cls == c
    IO.println s!"{c}: {vs.size}"
    if c != "admitted" then
      let vs := vs.qsort fun a b => a.size < b.size
      -- the declarations whose fuel ended are listed in full, to be revisited
      let pending := c == Verdict.cls (.exhausted "") || c == Verdict.cls (.waits .anonymous)
      for e in vs.toList.take (if pending then vs.size else examples) do
        IO.println s!"  {e.name} (size {e.size}) {e.verdict.detail}"
      -- the declarations that mention refused or pending ones, by the declaration they trace to
      if c == Verdict.cls (.dependent .anonymous) || c == Verdict.cls (.waits .anonymous) then
        let roots := vs.foldl (fun (acc : Std.HashMap Name Nat) e =>
          let rt := Report.root byName r.read e.name
          acc.insert rt (acc.getD rt 0 + 1)) {}
        for (rt, k) in roots.toList.mergeSort (fun a b => a.2 ≥ b.2) do
          IO.println s!"  traced to {rt} ({(byName[rt]?.map Verdict.cls).getD "?"}): {k}"
  let refused := r.verdicts.filter fun e => e.verdict.kind == "refused"
  IO.println s!"refused: {refused.size}"
  IO.println s!"admitted with records differing from Lean's: {r.records.size} \
    {r.records.toList.take examples}"
  IO.println s!"on a cycle: {r.cycles.size} {r.cycles.toList.take examples}"
  let slow := r.verdicts.qsort (fun a b => a.ms > b.ms)
  IO.println s!"slowest (ms): {(slow.toList.take examples).map fun e => (e.name, e.ms)}"

/-- The verdicts as tab-separated values, a line of column names first, then one line per
declaration: its position, its name, its kind (`admitted`, `refused` or `pending`), its class,
the fuel its verdict was reached at (`-` when the checker did not run), the time to reach it, its
size and the verdict's detail. -/
def Report.tsv (r : Report) : String := Id.run do
  let mut out := "seq\tname\tkind\tclass\tfuel\tms\tsize\tdetail\n"
  for e in r.verdicts, i in [1:r.verdicts.size + 1] do
    let fuel := if e.fuel == 0 then "-" else toString e.fuel
    -- a detail's line breaks and tabs become spaces, so that each declaration keeps one line
    let detail := (e.verdict.detail.replace "\n" " ").replace "\t" " "
    out := out ++ s!"{i}\t{e.name}\t{e.verdict.kind}\t{e.verdict.cls}\t{fuel}\t{e.ms}\t\
      {e.size}\t{detail}\n"
  return out

/-- Check `order` in turn, each declaration on the ladder `fuels` (`climb`), the environment
extended by each admitted. -/
def runGroups (env : Environment) (order cycles : Array Group) (fuels : List Nat)
    (trace : Bool := false) (cache : Bool := false) : MetaM (Report × State) :=
    withEnv env do
  -- the process's own error stream, which `#eval` does not collect, for progress as it happens
  let err? ← if trace then some <$> IO.FS.Handle.mk "/dev/stderr" .append else pure none
  let t0 ← IO.monoMsNow
  let cyc : NameSet := cycles.foldl (fun s g => s.insert g.name) {}
  let mut st : State := {}
  let mut rep : Report := { cycles := cycles.map (·.name) }
  for g in order do
    rep := { rep with read := rep.read + 1 }
    if let some err := err? then
      err.putStrLn s!"> {g.name}"
      err.flush
    let t1 ← IO.monoMsNow
    let refusedDep := (deps env g).find? fun g' => st.refused.contains g'.name
    let pendingDep := (deps env g).find? fun g' => st.pending.contains g'.name
    let read : Except String Spec.Check.Decl ←
      match g with
      | .const n => pure (match env.find? n with
        | some ci => readDecl ci
        | none => .error s!"{n} not found")
      | .quot => pure (.ok .quotDecl)
      | .defns n => pure (readDefns (defnsOf env n))
      | .block n => do
        -- each block's reading has its own heartbeat budget: the checker's computation before it
        -- counts towards the command's
        try pure (readBlock (← withCurrHeartbeats (blockInput n)))
        catch e => pure (.error s!"{← e.toMessageData.toString}")
    let (verdict, fuel) : Verdict × Nat :=
      if cyc.contains g.name then (.mutual, 0)
      else match refusedDep, pendingDep with
      | some d, _ => (.dependent d.name, 0)
      | none, some d => (.waits d.name, 0)
      | none, none =>
        match read with
        | .error msg => (if msg == nestedMsg then .nested else .reader msg, 0)
        | .ok d => climb st d fuels cache
    match verdict, read with
    | .admitted _, .ok d =>
      if !(recordsDiffer env d).isEmpty then rep := { rep with records := rep.records.push g.name }
      st := { st with rcis := d.infos.reverse ++ st.rcis, q := st.q || d.isQuot,
                      eqL := st.eqL ++ d.eqns }
    | .exhausted _, _ | .waits _, _ => st := { st with pending := st.pending.insert g.name }
    | _, _ => st := { st with refused := st.refused.insert g.name }
    let t2 ← IO.monoMsNow
    rep := { rep with verdicts := rep.verdicts.push ⟨g.name, verdict, fuel, t2 - t1, size env g⟩ }
    if let some err := err? then
      err.putStrLn s!"{rep.read} {g.name}: {verdict.cls} {verdict.detail} ({t2 - t1} ms)"
      err.flush
  return ({ rep with totalMs := (← IO.monoMsNow) - t0 }, st)

/-- Check the first `limit` declarations of the module `m` of `env` in kernel order, each on the
ladder `fuels`, by the cached search under `cache`. -/
def run (env : Environment) (m : Name) (fuels : List Nat) (limit : Nat := 1000000)
    (trace : Bool := false) (cache : Bool := false) : MetaM Report := do
  let (order, cycles) := kernelOrder env m
  return (← runGroups env (order.extract 0 limit) cycles fuels trace cache).1

/-- The declarations of the module `m` that the declarations of `ns` rest on, theirs included, in
kernel order. -/
def closure (env : Environment) (m : Name) (ns : List Name) : Array Group := Id.run do
  let mut seen : Std.HashSet Group := {}
  let mut todo := ns.filterMap (groupOf env)
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | g :: rest =>
      todo := rest
      unless seen.contains g do
        seen := seen.insert g
        todo := deps env g ++ todo
  return (kernelOrder env m).1.filter seen.contains

/-- The operations on literals the checker admits to arithmetic in the run's final environment
(`Check.arithAdmit`): those whose defining equations it decides over variables, without
arithmetic, at `fuel`. -/
def arith (st : State) (fuel : Nat) : List Spec.NatLitArith.NatOp :=
  Spec.Check.arithAdmit true .semEqZero (Spec.Check.envOf st.rcis st.q) st.eqL 0 .safe fuel

/-- Each claim of each operation on literals (`NatOp.claims`) in the run's final environment:
whether the checker decides it at `fuel`, and the time it takes, written to the process's error
stream as it goes. -/
def arithClaims (st : State) (fuel : Nat) (ops : List Spec.NatLitArith.NatOp) : IO Unit := do
  let err ← IO.FS.Handle.mk "/dev/stderr" .append
  let E := Spec.Check.envOf st.rcis st.q
  for op in ops do
    for c in op.claims do
      let t1 ← IO.monoMsNow
      let ok := Spec.Check.check true .semEqZero E st.eqL [] 0 .safe fuel
        (c.ctx.map .cdecl) c.lhs c.rhs c.ty
      let t2 ← IO.monoMsNow
      err.putStrLn s!"{op.name}: {exprStr 5 c.lhs} ≡ {exprStr 5 c.rhs}: {ok} ({t2 - t1} ms)"
      err.flush

/-- `Init.Prelude`'s declarations as the kernel received them. -/
def preludeEnv : IO Environment :=
  importModules #[{ module := `Init.Prelude }] {} (level := .private)

end Mettapedia.Validation.Lean.PreludeRun
