module

public import Mettapedia.Validation.Lean.PreludeRun
public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Translate
public import ConLeche.Model.PureChecker
public import Mettapedia.Languages.Lean.Spec.CheckCache
public meta import Mettapedia.Validation.Lean.PreludeRun
public meta import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Translate
public meta import ConLeche.Model.PureChecker
public meta import Mettapedia.Languages.Lean.Spec.CheckCache

/-!
# `Init.Prelude` through the core checker and con-leche's verified check

Every declaration of `Init.Prelude`, in kernel order (`PreludeRun.kernelOrder`), read
(`KernelRead`) and checked by `Check.checkDecl` under the standard policy, with or without Lean's
extensions (`let`, literals, projections and structure η stated with projections), on a ladder of
fuels, with arithmetic on literals (`Check.arithAdmit`) unless asked otherwise, and by the cached
search (`Check.checkDeclC`) unless asked otherwise, which decides exactly as `Check.checkDecl` does
(`Check.checkDeclC_eq`). The admitted declarations form a stream, and con-leche's verified check
(`ConLeche.Cached.checkDecls`) runs on exactly its translation (`Upstream.decls`), with every
translated declaration also tested against con-leche's basis conditions
(`ConLeche.basisNamesOk`). The gate fails when con-leche refuses the stream.

The same gate runs at build time without the extensions (`ConLechePreludeGate`), and compiled,
with or without them, as the executable `conLechePreludeGate` (`ConLechePreludeGateMain`), which
reports every group's verdict and time.

A refused declaration is a root refusal, classified by its cause, unless a declaration it
mentions was refused before it: then it is a dependent refusal, counted apart, with the cause it
carries itself when it has one that does not depend on the environment (it is nested, an axiom
outside the policy, or `unsafe` or `partial`), and as dependent only otherwise. The causes:

* `cycle`: declarations that mention each other (`PreludeRun.kernelOrder`'s cycles);
* `nested`: a nested block, which the reader does not take;
* `reader`: another reader gap;
* `axiom`: an axiom outside the standard policy's three;
* `unsafe/partial`: an `unsafe` or `partial` declaration;
* `extensions`: refused without the extensions and admitted with them (without the extensions
  only);
* `checker`: refused by the checker, with `PreludeRun.diagnose`'s class;
* `deferred`: not checked, a group of `Config.defer`: with the extensions and arithmetic, its check
  needs fuel above 64 and a search too broad for the gate (minutes at the fuel that admits it, or
  undecided).

The report lists the checker's refusals and the deferred groups in full, and the other classes by
their first five.

The verdicts are evaluations of the checkers' code, not theorems: a declaration admitted here is
admitted by the specification once the kernel computes the same verdict (`checkDecl_sound`, whose
second hypothesis is the test that the parameters of a block are written in its type), and
the acceptance is con-leche's compiled check at its shipped pins and numeral bound, the premise
of `specModel_of_upstream`.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ConLechePreludeGate

open _root_.Lean Meta
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.KernelRead Mettapedia.Tools.Formats.Lean.KernelEnv
open Mettapedia.Validation.Lean.PreludeRun

/-- A run of the gate: with or without the extensions, on a ladder of fuels; whether refusals
without the extensions are classified by a check with them, whether con-leche checks the
admitted stream, and whether every group's verdict and time are reported. -/
structure Config where
  ext : Bool := false
  fuels : List Nat := [16, 32, 64]
  classifyExt : Bool := true
  conleche : Bool := true
  perGroup : Bool := false
  /-- Arithmetic on literals, as Lean's kernel computes on `Nat` literals: the operations
  `Check.arithAdmit` admits in the environment so far, recomputed when an admitted declaration
  defines one of them. An operation is admitted only when the checker decides its defining claims
  without arithmetic, and each admitted operation has its literal family in the judgment
  (`arithAdmit_sound`), so every verdict is still a derivation. It needs the extensions:
  `arithAdmit` admits nothing without them. -/
  arith : Bool := true
  /-- Groups refused as `deferred` without a check: groups whose check, with the extensions and
  arithmetic, ends with the fuel at 64 and needs a search too broad for the gate at a larger fuel.
  Measured with the cached search: `Lean.Name.noConfusion` and `Lean.SourceInfo.noConfusion` are
  admitted at 80 after about 11 minutes, `Lean.ParserDescr.brecOn.eq` at 92 after about 4 to 8
  minutes, and `Lean.ParserDescr.noConfusion` still ends with the fuel at 92 and passes 6 GiB at
  96. -/
  defer : List Name :=
    [`Lean.Name.noConfusion, `Lean.ParserDescr.noConfusion, `Lean.ParserDescr.brecOn.eq,
      `Lean.SourceInfo.noConfusion]
  /-- Declarations checked by the cached search (`Check.checkDeclC`), which decides exactly as
  `Check.checkDecl` does (`Check.checkDeclC_eq`); otherwise by the checker's search. -/
  cache : Bool := true
  /-- Groups the ladder `fuels` refuses that climb the ladder `climbFuels`: checked at each of its
  fuels in turn, until one admits the group or a rung takes longer than `climbLimitMs`, with the
  class of each refusal (`classAt`) and the time of each rung. -/
  climb : List Name := []
  climbFuels : List Nat := []
  climbLimitMs : Nat := 600000
  /-- The run stops after this group, when one is given. -/
  stopAfter : Option Name := none
  /-- Groups probed, whatever their verdict: the check of their value at each fuel of
  `probeFuels`, with its answer, the statistics of the cache it builds, and its time. -/
  probe : List Name := []
  probeFuels : List Nat := []

/-- The admitted stream so far and the refusals. -/
structure GState where
  rcis : List Spec.ConstInfo := []
  q : Bool := false
  eqL : List Spec.Equation := []
  admitted : Array Spec.Check.Decl := #[]
  refused : NameSet := {}
  /-- Root refusals: the group's name and its cause. -/
  roots : Array (Name × String) := #[]
  /-- Dependent refusals: the group's name and the cause it carries itself, if any. -/
  dependents : Array (Name × String) := #[]
  /-- The operations on literals admitted to arithmetic so far. -/
  arithL : List Spec.NatLitArith.NatOp := []

/-- A declaration admitted at some fuel of the ladder, by the checker or, under `cache`, by the
cached search, where the parameters of a block are written in the type of its first type former. -/
def admits (fuels : List Nat) (ext cache : Bool) (st : GState) (d : Spec.Check.Decl) : Bool :=
  d.parametersB && fuels.any fun f =>
    if cache then
      Spec.Check.checkDeclC ext .semEqZero .standard (Spec.Check.envOf st.rcis st.q) st.eqL
        st.arithL f d
    else
      Spec.Check.checkDecl ext .semEqZero .standard (Spec.Check.envOf st.rcis st.q) st.eqL
        st.arithL f d

/-- The string literals of a term. -/
def exprStrLits : Spec.Expr → Nat
  | .lit (.strVal _) => 1
  | .app f a | .lam f a | .forallE f a => exprStrLits f + exprStrLits a
  | .letE A v b => exprStrLits A + exprStrLits v + exprStrLits b
  | .proj _ _ e => exprStrLits e
  | _ => 0

/-- The string literals of a declaration read: its records' types and values, and its
equations. -/
def declStrLits (d : Spec.Check.Decl) : Nat :=
  (d.infos.map fun
    | .defnInfo _ _ ty v _ | .thmInfo _ _ ty v | .opaqueInfo _ _ ty v _ =>
      exprStrLits ty + exprStrLits v
    | ci => exprStrLits ci.type).sum +
  (d.eqns.map fun df => exprStrLits df.lhs + exprStrLits df.rhs + exprStrLits df.type).sum

/-- Whether a declaration defines one of the operations on literals. -/
def definesArith (d : Spec.Check.Decl) : Bool :=
  d.infos.any fun ci => Spec.NatLitArith.NatOp.all.any fun op => op.name == ci.name

/-- Whether a declaration is `unsafe` or `partial`. -/
def unsafeOrPartial : Spec.Check.Decl → Bool
  | .axiomDecl _ _ _ u | .opaqueDecl _ _ _ _ u | .inductDecl u _ => u
  | .defnDecl _ _ _ _ s => s != .safe
  | .mutualDecl .. => true
  | _ => false

/-- The cause a declaration carries whatever its environment, if any. -/
def intrinsic : Except String Spec.Check.Decl → Option String
  | .error msg => some (if msg == nestedMsg then "nested" else "reader")
  | .ok (.axiomDecl nm _ _ u) =>
    if Spec.Check.axiomAllowedB .standard nm u then none else some "axiom"
  | .ok d => if unsafeOrPartial d then some "unsafe/partial" else none

/-- A refusal by the checker, with `PreludeRun.diagnose`'s class at the ladder's last fuel. -/
def checkerCause (cfg : Config) (st : GState) (d : Spec.Check.Decl) : String :=
  let pst : PreludeRun.State := { rcis := st.rcis, q := st.q, eqL := st.eqL }
  s!"checker: {(diagnose pst (cfg.fuels.getLast?.getD 64) d cfg.cache).1.cls}"

/-- The class of a refusal at fuel `f`, in the gate's own configuration (its extensions and
arithmetic), by the cached search: the end of the fuel or a refusal, in a type's sort or a value's
type; otherwise a side condition, or a block. -/
def classAt (cfg : Config) (st : GState) (f : Nat) (d : Spec.Check.Decl) : String :=
  let E := Spec.Check.envOf st.rcis st.q
  let s := safetyOf d
  let tvs : List (Nat × Spec.Expr × Option Spec.Expr) :=
    match d with
    | .axiomDecl _ U ty _ => [(U, ty, none)]
    | .defnDecl _ U ty v _ | .thmDecl _ U ty v | .opaqueDecl _ U ty v _ => [(U, ty, some v)]
    | .mutualDecl U _ defs => defs.map fun (_, ty, v) => (U, ty, some v)
    | _ => []
  -- values are checked with an `unsafe` definition, or a block of definitions, declared
  let EV : Spec.Env := match d with
    | .defnDecl nm U ty v .unsafe => Spec.Check.extendN E (.defnInfo nm U ty v .unsafe)
    | .mutualDecl U s defs => (Spec.Check.mutualRecords U s defs).foldl Spec.Check.extendN E
    | _ => E
  let sorts := tvs.findSome? fun (U, ty, _) =>
    match Spec.Check.sortResC cfg.ext .semEqZero E st.eqL st.arithL U s f [] ty with
    | .out => some "fuel ended: type's sort"
    | .no => some "refused: type's sort"
    | .ok _ => none
  let values := fun (_ : Unit) => tvs.findSome? fun (U, ty, v?) => v?.bind fun v =>
    match Spec.Check.checkResC cfg.ext .semEqZero EV st.eqL st.arithL U s f [] v v ty with
    | .out => some "fuel ended: value's type"
    | .no => some "refused: value's type"
    | .ok _ => none
  match sorts with
  | some c => c
  | none => (values ()).getD "refused: side condition or block"

/-- Climb the ladder `cfg.climbFuels` for a group the ladder `cfg.fuels` refuses: whether a rung
admits it. Each rung logs its verdict, then its time. -/
def climbLadder (cfg : Config) (log : String → IO Unit) (st : GState) (n : Name)
    (d : Spec.Check.Decl) : IO Bool := do
  for f in cfg.climbFuels do
    let t0 ← IO.monoMsNow
    let ok := admits [f] cfg.ext cfg.cache st d
    let cls := if ok then "admitted" else classAt cfg st f d
    -- the verdict is printed before the clock is read, so the time covers its computation
    log s!"climb {n} fuel {f}: {cls}"
    let dt := (← IO.monoMsNow) - t0
    log s!"climb {n} fuel {f}: {dt} ms"
    if ok then return true
    if dt > cfg.climbLimitMs then return false
  return false

/-- The check of a declaration's value at fuel `f` by the cached search, in the gate's
configuration, with the cache it builds; `none` for a declaration with no value checked in `E`. -/
def valueCache (cfg : Config) (st : GState) (f : Nat) (d : Spec.Check.Decl) :
    Option (Spec.Check.Res Unit × Spec.Check.Cache) :=
  let E := Spec.Check.envOf st.rcis st.q
  let s := safetyOf d
  let run (U : Nat) (ty v : Spec.Expr) :=
    (Spec.Check.checkResM (Spec.Check.runCS cfg.ext .semEqZero E st.eqL st.arithL U s f).1
      [] v v ty).1 ∅
  match d with
  | .defnDecl _ U ty v .safe | .thmDecl _ U ty v | .opaqueDecl _ U ty v _ => some (run U ty v)
  | _ => none

/-- The head of a term: its head constant, or its kind. -/
def headName (e : Spec.Expr) : String :=
  match (Spec.Check.spine e []).1 with
  | .const c _ => c.toString
  | .bvar _ => "bvar"
  | .sort _ => "sort"
  | .lam .. => "lam"
  | .forallE .. => "pi"
  | .letE .. => "let"
  | .lit _ => "lit"
  | .proj .. => "proj"
  | .app .. => "app"

/-- Statistics of a cache: its entries by what they hold, the largest context of a task, and the
commonest heads of the tasks, of all of them and of those met with the end of the fuel. -/
def cacheStats (c : Spec.Check.Cache) : String :=
  let bump (m : Std.HashMap String Nat) (h : String) := m.insert h (m.getD h 0 + 1)
  let init : Nat × Nat × Nat × Nat × Std.HashMap String Nat × Std.HashMap String Nat :=
    (0, 0, 0, 0, {}, {})
  let (nOk, nNo, nOut, maxCtx, heads, outHeads) := c.fold (init := init)
    fun (nOk, nNo, nOut, maxCtx, heads, outHeads) t e =>
      let (h, ctx) := match t with
        | .synth Γ e₁ e₂ => (s!"{headName e₁} ≡ {headName e₂}", Γ.length)
        | .whnfTy Γ T => (s!"whnf {headName T}", Γ.length)
      let ok := match e.ans with | some (_, .ok _) => 1 | _ => 0
      let no := match e.ans with | some (_, .no) => 1 | _ => 0
      let out := if e.outTo > 0 then 1 else 0
      (nOk + ok, nNo + no, nOut + out, max maxCtx ctx, bump heads h,
        if out = 1 then bump outHeads h else outHeads)
  let top (m : Std.HashMap String Nat) :=
    (m.toList.mergeSort fun a b => decide (a.2 ≥ b.2)).take 8
  s!"entries {c.size} (answers ok {nOk}, no {nNo}; end of the fuel {nOut}); largest context \
    {maxCtx}; heads {top heads}; heads met with the end of the fuel {top outHeads}"

/-- Probe a group at each fuel of `cfg.probeFuels`: the answer of its value's check, the statistics
of the cache it builds, then the time. -/
def probeGroup (cfg : Config) (log : String → IO Unit) (st : GState) (n : Name)
    (d : Spec.Check.Decl) : IO Unit := do
  for f in cfg.probeFuels do
    let t0 ← IO.monoMsNow
    let line := match valueCache cfg st f d with
      | some (r, c) =>
        let ans := match r with
          | .ok _ => "value's type checked"
          | .no => "refused: value's type"
          | .out => "fuel ended: value's type"
        s!"{ans}; {cacheStats c}"
      | none => "no value checked in the environment"
    -- the line is printed before the clock is read, so the time covers its computation
    log s!"probe {n} fuel {f}: {line}"
    log s!"probe {n} fuel {f}: {(← IO.monoMsNow) - t0} ms"

/-- The cause of a root refusal of a declaration read. -/
def cause (cfg : Config) (st : GState) (d : Spec.Check.Decl) : String :=
  match d with
  | .axiomDecl nm _ _ u =>
    if Spec.Check.axiomAllowedB .standard nm u then checkerCause cfg st d else "axiom"
  | _ =>
    if unsafeOrPartial d then "unsafe/partial"
    else if !cfg.ext && cfg.classifyExt && admits cfg.fuels true cfg.cache st d then "extensions"
    else checkerCause cfg st d

/-- Check the groups of `Init.Prelude` in kernel order, reporting each group's verdict and time
through `log` when asked. -/
def run (cfg : Config) (log : String → IO Unit) (env : Environment) : MetaM GState :=
  withEnv env do
  let (order, cycles) := kernelOrder env `Init.Prelude
  let cyc : NameSet := cycles.foldl (fun s g => s.insert g.name) {}
  let mut st : GState := {}
  let mut k := 0
  for g in order do
    k := k + 1
    let t0 ← IO.monoMsNow
    let read : Except String Spec.Check.Decl ←
      match g with
      | .const n => pure (match env.find? n with
        | some ci => readDecl ci
        | none => .error s!"{n} not found")
      | .quot => pure (.ok .quotDecl)
      | .defns n => pure (readDefns (defnsOf env n))
      | .block n => do
        try pure (readBlock (← withCurrHeartbeats (blockInput n)))
        catch e => pure (.error s!"{← e.toMessageData.toString}")
    if cfg.probe.contains g.name then
      if let .ok d := read then probeGroup cfg log st g.name d
    let verdict : String ←
      if (deps env g).any fun g' => st.refused.contains g'.name then
        let c := (intrinsic read).getD "dependent only"
        st := { st with refused := st.refused.insert g.name,
                        dependents := st.dependents.push (g.name, c) }
        pure s!"dependent:{c}"
      else if cyc.contains g.name then
        st := { st with refused := st.refused.insert g.name,
                        roots := st.roots.push (g.name, "cycle") }
        pure "root:cycle"
      else if cfg.defer.contains g.name then
        st := { st with refused := st.refused.insert g.name,
                        roots := st.roots.push (g.name, "deferred") }
        pure "root:deferred"
      else
        match read with
        | .error msg =>
          let c := if msg == nestedMsg then "nested" else "reader"
          st := { st with refused := st.refused.insert g.name, roots := st.roots.push (g.name, c) }
          pure s!"root:{c}"
        | .ok d =>
          let admitted ←
            if admits cfg.fuels cfg.ext cfg.cache st d then pure true
            else if cfg.climb.contains g.name then climbLadder cfg log st g.name d
            else pure false
          if admitted then
            st := { st with rcis := d.infos.reverse ++ st.rcis, q := st.q || d.isQuot,
                            eqL := st.eqL ++ d.eqns, admitted := st.admitted.push d }
            if cfg.arith && definesArith d then
              let E := Spec.Check.envOf st.rcis st.q
              let f := cfg.fuels.getLast?.getD 64
              let ar :=
                if cfg.cache then Spec.Check.arithAdmitC cfg.ext .semEqZero E st.eqL 0 .safe f
                else Spec.Check.arithAdmit cfg.ext .semEqZero E st.eqL 0 .safe f
              st := { st with arithL := ar }
            pure "admitted"
          else
            let c := cause cfg st d
            st := { st with refused := st.refused.insert g.name,
                            roots := st.roots.push (g.name, c) }
            pure s!"root:{c}"
    if cfg.perGroup then
      log s!"done {k} {g.name} {verdict} {(← IO.monoMsNow) - t0}"
    if cfg.stopAfter == some g.name then break
  return st

/-- Run the gate and print its report through `log`; `1` when con-leche refuses the admitted
stream, `0` otherwise. -/
def gate (cfg : Config) (log : String → IO Unit) : IO UInt32 := do
  let env ← preludeEnv
  let t0 ← IO.monoMsNow
  let (st, _) ← (run cfg log env).toIO
    { fileName := "", fileMap := default, maxHeartbeats := 0 } { env := env }
  let t1 ← IO.monoMsNow
  let ds := st.admitted.toList
  let classify (xs : List (Name × String)) : List (String × List Name) :=
    xs.foldl (fun acc (n, c) =>
      match acc.find? (·.1 == c) with
      | some _ => acc.map fun e => if e.1 == c then (c, e.2 ++ [n]) else e
      | none => acc ++ [(c, [n])]) []
  -- the checker's refusals and the deferred groups in full, the other classes by a sample
  let listed (c : String) (ns : List Name) : String :=
    if c.startsWith "checker" || c == "deferred" then s!"{ns.length}: {ns}"
    else s!"{ns.length}; first: {ns.take 5}"
  let roots := st.roots.toList
  log s!"Init.Prelude, extensions {if cfg.ext then "on" else "off"}, arithmetic \
    {if cfg.arith then s!"on ({st.arithL.map (·.name)})" else "off"}, fuels {cfg.fuels}\
    {if cfg.cache then ", cached search" else ""}: \
    {ds.length + st.refused.size} groups; admitted {ds.length}; refused {st.refused.size} = \
    {roots.length} root + {st.dependents.size} dependent ({t1 - t0} ms)"
  for (c, ns) in classify roots do
    log s!"  root {c}: {listed c ns}"
  for (c, ns) in classify st.dependents.toList do
    log s!"  dependent, {c}: {listed c ns}"
  let strGroups := ds.filter (declStrLits · > 0)
  log s!"string literals: {(ds.map declStrLits).sum} in {strGroups.length} admitted groups, \
    translated as their expansion; first: \
    {(strGroups.take 5).map fun d => (d.infos.head?.map (·.name)).getD .anonymous}"
  if !cfg.conleche then return 0
  let translated := ds.flatMap Mettapedia.Languages.Lean.ConLecheModel.Upstream.decl
  let bad := translated.filter fun D => !ConLeche.basisNamesOk D
  log s!"translated declarations: {translated.length}; failing basisNamesOk: {bad.length}"
  let t2 ← IO.monoMsNow
  -- con-leche's shipped pins and numeral bound: the transfer holds at any pins and bound
  match ConLeche.Cached.checkDecls .verified ConLeche.natOpPinSets
      ConLeche.Cached.maxNatSizeDefault
      (Mettapedia.Languages.Lean.ConLecheModel.Upstream.decls ds) with
  | .ok _ =>
    log s!"con-leche's verified check of the translated stream: accepted \
      ({(← IO.monoMsNow) - t2} ms)"
    return 0
  | .error e =>
    log s!"con-leche refuses the translated stream: {repr e}"
    return 1

end Mettapedia.Validation.Lean.ConLechePreludeGate
