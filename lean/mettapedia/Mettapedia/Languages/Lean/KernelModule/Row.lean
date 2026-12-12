module

public import Mettapedia.Languages.Lean.KernelModule.Read
public import Mettapedia.Languages.Lean.KernelModule.Source
public import Mathlib.Tactic.Ring
public meta import Lean

/-!
# Rows and their specifications

A head's specification (`HeadSpec`) says what an answer must be at given arguments; the
specifications of all heads (`Heads`) and of the host's relations (`HostRels`) are what a row is
sound against (`ValSoundW`). A family of heads states its specifications once and proves its rows
against any `Heads` that gives those heads those specifications (`S c = spec`, bundled per family),
so a row's proof never compares head names, and the families are assembled at the end.

`kernel_row% "LABEL"` is the row of the kernel's rewrites with that label, as `#module_file` read
it from the module: a row is named by its label, never copied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

/-- A head's specification: what an answer must be at given arguments. -/
abbrev HeadSpec := List KVal → KVal → Prop

/-- The specifications of the heads, by name. -/
abbrev Heads := String → HeadSpec

/-- The specifications of the host's relations, by name. -/
abbrev HostRels := String → List KVal → Prop

/-! Readings of constant answers come out as `c = f x`; these orient them. -/

theorem true_eq_decide_iff {p : Prop} [Decidable p] : (true = decide p) ↔ p := by
  by_cases hp : p <;> simp [hp]

theorem false_eq_decide_iff {p : Prop} [Decidable p] : (false = decide p) ↔ ¬p := by
  by_cases hp : p <;> simp [hp]

/-- A Boolean fixed by its negation. -/
theorem forall_eq_not_iff {P : Bool → Prop} {b : Bool} : (∀ a, b = !a → P a) ↔ P (!b) := by
  constructor
  · intro h; exact h _ (Bool.not_not b).symm
  · intro h a e; subst e; simpa using h

set_option hygiene false in
/-- Unfold a row as written at a valuation `σ`: the premises `hp` and the goal become the heads'
specifications at the patterns' values. -/
macro "row_intro" : tactic => `(tactic| (
  intro σ hp
  simp only [premsW, premW, conclW, psub, psubs, KVal.spine, List.foldl, and_true] at hp ⊢))

end Mettapedia.Languages.Lean.KernelModule

public meta section

open Lean Meta Elab Term

namespace Mettapedia.Languages.Lean.KernelModule

/-- The first row of `l` labelled `label`, reduced to a literal rule. -/
partial def findRow (label : String) (l : Expr) : MetaM Expr := do
  let l ← whnf l
  match l.getAppFnArgs with
  | (``List.cons, #[_, hd, tl]) =>
    let hd ← whnf hd
    match hd.getAppFnArgs with
    | (``Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule.mk, args) =>
      match (← whnf args[0]!) with
      | .lit (.strVal s) =>
        if s = label then Meta.reduce (← instantiateMVars hd) (skipTypes := true)
        else findRow label tl
      | nm => throwError "kernel_row%: a row's label is not a literal: {nm}"
    | _ => throwError "kernel_row%: a row is not a literal rule: {hd}"
  | (``List.nil, _) => throwError "kernel_row%: no row is labelled {label}"
  | _ => throwError "kernel_row%: the rows do not unfold to a list: {l}"

/-- `kernel_row% "LABEL"`: the kernel's row labelled `LABEL`, as read from the module. -/
elab "kernel_row% " label:str : term => do
  findRow label.getString (mkConst ``Mettapedia.Languages.Lean.KernelModule.rows)

/-- The readers, whose equations `kread` rewrites with. -/
def readerNames : List Name :=
  [``Read.list, ``Read.nat, ``Read.bool, ``Read.cmp, ``Read.yes, ``Read.unit, ``Read.pos,
    ``Read.num, ``Read.code, ``Read.text, ``Read.level, ``Read.atom, ``Read.expr, ``Read.opt,
    ``Read.pair, ``Read.triple, ``Read.quad, ``Read.res, ``Read.ld, ``Read.safety, ``Read.pg,
    ``Read.quotKind, ``Read.recRule, ``Read.ci, ``Read.env, ``Read.eqn, ``Read.eqns, ``Read.op,
    ``Read.kx, ``Read.task, ``Read.policy, ``Read.structRec, ``Read.fieldKind, ``Read.field,
    ``Read.leanKey, ``Read.ctor, ``Read.container, ``Read.itype, ``Read.inductDecl, ``Read.defn,
    ``Read.decl, ``Read.dctors, ``Read.recFields, ``Read.claim, ``Read.claimPair,
    ``Read.sortOracle, ``Read.quotNames, ``Read.guard, ``Read.diag]

/-- The readers that abbreviate others, which `kread` unfolds. -/
def readerAbbrevs : List Name :=
  [``Read.nums, ``Read.bools, ``Read.patterns, ``Read.codes, ``Read.name, ``Read.names,
    ``Read.levels, ``Read.atoms, ``Read.exprs, ``Read.opts, ``Read.ctx, ``Read.recRules,
    ``Read.cis, ``Read.ops, ``Read.fields, ``Read.ctors, ``Read.itypes, ``Read.defs,
    ``Read.leanKeys, ``Read.claims]

/-- The equations of the readers: a reader applied to a constructor rewrites to its reading, and
a reader applied to an unknown value stays. -/
def readerEqns : MetaM (Array Name) := do
  let mut out := #[]
  for n in readerNames do
    let some eqs ← getEqnsFor? n | throwError "kread: no equations for {n}"
    out := out ++ eqs
  return out

/-- For every hypothesis `Read.pos v = some p`, note `0 < p`. -/
def posFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let_expr Eq _ lhs _ := ty | continue
    if lhs.isAppOfArity ``Read.pos 1 then
      let pf ← mkAppM ``Read.pos_pos #[lhs.appArg!, decl.toExpr]
      let (_, g') ← g.note `hpos pf
      g := g'
  return g

/-- `pos_facts`: for every hypothesis `Read.pos v = some p`, note `0 < p`. -/
elab "pos_facts" : tactic => Elab.Tactic.liftMetaTactic fun g => return [← posFacts g]

open Lean.Parser.Tactic in
/-- `kread`: rewrite the readings at the hypothesis `hp` and the goal: readers applied to
constructors by their equations, `Option` binds and maps into existentials. -/
elab "kread" : tactic => do
  let eqns ← readerEqns
  let ids : Array Ident := (eqns ++ readerAbbrevs.toArray).map mkIdent
  let core : Array Ident := #[mkIdent ``Option.map_eq_some_iff, mkIdent ``Option.bind_eq_bind,
    mkIdent ``Option.bind_eq_some_iff,
    mkIdent ``Option.some.injEq, mkIdent ``forall_exists_index, mkIdent ``and_imp,
    mkIdent ``exists_and_left, mkIdent ``exists_eq_left, mkIdent ``exists_eq_left',
    mkIdent ``Option.pure_def, mkIdent ``reduceIte, mkIdent ``ite_true, mkIdent ``ite_false,
    mkIdent ``KVal.atom.injEq, mkIdent ``KVal.app.injEq]
  let args : Array (TSyntax ``simpLemma) ← (ids ++ core).mapM fun i => `(simpLemma| $i:ident)
  Elab.Tactic.evalTactic (← `(tactic| try simp only [$args,*] at *))

/-- The antecedent of a hypothesis that is an implication between propositions. -/
def findAntecedent (g : MVarId) : MetaM (Option Expr) := g.withContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let .forallE _ p q _ := ty then
      if !q.hasLooseBVars && !p.hasMVar && (← isProp p) then return some p
  return none

/-- Instantiate polymorphic premises at the readings in the context: a hypothesis
`∀ (α : Type) (rd : KVal → Option α) …, P → Q`, the specification of a head generic in the type
of its values, is instantiated where its first proposition `P` matches a hypothesis, unless the
instance is already a hypothesis. A premise instantiated is then cleared: its instances carry
what it says of the readings, and simplification would otherwise rewrite an instance by the
premise to `True`. Answers whether it added an instance. -/
def instPolyOnce (g : MVarId) : MetaM (MVarId × Bool) := g.withContext do
  let mut g := g
  let mut added := false
  let mut used : Array FVarId := #[]
  let lctx ← getLCtx
  let mut known : Array Expr := #[]
  for decl in lctx do
    unless decl.isImplementationDetail do known := known.push (← instantiateMVars decl.type)
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let .forallE _ dom _ _ := ty | continue
    unless dom.isType do continue
    let k? ← forallTelescopeReducing ty fun xs _ => do
      for i in [:xs.size] do
        if ← isProp (← inferType xs[i]!) then return some (i + 1)
      return none
    let some k := k? | continue
    for fact in lctx do
      if fact.isImplementationDetail || fact.fvarId == decl.fvarId then continue
      if !(← isProp fact.type) then continue
      let s ← saveState
      let (mvs, _, _) ← forallMetaBoundedTelescope ty k
      if ← isDefEq (← inferType mvs[k - 1]!) fact.type then
        mvs[k - 1]!.mvarId!.assign fact.toExpr
        let pf ← instantiateMVars (mkAppN decl.toExpr mvs)
        let pty ← instantiateMVars (← inferType pf)
        if pf.hasExprMVar || known.contains pty then
          s.restore
        else
          let (_, g') ← g.note `hinst pf
          g := g'
          known := known.push pty
          added := true
          used := used.push decl.fvarId
      else
        s.restore
  return (← g.tryClearMany used, added)

/-- `instPolyOnce` until it adds nothing (at most four passes), so that an instance can serve the
next; answers whether it added an instance. -/
def instPoly (g : MVarId) : MetaM (MVarId × Bool) := do
  let mut g := g
  let mut added := false
  for _ in [0:4] do
    let (g', a) ← instPolyOnce g
    g := g'
    if !a then break
    added := true
  return (g, added)

/-- Instantiate the hypotheses `∀ xs, P₁ → … → Pₙ → Q` whose antecedents all hold once the
variables are found, each `Pᵢ` a hypothesis or an equation whose sides unify: the specification
of a premise, at the readings of its arguments. Adds the instances `Q` not already known; answers
whether it added one. A premise whose instance is known is then cleared: readings are functions,
so the instance carries all the premise says of them, and simplification would otherwise rewrite
the instance's terms by the premise, back and forth. -/
def instFwd (g : MVarId) : MetaM (MVarId × Bool) := g.withContext do
  let mut g := g
  let mut added := false
  let mut used : Array FVarId := #[]
  let mut known : Array Expr := #[]
  let mut facts : Array LocalDecl := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    known := known.push ty
    if ← isProp ty then facts := facts.push decl
  for decl in facts do
    let ty ← instantiateMVars decl.type
    unless ty.isForall do continue
    let s ← saveState
    let (mvs, _, _) ← forallMetaTelescope ty
    let mut ok := true
    for mv in mvs do
      if ← mv.mvarId!.isAssigned then continue
      let mty ← instantiateMVars (← inferType mv)
      unless ← isProp mty do continue
      let mut found := false
      if let some (_, a, b) := mty.eq? then
        if ← withReducible (isDefEq a b) then
          mv.mvarId!.assign (← mkEqRefl a)
          found := true
      unless found do
        for fact in facts do
          if fact.fvarId == decl.fvarId then continue
          if ← withReducible (isDefEq mty fact.type) then
            mv.mvarId!.assign fact.toExpr
            found := true
            break
      unless found do
        ok := false
        break
    if ok then
      let pf ← instantiateMVars (mkAppN decl.toExpr mvs)
      let pty ← instantiateMVars (← inferType pf)
      if pf.hasExprMVar then
        s.restore
      else if known.contains pty then
        s.restore
        used := used.push decl.fvarId
      else
        let (_, g') ← g.note `hfwd pf
        g := g'
        known := known.push pty
        added := true
        used := used.push decl.fvarId
    else
      s.restore
  return (← g.tryClearMany used, added)

/-- Destructure the existential hypotheses, and the conjunctions under them; answers whether it
destructured one. -/
partial def casesExists (g : MVarId) : MetaM (MVarId × Bool) := g.withContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isAppOfArity ``Exists 2 then
      let subs ← g.cases decl.fvarId
      if h : subs.size = 1 then
        let (g', _) ← casesExists (← subs[0].mvarId.casesAnd)
        return (g', true)
  return (g, false)

/-- Turn every hypothesis `c = t`, `c` a closed constructor value such as `true` or `Ordering.gt`
and `t` not closed, into `t = c`: simplification then rewrites `t`, not every `c`. -/
def orientEqs (g : MVarId) : MetaM MVarId := g.withContext do
  let mut flips : Array (FVarId × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let_expr Eq _ lhs rhs := ty | continue
    if lhs.hasFVar || lhs.hasMVar || !rhs.hasFVar then continue
    unless ← isConstructorApp lhs do continue
    flips := flips.push (decl.fvarId, ← mkEqSymm decl.toExpr)
  let mut g := g
  for (_, pf) in flips do
    let (_, g') ← g.note `horient pf
    g := g'
  g.tryClearMany (flips.map (·.1))

open Lean.Parser.Tactic in
/-- Orient the hypotheses, simplify with them and the lemmas, and close arithmetic. -/
def ksimp (args : Array (TSyntax ``simpLemma)) : Elab.Tactic.TacticM Unit := do
  Elab.Tactic.setGoals (← (← Elab.Tactic.getUnsolvedGoals).mapM fun g => orientEqs g)
  Elab.Tactic.evalTactic (← `(tactic|
    try simp_all [-Bool.forall_bool, -Bool.exists_bool, -Bool.not_eq_eq_eq_not, true_eq_decide_iff,
      false_eq_decide_iff, forall_eq_not_iff, Read.res_eq_some_ok, Read.res_eq_some_no,
      Read.res_eq_some_out, $args,*]))
  Elab.Tactic.evalTactic
    (← `(tactic| all_goals try (first | omega | (ring_nf; done) | exact eq_comm)))

/-- The answer an answer is computed from: the first answer that `Res.bind`, `Res.map`,
`Res.orElse` and `Res.bindElse` take, through any number of them; for `Res.ofOption o`, the
option `o`. -/
partial def resCore (r : Expr) : Expr :=
  if r.isAppOfArity ``Mettapedia.Languages.Lean.Spec.Check.Res.bind 4 then resCore (r.getArg! 2)
  else if r.isAppOfArity ``Mettapedia.Languages.Lean.Spec.Check.Res.map 4 then
    resCore (r.getArg! 3)
  else if r.isAppOfArity ``Mettapedia.Languages.Lean.Spec.Check.Res.orElse 3 then
    resCore (r.getArg! 1)
  else if r.isAppOfArity ``Mettapedia.Languages.Lean.Spec.Check.Res.bindElse 5 then
    resCore (r.getArg! 2)
  else if r.isAppOfArity ``Mettapedia.Languages.Lean.Spec.Check.Res.ofOption 2 then r.getArg! 1
  else r

/-- Whether a hypothesis compares the value `v` with a value: a premise that reads `v` by its
constructor, as the specifications of `res.bind` and `res.map` read an answer. -/
def comparedRaw (v : Expr) : MetaM Bool := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let cmp := ty.find? fun e => match e.eq? with
      | some (t, a, b) => t.isConstOf ``KVal && (a == v || b == v)
      | none => false
    if cmp.isSome then return true
  return false

/-- Split on an answer of the search that is read but not computed: for a hypothesis
`Read.res rd v = some R`, the cases of the answer or the option `R` is computed from (`resCore`),
unless that is a constructor application, generalized in the goal and the hypotheses. An answer
whose value a premise compares with a value goes first, as that premise needs its case. Answers
the cases, or nothing if there is no such answer. -/
def resCases (g : MVarId) : MetaM (Option (Array MVarId)) := g.withContext do
  let lctx ← getLCtx
  let mut first : Option Expr := none
  let mut pick : Option Expr := none
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let_expr Eq _ lhs rhs := ty | continue
    unless lhs.isAppOfArity ``Read.res 3 do continue
    let_expr Option.some _ r := rhs | continue
    let r := resCore r
    if r.hasLooseBVars || (← isConstructorApp r) then continue
    if first.isNone then first := some r
    if ← comparedRaw lhs.appArg! then
      pick := some r
      break
  let some r := pick <|> first | return none
  let mut hs : Array FVarId := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    if r.occurs (← instantiateMVars d.type) then hs := hs.push d.fvarId
  let (_, xs, g') ← g.generalizeHyp #[{ expr := r, xName? := `R, hName? := `hR }] hs
  let subs ← g'.cases xs[0]!
  return some (subs.map (·.mvarId))

open Lean.Parser.Tactic in
/-- Destructure the existential hypotheses and instantiate the premises of the goals at what is
known (`instPoly`, `instFwd`), read and simplify again, `rounds` times while that adds a
hypothesis; answer the goals left. -/
partial def instRounds (args : Array (TSyntax ``simpLemma)) (rounds : Nat) :
    Elab.Tactic.TacticM (List MVarId) := do
  let mut out : List MVarId := []
  for g in ← Elab.Tactic.getUnsolvedGoals do
    let (g, opened) ← casesExists (← g.casesAnd)
    let (g, added) ← instPoly g
    let (g, fwd) ← instFwd g
    match rounds, added || fwd || opened with
    | r + 1, true =>
      Elab.Tactic.setGoals [g]
      Elab.Tactic.evalTactic (← `(tactic| kread))
      ksimp args
      out := out ++ (← instRounds args r)
    | _, _ => out := out ++ [g]
  return out

open Lean.Parser.Tactic in
/-- Finish the goals: split conjunctions and existentials, note positivity, simplify with the
hypotheses and the lemmas, close arithmetic, and instantiate polymorphic premises at what is known
(then simplify again); split on an answer of the search that is read but not computed (at most
`rdepth` times along a branch, `resCases`) and finish its cases; otherwise, `depth` times, split
on the antecedent of an implication among the hypotheses and finish both cases; past that, read
and simplify once more. -/
partial def kfin (args : Array (TSyntax ``simpLemma)) (depth : Nat) (rdepth : Nat := 4) :
    Elab.Tactic.TacticM Unit := do
  let mut rest : List MVarId := []
  for g in ← Elab.Tactic.getUnsolvedGoals do
    let (g, _) ← casesExists (← g.casesAnd)
    let g ← posFacts g
    Elab.Tactic.setGoals [g]
    ksimp args
    let open_ ← instRounds args 3
    for g in open_ do
      let (g, _) ← casesExists (← g.casesAnd)
      if rdepth > 0 then
        if let some gs ← resCases g then
          Elab.Tactic.setGoals gs.toList
          Elab.Tactic.evalTactic (← `(tactic| all_goals kread))
          kfin args depth (rdepth - 1)
          rest := rest ++ (← Elab.Tactic.getUnsolvedGoals)
          continue
      match depth, ← findAntecedent g with
      | d + 1, some p =>
        let (s₁, s₂) ← g.byCases p
        Elab.Tactic.setGoals [s₁.mvarId, s₂.mvarId]
        Elab.Tactic.evalTactic (← `(tactic| all_goals kread))
        kfin args d rdepth
        rest := rest ++ (← Elab.Tactic.getUnsolvedGoals)
      | _, _ =>
        Elab.Tactic.setGoals [g]
        Elab.Tactic.evalTactic (← `(tactic| kread))
        ksimp args
        rest := rest ++ (← Elab.Tactic.getUnsolvedGoals)
  Elab.Tactic.setGoals rest

/-- `kclose [lemmas]`: close a row: lay out its readings (`kread`), and unless that closes it,
introduce them, substitute the computed values, and finish (`kfin`) with the lemmas; a definition
among them contributes its equations, so a definition by cases unfolds only at its cases. -/
syntax (name := kcloseStx) "kclose" (" [" term,* "]")? : tactic

open Lean.Parser.Tactic in
elab_rules : tactic
  | `(tactic| kclose $[[$ts,*]]?) => do
    let ts := (ts.map (·.getElems)).getD #[]
    let mut args : Array (TSyntax ``simpLemma) := #[]
    for t in ts do
      let eqns? ← if t.raw.isIdent then
          try getEqnsFor? (← Elab.realizeGlobalConstNoOverloadWithInfo t.raw) catch _ => pure none
        else pure none
      match eqns? with
      | some eqns => for e in eqns do args := args.push (← `(simpLemma| $(mkIdent e):ident))
      | none => args := args.push (← `(simpLemma| $t:term))
    Elab.Tactic.evalTactic (← `(tactic| kread))
    if (← Elab.Tactic.getUnsolvedGoals).isEmpty then return
    Elab.Tactic.evalTactic (← `(tactic| intros))
    Elab.Tactic.evalTactic (← `(tactic| subst_vars))
    kfin args 2

end Mettapedia.Languages.Lean.KernelModule

end
