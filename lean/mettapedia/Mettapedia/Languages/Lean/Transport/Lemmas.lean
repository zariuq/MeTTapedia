module

public import Mettapedia.Languages.Lean.Transport.Readback
public import Mettapedia.Languages.Lean.Transport.Generalize
public meta import Mettapedia.Languages.Lean.Transport.Readback
public meta import Mettapedia.Languages.Lean.Transport.Generalize

public meta section

/-!
# Lemmas stated from their occurrences, and proofs that cite them

A lemma the grammar of proofs proposes is stated here from its occurrences in the proofs: each
occurrence, written as a closed term over the binders above it, is elaborated, its binders are
opened, and the occurrences are generalized together (`Generalize.generalize`), so that each
parameter's type and each universe level come from Lean's own terms.  The kernel judges the lemma.

The theorems rebuilt as read (`Back.«c»`) are then rewritten to cite the lemmas: at each subterm,
the lemmas whose proof has the same head are tried, largest first, by unifying the lemma's proof
(its parameters as metavariables) with the subterm; a match is replaced by the lemma applied to the
values found.  The kernel judges each rewritten theorem, under the rebuilt theorem's statement, as
`Cited.«c»`.

  back_lemma_of «NAME» := [(«THEOREM» [LEVELS] K := TERM), ..]
      the lemma NAME stated from its occurrences: each TERM abstracts its K binders above
  back_cite_all
      every rebuilt theorem rewritten to cite the lemmas stated so far
-/

open Lean Meta Elab Command Term

namespace Mettapedia.Languages.Lean.Transport.Lemmas

open Mettapedia.Languages.Lean.Transport.Readback
open Mettapedia.Languages.Lean.Transport.Generalize

/-- A lemma that proofs can cite: its name, level parameters and proof (a function of its
parameters), how many parameters, the head its proof's body applies with the number of arguments
(the key it is tried under), and its size. -/
structure Citable where
  name : Name
  levelParams : List Name
  value : Expr
  arity : Nat
  key : Option (Name × Nat)
  size : Nat
  /-- the theorems its occurrences were read from -/
  sources : Array String

/-- The lemmas stated in this file so far. -/
initialize citables : IO.Ref (Array Citable) ← IO.mkRef #[]

/-- The number of distinct subterms: a term's size with what it shares counted once. -/
def dagSize (e : Expr) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut stack := #[e]
  let mut n := 0
  while h : stack.size > 0 do
    let x := stack.back
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    n := n + 1
    match x with
    | .app f a => stack := (stack.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
    | .letE _ t v b _ => stack := ((stack.push t).push v).push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return n

/-- An occurrence elaborated as the readback elaborates a proof: the erased parts filled, no
metavariable left. -/
def elabOccurrence (levels : List Name) (p : Syntax) : TermElabM (Except String Expr) := do
  let (r, logged) ← isolatingLog (α := Except String Expr) <| tryCatchRuntimeEx
    (withLevelNames levels <| withoutErrToSorry do
      let v ← try fillErased (← withSynthesize (elabTerm p none))
        catch e => return .error s!"elaboration: {oneLine (← e.toMessageData.toString)}"
      let v ← instantiateMVars v
      if v.hasExprMVar then return .error "an erased part is not determined"
      if v.hasLevelMVar then return .error "a level is not determined"
      return .ok v)
    (fun e => return .error s!"resources: {oneLine (← e.toMessageData.toString)}")
  return match r, logged with
    | .ok _, some why => .error s!"elaboration: {why}"
    | r, _ => r

/-- The occurrences with their binders opened, all in one context, then `k` on their bodies. -/
partial def openAll {α : Type} (occs : List (Expr × Nat)) (acc : Array Expr)
    (k : Array Expr → MetaM α) : MetaM α :=
  match occs with
  | [] => k acc
  | (e, n) :: rest => lambdaBoundedTelescope e n fun _ body => openAll rest (acc.push body) k

syntax backOcc := "(" ident " [" ident,* "] " num " := " term ")"
syntax "back_lemma_of " ident " := " "[" backOcc,* "]" : command
syntax "back_cite_all" : command

elab_rules : command
  | `(back_lemma_of $n:ident := [$os,*]) => liftTermElabM do
      let key := keyOf n
      let mut occs : Array (Expr × Nat) := #[]
      let mut sources : Array String := #[]
      let mut unread : Nat := 0
      for o in os.getElems do
        match o with
        | `(backOcc| ($c:ident [$ls,*] $k:num := $p)) =>
          match ← elabOccurrence (ls.getElems.toList.map (·.getId)) p with
          | .ok v => occs := occs.push (v, k.getNat); sources := sources.push (keyOf c)
          | .error _ => unread := unread + 1
        | _ => throwUnsupportedSyntax
      if occs.isEmpty then
        logInfo m!"LEMMA-REFUSED {key} | no occurrence read ({unread} unread)"
        return
      let built : Except String Lemma ← openAll occs.toList #[] fun bodies => do
        try
          let l ← generalize bodies
          if l.trivial then return .error "the generalization keeps nothing"
          if l.value.hasFVar || l.type.hasFVar then return .error "a binder from outside was kept"
          return .ok l
        catch e => return .error s!"generalization: {oneLine (← e.toMessageData.toString)}"
      match built with
      | .error why => logInfo m!"LEMMA-REFUSED {key} | {why}"
      | .ok l =>
        let name := Name.str `Back key
        try
          addLemma name l
          let arity := l.args[0]!.size
          let body ← lambdaBoundedTelescope l.value arity fun _ b => pure b
          let head := match body.getAppFn with
            | .const c _ => some (c, body.getAppNumArgs)
            | _ => none
          citables.modify (·.push { name, levelParams := l.levelParams, value := l.value, arity,
                                    key := head, size := dagSize l.value, sources })
          logInfo m!"LEMMA {key} : {oneLine (toString (← ppExpr l.type))} | from {occs.size} occurrences, {unread} unread, {arity} parameters"
        catch e => logInfo m!"LEMMA-REFUSED {key} | {oneLine (← e.toMessageData.toString)}"

/-- Unification of a lemma's proof with a subterm, structurally: without proof irrelevance, under
which two proofs of one proposition unify whatever they are and the lemma's parameters would be left
unassigned; at reducible transparency first, then at the default one. -/
def unifyProof (body e : Expr) : MetaM Bool := do
  let structural {α : Type} (x : MetaM α) : MetaM α :=
    withConfig (fun c => { c with proofIrrelevance := false }) x
  if ← (try structural (withReducible (isDefEq body e)) catch _ => pure false) then return true
  try structural (isDefEq body e) catch _ => pure false

/-- The parameters unification leaves open, read off by structure.  Lean's unifier does not look
inside proof arguments (any two proofs of one proposition are equal), so a parameter that stands
for a proof is assigned here: the lemma's proof and the subterm are walked together, and a
parameter meets the part of the subterm at its position, when that part mentions no binder inside
the match and has the parameter's type. -/
partial def fillByStructure (p t : Expr) : MetaM Unit := do
  let p ← instantiateMVars p
  unless p.hasExprMVar do return
  match p, t with
  | .mvar id, _ =>
    if !(← id.isAssigned) && !t.hasLooseBVars then
      if ← (try isDefEq (← inferType (.mvar id)) (← inferType t) catch _ => pure false) then
        id.assign t
  | .app .., .app .. =>
    if p.getAppNumArgs == t.getAppNumArgs then
      fillByStructure p.getAppFn t.getAppFn
      for (a, b) in p.getAppArgs.zip t.getAppArgs do fillByStructure a b
  | .lam _ d b _, .lam _ d' b' _ | .forallE _ d b _, .forallE _ d' b' _ =>
    fillByStructure d d'; fillByStructure b b'
  | .letE _ ty v b _, .letE _ ty' v' b' _ =>
    fillByStructure ty ty'; fillByStructure v v'; fillByStructure b b'
  | .mdata _ e, _ => fillByStructure e t
  | _, .mdata _ e => fillByStructure p e
  | .proj _ _ e, .proj _ _ e' => fillByStructure e e'
  | _, _ => pure ()

/-- `c`'s proof unified with `e`: the lemma applied to the values found, or none. -/
def tryCite (c : Citable) (e : Expr) : MetaM (Option Expr) := do
  let us ← c.levelParams.mapM fun _ => mkFreshLevelMVar
  let v := c.value.instantiateLevelParams c.levelParams us
  let (ms, _, body) ← lambdaMetaTelescope v (some c.arity)
  unless ← unifyProof body e do return none
  fillByStructure body e
  let ms ← ms.mapM instantiateMVars
  let us ← us.mapM instantiateLevelMVars
  if ms.any (·.hasMVar) || us.any (·.hasMVar) then return none
  -- a citation brings in nothing the subterm did not hold (unification may have unfolded a
  -- definition, whose body names what the proof never did)
  let held := e.getUsedConstantsAsSet
  if ms.any (fun m => m.getUsedConstants.any (!held.contains ·)) then return none
  return some (mkAppN (.const c.name us) ms)

/-- `e` with every subterm a lemma's proof matches replaced by the lemma, outermost first and the
largest lemma first; the lemmas cited, in order. -/
def cite (byKey : Std.HashMap (Name × Nat) (Array Citable)) (binders : Array Citable) (e : Expr) :
    MetaM (Expr × Array Name) := do
  let used ← IO.mkRef (#[] : Array Name)
  let e' ← Meta.transform e (pre := fun s => do
    let cands := match s.getAppFn with
      | .const c _ => byKey.getD (c, s.getAppNumArgs) #[]
      | .lam .. => binders
      | _ => #[]
    for c in cands do
      if let some cited ← tryCite c s then
        used.modify (·.push c.name)
        return .continue (some cited)
    return .continue)
  return (e', ← used.get)

/-- Why a lemma cites nowhere: in the theorem its first occurrence came from, the first subterm
with the lemma's head that the lemma does not match, beside the lemma's proof. -/
def uncitedWhy (c : Citable) : MetaM String := do
  let some src := c.sources[0]? | return "no source"
  let some (.thmInfo info) := (← getEnv).find? (Name.str `Back src) | return s!"no rebuilt {src}"
  let found ← IO.mkRef (none : Option String)
  let matched ← IO.mkRef false
  let some k := c.key | return "a lemma whose proof is a function, tried at functions"
  discard <| Meta.transform info.value (pre := fun s => do
    if ← matched.get then return .done s
    if s.getAppFn.constName? == some k.1 && s.getAppNumArgs == k.2 then
      if (← tryCite c s).isSome then matched.set true
      else if (← found.get).isNone then
        let body ← lambdaBoundedTelescope c.value c.arity fun _ b => pure b
        -- which step fails
        let us ← c.levelParams.mapM fun _ => mkFreshLevelMVar
        let (ms, _, mbody) ← lambdaMetaTelescope (c.value.instantiateLevelParams c.levelParams us) (some c.arity)
        let red ← unifyProof mbody s
        let unassigned ← ms.filterM fun m => return (← instantiateMVars m).hasMVar
        let levels ← us.mapM instantiateLevelMVars
        let step := if red then s!"unified; {unassigned.size} parameters unassigned, levels {levels}" else "not unified"
        found.set (some s!"{step}; in {src}: {(oneLine (toString (← ppExpr s))).take 200} || lemma: {(oneLine (toString (← ppExpr body))).take 200}")
    return .continue)
  if ← matched.get then return s!"in {src}: it matches, inside a larger lemma cited there"
  if let some why := ← found.get then return why
  return s!"in {src}: no subterm with head {k.1}/{k.2}"

elab_rules : command
  | `(back_cite_all) => liftTermElabM do
      let cs ← citables.get
      let lemmaNames : NameSet := cs.foldl (fun s c => s.insert c.name) {}
      let sorted := cs.qsort (fun a b => a.size > b.size)
      let byKey : Std.HashMap (Name × Nat) (Array Citable) := sorted.foldl (init := {}) fun m c =>
        match c.key with
        | some k => m.insert k ((m.getD k #[]).push c)
        | none => m
      let binders := sorted.filter (·.key.isNone)
      let mut theorems : Nat := 0
      let mut citing : Nat := 0
      let mut before : Nat := 0
      let mut after : Nat := 0
      let mut refused : Nat := 0
      let mut uses : Std.HashMap Name (Array String) := {}
      for n in rebuiltNames (← getEnv) do
        if lemmaNames.contains n || !(`Back).isPrefixOf n then continue
        let some (.thmInfo info) := (← getEnv).find? n | continue
        let .str _ key := n | continue
        theorems := theorems + 1
        let size := dagSize info.value
        before := before + size
        let (v, used) ← try cite byKey binders info.value catch _ => pure (info.value, #[])
        if used.isEmpty then
          after := after + size
          logInfo m!"SIZE {key} {size} {size}"
          continue
        match kernelAdd (← getEnv) { name := Name.str `Cited key, levelParams := info.levelParams,
                                     type := info.type, value := v } with
        | .error _ =>
          refused := refused + 1
          after := after + size
          logInfo m!"CITE-REFUSED {key} | kernel"
          logInfo m!"SIZE {key} {size} {size}"
        | .ok env =>
          setEnv env
          citing := citing + 1
          let size' := dagSize v
          after := after + size'
          for u in used.toList.eraseDups do
            let .str _ lk := u | continue
            uses := uses.insert u ((uses.getD u #[]).push key)
            let _ := lk
          logInfo m!"CITED {key} | {used.size} citations of {used.toList.eraseDups.length} lemmas | size {size} -> {size'}"
          logInfo m!"SIZE {key} {size} {size'}"
      for c in cs do
        let .str _ lk := c.name | continue
        let ts := uses.getD c.name #[]
        logInfo m!"LEMMA-USES {lk} | {ts.size} theorems: {ts.toList.take 12}"
        if ts.isEmpty then
          logInfo m!"LEMMA-UNCITED {lk} | {← uncitedWhy c}"
      -- the control: a citation with its first two arguments swapped, which the kernel refuses
      if citing > 0 then
        let mut controlled := false
        for n in rebuiltNames (← getEnv) do
          if controlled then break
          unless (`Cited).isPrefixOf n do continue
          let some (.thmInfo info) := (← getEnv).find? n | continue
          let .str _ key := n | continue
          let some x := info.value.find? (fun y => match y.getAppFn with
              | .const c _ => lemmaNames.contains c && y.getAppNumArgs ≥ 2 && y.getArg! 0 != y.getArg! 1
              | _ => false) | continue
          let args := x.getAppArgs
          let swapped := mkAppN x.getAppFn ((args.set! 0 args[1]!).set! 1 args[0]!)
          let v := info.value.replace fun y => if y == x then some swapped else none
          match kernelAdd (← getEnv) { name := Name.str `Probe key, levelParams := info.levelParams,
                                       type := info.type, value := v } with
          | .ok _ => throwError "CONTROL-ACCEPTED {key} | a citation with its first two arguments swapped"
          | .error _ => logInfo m!"CONTROL-OK cite-swap {key} | a citation with its first two arguments swapped is refused"
          controlled := true
        unless controlled do throwError "no citation with two different first arguments to control"
      let used := cs.filter fun c => !(uses.getD c.name #[]).isEmpty
      let usedSize := used.foldl (fun n c => n + c.size) 0
      logInfo m!"CITATIONS theorems={theorems} citing={citing} refused={refused} lemmas={cs.size} cited={used.size} size {before} -> {after} + lemmas {usedSize} = {after + usedSize}"

end Mettapedia.Languages.Lean.Transport.Lemmas

end
