module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
public meta import Lean

/-!
# Proof-Producing Row-Soundness Tactic for `ModuleReading.SourceBridge`

Given a concrete row `r = rowRule rows ⟨k, hk⟩` read directly from a `.module` file via
`#module_file` (with zero hand-copied rules), `discharge_row_sound` constructs a pure Lean kernel
proof term for `RowSound evalCon HeadSound Rel r`:

1. Reduces ONLY `rowRule rows ⟨k, hk⟩` to its concrete `ModuleRule.mk lhs prems rhs` while keeping
   `mkApp` intact (O(1) per row — does not duplicate the full module list into the proof term).
2. Unpacks `CallSound` on `lhs`, reduces `HeadSound` at the concrete head string via direct `whnf`
   (avoiding `getEqnsFor?` wildcard equation explosion on 300+-head modules), and recursively
   inverts all compound `evalTerm evalCon (θ.applyTerm (mkApp c args)) = some v` and
   `evalCon c [args...] = some v` hypotheses using `whnf` + O(1) `asX?_eq_some` + kernel
   `Lean.Meta.injection` + `subst`.
3. Walks every `.call src tgt` premise in `prems` in order, evaluating ONLY `src`'s argument list
   from known variable decodings via a cached `SimpTheorems` + `whnf` `Simproc` on `evalCon`,
   applying `HeadSound` directly without touching `tgt`, unpacking both total-function and
   existential/relational conclusions (`∃ b, evalTerm ... = some (.tag b) ∧ Rel ... b`), and
   recursively inverting compound `tgt` patterns.
4. Evaluates `rhs` and closes:
   - pure total-function rows (`evalTerm ... = some (.tag (f ...))`) via `simp` + `rfl`,
   - partial-function and inductive-relation rows (`∃ b, evalTerm ... = some (.tag b) ∧ P b`)
     by instantiating the evaluated witness, proving the decoding equation, simplifying `P`, and
     discharging inductive `Prop` constructors + negated/equality side conditions.

All generated proofs are checked by the Lean kernel (`[propext, Classical.choice, Quot.sound]`,
zero `native_decide`, zero custom axioms).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-! The four lemmas below are public: the tactic adds them to its simp set by name when it runs in an
importing file, where private declarations of this module are not visible. -/

theorem forall_imp_left {α : Type*} {p : Prop} {q : α → Prop} :
    (∀ a, p → q a) ↔ (p → ∀ a, q a) :=
  ⟨fun h hp a => h a hp, fun h a hp => h hp a⟩

theorem option_bind_eq_some.{u} {α β : Type u} {o : Option α} {f : α → Option β} {y : β} :
    (o >>= f) = some y ↔ ∃ x, o = some x ∧ f x = some y := by
  cases o <;> simp

theorem option_bind_some.{u} {α β : Type u} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

theorem option_pure_eq.{u} {α : Type u} (x : α) :
    (pure x : Option α) = some x := rfl

/-- A fixed nonempty output identifies the corresponding input head and tail
without introducing existentially quantified intermediate values. -/
theorem sequenceOption_cons_eq_some_cons {α : Type*} (o : Option α) (os : List (Option α))
    (v : α) (vs : List α) :
    sequenceOption (o :: os) = some (v :: vs) ↔ o = some v ∧ sequenceOption os = some vs := by
  cases o <;> cases h : sequenceOption os <;> simp [sequenceOption, h]

/-- A concrete result supplies the same existential witness to both reads. -/
theorem joinPresentWitness {α β : Type*} (embed : α → β) (value : α) :
    ∃ witness, some (embed value) = some (embed witness) ∧ some value = some witness :=
  ⟨value, rfl, rfl⟩

theorem sequenceOption_cons_evidence {α : Type*} {o : Option α} {os : List (Option α)}
    {v : α} {vs : List α} (head : o = some v) (tail : sequenceOption os = some vs) :
    sequenceOption (o :: os) = some (v :: vs) :=
  (sequenceOption_cons_eq_some_cons o os v vs).mpr ⟨head, tail⟩

theorem evalTerm_application_from_reads {L Val : Type} (evalCon : String → List Val → Option Val)
    (head : String) (args : List (FTerm L)) {values : List Val}
    (reads : sequenceOption (args.map (evalTerm evalCon)) = some values) :
    evalTerm evalCon (mkApp head args) = evalCon head values := by
  rw [evalTerm_mkApp, reads]

theorem evalTerm_substituted_application_from_reads {L Val : Type}
    (evalCon : String → List Val → Option Val) (θ : FSubst L) (head : String)
    (args : List (FTerm L)) {values : List Val}
    (reads : sequenceOption (args.map (fun arg => evalTerm evalCon (θ.applyTerm arg))) = some values) :
    evalTerm evalCon (θ.applyTerm (mkApp head args)) = evalCon head values := by
  rw [applyTerm_mkApp]
  apply evalTerm_application_from_reads
  rw [List.map_map]
  exact reads

/-- A substituted first-order call retains its authored list of argument
occurrences. Use this equality before unfolding the call's finite indexing. -/
theorem callSound_applyTerm_mkApp_iff {L Val : Type} (evalCon : String → List Val → Option Val)
    (HeadSound : String → List Val → Option Val → Prop) (θ : FSubst L)
    (head : String) (args : List (FTerm L)) (out : FTerm L) :
    CallSound evalCon HeadSound (θ.applyTerm (mkApp head args)) out ↔
      ∀ values, sequenceOption (args.map (fun arg => evalTerm evalCon (θ.applyTerm arg))) = some values →
        HeadSound head values (evalTerm evalCon out) := by
  simp only [applyTerm_mkApp, callSound_mkApp_iff, List.map_map]
  rfl

theorem evalTerm_mkApp_nil {L Val : Type} (evalCon : String → List Val → Option Val) (head : String) :
    evalTerm evalCon (mkApp (L := L) head []) = evalCon head [] := by
  simp only [evalTerm_mkApp, List.map_nil, sequenceOption_nil]

theorem evalTerm_applyTerm_mkApp_nil {L Val : Type} (evalCon : String → List Val → Option Val)
    (θ : FSubst L) (head : String) : evalTerm evalCon (θ.applyTerm (mkApp head [])) = evalCon head [] := by
  rw [applyTerm_mkApp, List.map_nil, evalTerm_mkApp_nil]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

end

/-! The tactic itself runs at elaboration time: a meta section whose bodies are not exposed, so its
public entry points may call its private steps. -/

public meta section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

open Lean Meta Elab Tactic

/-- Reduce a concrete `evalCon "str" [args...]` application down to its branch body, stopping
immediately at `Bind.bind`, `Option.bind`, `Pure.pure`, `Option.some`, or `Option.none` so that
`option_bind_eq_some` / `option_bind_some` match cleanly without ever expanding `Option.bind.match_1`. -/
private partial def reduceEvalConApp (e : Expr) : MetaM Expr := withTransparency .default do
  let isStop (x : Expr) : Bool :=
    x.isAppOf ``Bind.bind || x.isAppOf ``Option.bind || x.isAppOf ``Pure.pure ||
    x.isAppOf ``Option.some || x.isAppOf ``Option.none
  let rec go (fuel : Nat) (x : Expr) : MetaM Expr := do
    if fuel == 0 || isStop x then return x
    let x' ← whnfCore x
    if isStop x' then return x'
    if x'.isAppOf ``ite || x'.isAppOf ``dite then
      let args := x'.getAppArgs
      if args.size >= 5 then
        let dec ← whnf args[2]!
        return ← go (fuel - 1) (mkAppN x'.getAppFn (args.set! 2 dec))
    else if x'.isAppOf ``cond then
      let args := x'.getAppArgs
      if args.size >= 4 then
        let b ← whnf args[1]!
        return ← go (fuel - 1) (mkAppN x'.getAppFn (args.set! 1 b))
    else if x'.isAppOf ``Bool.casesOn || x'.isAppOf ``Decidable.casesOn then
      let args := x'.getAppArgs
      if args.size >= 3 then
        let scrut ← whnf args[args.size - 1]!
        if scrut != args[args.size - 1]! then
          return ← go (fuel - 1) (mkAppN x'.getAppFn (args.set! (args.size - 1) scrut))
    match ← unfoldDefinition? x' with
    | some x'' => go (fuel - 1) x''
    | none => return x'
  go 4000 e

/-- Reduce a `ModuleRule` expression down to `ModuleRule.mk lhs prems rhs` while preserving
`mkApp` applications (never unfolding `mkApp` into `Term.app`). -/
private partial def reduceFTerm (e : Expr) : MetaM Expr := do
  let rec go (x : Expr) : MetaM Expr := do
    if x.isAppOfArity ``mkApp 3 then
      let args := x.getAppArgs
      let h ← reduce args[1]!
      let argList ← reduceFTermList args[2]!
      return mkAppN x.getAppFn #[args[0]!, h, argList]
    else if x.isAppOfArity ``Mettapedia.Logic.LP.Term.var 2 then
      let args := x.getAppArgs
      let idx ← reduce args[1]!
      return mkAppN x.getAppFn #[args[0]!, idx]
    else
      let x' ← whnfCore x
      if x'.isAppOfArity ``mkApp 3 || x'.isAppOfArity ``Mettapedia.Logic.LP.Term.var 2 then
        go x'
      else
        match ← unfoldDefinition? x' with
        | some x'' => go x''
        | none => return x'
  go e
where
  reduceFTermList (e : Expr) : MetaM Expr := do
    let e' ← whnf e
    if e'.isAppOfArity ``List.nil 1 then
      return e'
    else if e'.isAppOfArity ``List.cons 3 then
      let args := e'.getAppArgs
      let hd ← reduceFTerm args[1]!
      let tl ← reduceFTermList args[2]!
      return mkAppN e'.getAppFn #[args[0]!, hd, tl]
    else
      return e'

private partial def reduceFPremise (e : Expr) : MetaM Expr := do
  let e' ← whnf e
  if e'.isAppOfArity ``ModuleReading.Premise.call 3 then
    let args := e'.getAppArgs
    let src ← reduceFTerm args[1]!
    let tgt ← reduceFTerm args[2]!
    return mkAppN e'.getAppFn #[args[0]!, src, tgt]
  else
    return e'

private partial def reduceFPremiseList (e : Expr) : MetaM (Expr × List (Nat × Expr × Expr × Expr)) := do
  let rec go (idx : Nat) (x : Expr) : MetaM (Expr × List (Nat × Expr × Expr × Expr)) := do
    let x' ← whnf x
    if x'.isAppOfArity ``List.nil 1 then
      return (x', [])
    else if x'.isAppOfArity ``List.cons 3 then
      let args := x'.getAppArgs
      let hd ← reduceFPremise args[1]!
      let (tl, rest) ← go (idx + 1) args[2]!
      let built := mkAppN x'.getAppFn #[args[0]!, hd, tl]
      if hd.isAppOfArity ``ModuleReading.Premise.call 3 then
        let cargs := hd.getAppArgs
        return (built, (idx, hd, cargs[1]!, cargs[2]!) :: rest)
      else
        return (built, rest)
    else
      return (x', [])
  go 0 e

private def reduceModuleRule (e : Expr) : MetaM (Expr × List (Nat × Expr × Expr × Expr)) := do
  let e' ← whnf e
  if e'.isAppOfArity ``ModuleReading.ModuleRule.mk 4 then
    let args := e'.getAppArgs
    let lhs ← reduceFTerm args[1]!
    let (prems, calls) ← reduceFPremiseList args[2]!
    let rhs ← reduceFTerm args[3]!
    return (mkAppN e'.getAppFn #[args[0]!, lhs, prems, rhs], calls)
  else
    return (e', [])

/-- Collect all local hypotheses of shape `evalTerm evalCon _ = some _`. -/
private def getEvalTermEqHyps (evalConName : Name) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let mut out : Array Expr := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isAppOf ``evalTerm && rhs.isAppOf ``Option.some then
        let args := lhs.getAppArgs
        if args.size >= 3 && args[2]!.isConstOf evalConName then
          out := out.push (mkFVar decl.fvarId)
  return out

/-- Collect useful local non-eval equality hypotheses for Step 4:
1. Reversed constructor-destructuring equalities (`h : ctorApp = nonCtorApp` → `Eq.symm h`),
2. Forward function equalities (`h : nonCtorNonVar = rhs`, e.g. `typeOf? t = some ty`,
   `getName? tb n = some s`, `namedOrder [] a b = some .eq`). -/
private def getStep4EqHyps (evalConName : Name) : MetaM (Array Expr) := do
  let env ← getEnv
  let lctx ← getLCtx
  let mut out : Array Expr := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs == rhs then continue
      if lhs.isAppOf ``evalTerm then
        let args := lhs.getAppArgs
        if args.size >= 3 && args[2]!.isConstOf evalConName && rhs.isAppOf ``Option.some then
          out := out.push (mkFVar decl.fvarId)
        continue
      if lhs.isAppOf ``sequenceOption then continue
      let lhsIsCtor := match lhs.getAppFn.constName? with | some c => env.isConstructor c | none => false
      let rhsIsCtor := match rhs.getAppFn.constName? with | some c => env.isConstructor c | none => false
      if lhsIsCtor && !rhsIsCtor && !rhs.isFVar then
        let symmPrf ← mkEqSymm (mkFVar decl.fvarId)
        out := out.push symmPrf
      else if !lhsIsCtor && !lhs.isFVar then
        out := out.push (mkFVar decl.fvarId)
  return out

/-- Find a local `sequenceOption _ = some _` hypothesis. -/
private def findSeqHyp : MetaM (Option FVarId) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isAppOf ``sequenceOption && rhs.isAppOf ``Option.some then
        return some decl.fvarId
  return none

/-- Find one local hypothesis of shape:
- `0`: `evalTerm evalCon (mkApp _ _) = some _`
- `1`: `evalTerm evalCon (θ.applyTerm (mkApp _ _)) = some _`
- `2`: `evalCon "str" [args...] = some _` (concrete string & concrete list argument). -/
private def findCompoundEvalHyp (evalConName : Name) (skip : Array FVarId) :
    MetaM (Option (FVarId × Nat)) := do
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if skip.contains decl.fvarId then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isAppOf ``Option.some then
        if lhs.isAppOf ``evalTerm then
          let args := lhs.getAppArgs
          if args.size >= 4 && args[2]!.isConstOf evalConName then
            let termArg := args[3]!
            if termArg.isAppOf ``mkApp then
              return some (decl.fvarId, 0)
            else if termArg.isAppOf ``Mettapedia.Logic.LP.Subst.applyTerm then
              let sargs := termArg.getAppArgs
              if sargs.size >= 3 && sargs[2]!.isAppOf ``mkApp then
                return some (decl.fvarId, 1)
        else if lhs.isAppOf evalConName then
          let args := lhs.getAppArgs
          if args.size == 2 && args[0]!.isRawNatLit == false &&
              (args[1]!.isAppOf ``List.cons || args[1]!.isAppOf ``List.nil) then
            return some (decl.fvarId, 2)
  return none

/-- Count leading `Prop`-typed hypotheses in a theorem type (to filter out huge catch-all wildcard
equational lemmas). -/
private def countPropHyps (e : Expr) : MetaM Nat := do
  forallTelescope e fun xs _ => do
    let mut n := 0
    for x in xs do
      if ← isProp (← inferType x) then
        n := n + 1
    return n

/-- Add constant names to a `SimpTheorems` table (theorems at default priority 1000;
pattern-matching definitions via non-explosive `getEqnsFor?` at priority 500; simple definitions
via `addDeclToUnfold`). Never calls `getEqnsFor?` on `skipNames` (such as `evalCon` / `HeadSound`,
which are reduced directly by `whnf`). -/
private def addLemmasToSimpTheorems (base : SimpTheorems) (lemmas : Array Name)
    (skipNames : Array Name := #[]) : MetaM SimpTheorems := do
  let env ← getEnv
  let mut st := base
  for nm in lemmas do
    if skipNames.contains nm then continue
    match env.find? nm with
    | some info =>
      -- The public artifact can expose a proved theorem without its proof.
      -- The proposition is the rewriting contract in either representation.
      if ← isProp info.type then
        try st ← st.addConst nm catch _ => pure ()
        continue
      let addedEqns ← try
        if let some eqns ← getEqnsFor? nm then
          if eqns.isEmpty then
            pure false
          else
            for eq in eqns do
              let skip : Bool ← match env.find? eq with
                | some info => pure (Nat.ble 4 (← countPropHyps info.type))
                | none => pure false
              if !skip then
                try st ← st.addConst eq (prio := 500) catch _ => pure ()
            pure true
        else
          pure false
      catch _ => pure false
      if !addedEqns then
        try st ← st.addDeclToUnfold nm catch _ => pure ()
    | none => pure ()
  return st

/-- Build a `Simp.Context` starting from a pre-cached `SimpTheorems` and adding only local proof
expressions for the current row. -/
private def mkSimpCtxFromCache (base : SimpTheorems) (localPrfs : Array Expr) :
    MetaM Simp.Context := do
  let mut st := base
  let mut idx : Nat := 0
  for prf in localPrfs do
    try
      let origin : Origin := if prf.isFVar then .fvar prf.fvarId! else .other (Name.mkSimple s!"loc_{idx}")
      st ← st.add origin #[] prf
      idx := idx + 1
    catch _ => pure ()
  Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[st])

/-- Build a `Simp.Simprocs` table containing a fast `whnf` reducer for concrete
`evalConName "str" [args...]` applications (zero `getEqnsFor?` wildcard explosion!). -/
private def mkEvalConSimprocs (evalConName : Name) : MetaM Simp.Simprocs := do
  let sp : Simp.Simproc := fun e => do
    if e.isAppOfArity evalConName 2 then
      let args := e.getAppArgs
      if let Expr.lit (.strVal _) := args[0]! then
        if args[1]!.isAppOf ``List.cons || args[1]!.isAppOf ``List.nil then
          let e' ← reduceEvalConApp e
          if e' != e then
            return .visit { expr := e' }
    return .continue
  let mut simprocs : Simp.Simprocs := {}
  let keys : Array SimpTheoremKey := #[.const evalConName 2, .star, .star]
  simprocs := simprocs.addCore keys evalConName true (.inl sp)
  return simprocs

/-- Lemmas for unpacking hypotheses (`sequenceOption`, `Option.bind`, injectivity, existentials).
Does NOT include `evalTerm_mkApp`. -/
private def hypSimpLemmas : Array Name := #[
  ``applyTerm_mkApp,
  ``List.map_cons,
  ``List.map_nil,
  ``sequenceOption_nil,
  ``sequenceOption_cons_some,
  ``sequenceOption_cons_none,
  ``sequenceOption_cons_eq_some,
  ``sequenceOption_nil_eq_some,
  ``Option.map_some,
  ``Option.bind_some,
  ``Option.bind_eq_some_iff,
  ``Option.pure_def,
  ``option_bind_eq_some,
  ``option_bind_some,
  ``option_pure_eq,
  ``Option.some.injEq,
  ``List.cons.injEq,
  ``Prod.mk.injEq,
  ``exists_and_left,
  ``exists_and_right,
  ``exists_eq_left,
  ``exists_eq_left',
  ``exists_eq_right,
  ``exists_eq_right',
  ``and_true,
  ``true_and,
  ``eq_self
]

/-- Lemmas for forward evaluation of known terms (premise `src` arguments and RHS). -/
private def evalSimpLemmas : Array Name :=
  #[``evalTerm_mkApp] ++ hypSimpLemmas

/-- Lemmas for specializing `HeadSound` premise conclusions. -/
private def premSpecLemmas : Array Name := #[
  ``forall_imp_left,
  ``forall_eq,
  ``forall_eq',
  ``and_imp,
  ``true_implies,
  ``List.cons.injEq,
  ``Option.some.injEq,
  ``and_true,
  ``true_and,
  ``eq_self
]

/-- Pre-built per-invocation `SimpTheorems` & `Simprocs` cache (constructed once per
`discharge_rows_sound` call instead of hundreds of times per slice). -/
private structure TacticCache where
  evalConName : Name
  headSoundName : Name
  extraLemmas : Array Name
  callSoundBase : SimpTheorems
  hypBase : SimpTheorems
  invBase : SimpTheorems
  invApplyBase : SimpTheorems
  premBase : SimpTheorems
  evalBase : SimpTheorems
  simprocs : Simp.Simprocs

/-- Automatically collect `ctor.injEq` theorems for the value universe `Val` (inferred from
`evalCon : String → List Val → Option Val`) and all inductive/structure field types of `Val`, so
slices never need to list `*.injEq` lemmas manually. -/
private def collectValInjEqs (evalConName : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some info := env.find? evalConName | return #[]
  forallTelescope info.type fun _ body => do
    let body ← whnf body
    if !body.isAppOfArity ``Option 1 then return #[]
    let valTy ← whnf body.getAppArgs[0]!
    let some valName := valTy.getAppFn.constName? | return #[]
    let some (.inductInfo valInd) := env.find? valName | return #[]
    let mut out : Array Name := #[]
    let mut seenInd : NameSet := {}
    for ctor in valInd.ctors do
      let inj := ctor.str "injEq"
      if env.contains inj then out := out.push inj
      if let some ctorInfo := env.find? ctor then
        let fieldTypeNames ← forallTelescope ctorInfo.type fun xs _ => do
          let mut fnames : Array Name := #[]
          for x in xs do
            let xTy ← whnf (← inferType x)
            if let some fName := xTy.getAppFn.constName? then
              fnames := fnames.push fName
          return fnames
        for fName in fieldTypeNames do
          if !seenInd.contains fName then
            seenInd := seenInd.insert fName
            if let some (.inductInfo fInd) := env.find? fName then
              for fCtor in fInd.ctors do
                let fInj := fCtor.str "injEq"
                if env.contains fInj then out := out.push fInj
    return out

private def buildTacticCache (evalConName headSoundName : Name) (extraLemmas : Array Name) :
    MetaM TacticCache := do
  let skip := #[evalConName, headSoundName]
  let valInjEqs ← collectValInjEqs evalConName
  let allExtras := extraLemmas ++ valInjEqs
  let callSoundBase ← addLemmasToSimpTheorems {} #[``applyTerm_mkApp, ``callSound_mkApp_iff] skip
  let hypBase ← addLemmasToSimpTheorems {} (hypSimpLemmas ++ allExtras) skip
  let invBase ← addLemmasToSimpTheorems hypBase #[``evalTerm_mkApp_eq_some] skip
  let invApplyBase ← addLemmasToSimpTheorems invBase #[``applyTerm_mkApp] skip
  let premBase ← addLemmasToSimpTheorems {} (premSpecLemmas ++ allExtras) skip
  let evalBase ← addLemmasToSimpTheorems {} (evalSimpLemmas ++ allExtras) skip
  let simprocs ← mkEvalConSimprocs evalConName
  return {
    evalConName, headSoundName, extraLemmas, callSoundBase, hypBase, invBase, invApplyBase,
    premBase, evalBase, simprocs
  }

/-- Simplify the main target using a cached `SimpTheorems`, `Simprocs`, and local proofs. -/
private def simpTargetCached (base : SimpTheorems) (simprocs : Simp.Simprocs)
    (localPrfs : Array Expr) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let ctx ← g.withContext <| mkSimpCtxFromCache base localPrfs
  let (res, _) ← simpGoal g ctx (simprocs := #[simprocs]) (simplifyTarget := true)
  match res with
  | none => setGoals []
  | some (_, g') => replaceMainGoal [g']

/-- Simplify a single local hypothesis `fv`, returning its updated `FVarId`. -/
private def simpHypCached (base : SimpTheorems) (simprocs : Simp.Simprocs)
    (localPrfs : Array Expr) (fv : FVarId) : TacticM (Option FVarId) := do
  if (← getGoals).isEmpty then return none
  let g ← getMainGoal
  let ctx ← g.withContext <| mkSimpCtxFromCache base localPrfs
  let (res, _) ← simpLocalDecl g fv ctx (simprocs := #[simprocs])
  match res with
  | none =>
    setGoals []
    return none
  | some (currentFVar, g') =>
    replaceMainGoal [g']
    return some currentFVar

/-- Fully destructure all `∃`, `∧`, and `False` in a local hypothesis. -/
private partial def destructHyp (fv : FVarId) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let ty? ← g.withContext do
    if let some decl := (← getLCtx).find? fv then
      return some (← instantiateMVars decl.type)
    else
      return none
  let some ty := ty? | return
  if ty.isAppOf ``Exists || ty.isAppOf ``And then
    let subgoals ← g.cases fv
    match subgoals.toList with
    | [sg] =>
      replaceMainGoal [sg.mvarId]
      let fvs := sg.fields.filterMap fun e => if e.isFVar then some e.fvarId! else none
      for f in fvs do
        if (← getGoals).isEmpty then return
        destructHyp f
    | _ => replaceMainGoal (subgoals.toList.map (·.mvarId))
  else if ty.isAppOf ``False then
    let subgoals ← g.cases fv
    replaceMainGoal (subgoals.toList.map (·.mvarId))
  else
    pure ()

/-- Normalize local equality hypotheses to fixpoint:
1. Substitute simple variable equalities `x = e` or `e = x` (`x ≠ θ`, `x ∉ e`).
2. Apply kernel `injection` to any constructor-vs-constructor equality `C ... = D ...`, closing
   contradictory branches immediately and splitting matching constructors into field equalities. -/
private partial def substSimpleEqs (θFv : FVarId) : TacticM Unit := do
  for _ in [:120] do
    if (← getGoals).isEmpty then return
    let g ← getMainGoal
    let action ← g.withContext do
      let env ← getEnv
      let lctx ← getLCtx
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty ← instantiateMVars decl.type
        if let some (_, lhs, rhs) := ty.eq? then
          if lhs == rhs then continue
          if lhs.isFVar && lhs.fvarId! != θFv && !(rhs.containsFVar lhs.fvarId!) then
            return some (true, decl.fvarId)
          if rhs.isFVar && rhs.fvarId! != θFv && !(lhs.containsFVar rhs.fvarId!) then
            return some (true, decl.fvarId)
          let lhsCtor := match lhs.getAppFn.constName? with | some c => env.isConstructor c | none => false
          let rhsCtor := match rhs.getAppFn.constName? with | some c => env.isConstructor c | none => false
          if lhsCtor && rhsCtor then
            return some (false, decl.fvarId)
      return none
    match action with
    | none => return
    | some (true, eqFv) =>
      try
        let g' ← subst g eqFv
        replaceMainGoal [g']
      catch _ => return
    | some (false, eqFv) =>
      try
        match ← injection g eqFv with
        | .solved =>
          setGoals []
          return
        | .subgoal g' _ _ =>
          replaceMainGoal [g']
      catch _ => return

/-- Recursively invert all compound `evalTerm evalCon (θ.applyTerm (mkApp c args)) = some v`
and `evalCon c [args...] = some v` hypotheses in the local context. -/
private partial def invertCompoundHyps (θFv : FVarId) (cache : TacticCache) : TacticM Unit := do
  let mut skip : Array FVarId := #[]
  for _ in [:100] do
    if (← getGoals).isEmpty then return
    let g ← getMainGoal
    let found ← g.withContext <| findCompoundEvalHyp cache.evalConName skip
    match found with
    | none => return
    | some (fv, kind) =>
      let oldTy ← g.withContext do instantiateMVars (← fv.getType)
      -- For `kind == 2` (`evalCon "c" [args...] = some v`), reduce LHS directly without expanding `Bind.bind`
      let fvCur ←
        if kind == 2 then
          let g' ← g.withContext do
            if let some (_, lhs, rhs) := oldTy.eq? then
              let lhs' ← reduceEvalConApp lhs
              if lhs' != lhs then
                g.replaceLocalDeclDefEq fv (← mkEq lhs' rhs)
              else
                return g
            else
              return g
          replaceMainGoal [g']
          pure fv
        else
          pure fv
      let base := match kind with
        | 1 => cache.invApplyBase
        | 0 => cache.invBase
        | _ => cache.hypBase
      let fv'? ← if kind == 2 then simpHypCached base cache.simprocs #[] fvCur else do
        let decl ← (← getMainGoal).withContext <| fvCur.getDecl
        let hyp := mkIdent decl.userName
        let previous ← saveState
        try
          evalTactic (← `(tactic| simp only [applyTerm_mkApp, List.map_cons, List.map_nil,
            evalTerm_mkApp_eq_some, sequenceOption_cons_eq_some, sequenceOption_nil_eq_some,
            Option.some.injEq, List.cons.injEq, exists_and_left, and_true, true_and] at $hyp:ident))
          if (← getGoals).isEmpty then pure none else
            (← getMainGoal).withContext do
              return ((← getLCtx).findFromUserName? decl.userName).map fun d => d.fvarId
        catch _ =>
          restoreState previous
          simpHypCached base cache.simprocs #[] fvCur
      if (← getGoals).isEmpty then return
      if let some fv' := fv'? then
        let newTy? ← (← getMainGoal).withContext do
          if let some decl := (← getLCtx).find? fv' then
            return some (← instantiateMVars decl.type)
          else
            return none
        match newTy? with
        | none => substSimpleEqs θFv
        | some newTy =>
          if newTy == oldTy then
            skip := skip.push fv'
          else
            destructHyp fv'
            if (← getGoals).isEmpty then return
            substSimpleEqs θFv
      else
        substSimpleEqs θFv

/-- Merge duplicate `evalTerm evalCon t = some v₁` and `evalTerm evalCon t = some v₂` hypotheses
for the same term `t` (arising from non-linear shared variables across LHS/premises): derive
`some v₁ = some v₂`, inject constructors, substitute variable equalities, and clear duplicates. -/
private partial def mergeDuplicateEvalHyps (θFv : FVarId) (cache : TacticCache)
    (fuel : Nat := 24) : TacticM Unit := do
  if fuel == 0 || (← getGoals).isEmpty then return
  let dup? ← (← getMainGoal).withContext do
    let lctx ← getLCtx
    let mut seen : Array (Expr × FVarId × Expr) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if let some (_, lhs, rhs) := ty.eq? then
        if lhs.isAppOf ``evalTerm && rhs.isAppOf ``Option.some then
          let args := lhs.getAppArgs
          if args.size >= 4 && args[2]!.isConstOf cache.evalConName then
            let termExpr := args[3]!
            if let some (_, h1, v1) := seen.find? (fun p => p.1 == termExpr) then
              return some (h1, v1, decl.fvarId, rhs)
            else
              seen := seen.push (termExpr, decl.fvarId, rhs)
    return none
  match dup? with
  | none => return
  | some (h1, v1, h2, v2) =>
    if v1 == v2 then
      let g ← getMainGoal
      let g ← try g.clear h2 catch _ => pure g
      replaceMainGoal [g]
      mergeDuplicateEvalHyps θFv cache (fuel - 1)
    else
      let g ← getMainGoal
      let (hmFv, g) ← g.withContext do
        let eqPrf ← mkEqTrans (← mkEqSymm (mkFVar h1)) (mkFVar h2)
        let eqTy ← inferType eqPrf
        let g' ← g.assert `hmerge eqTy eqPrf
        let (hm, g'') ← g'.intro1
        let g''' ← try g''.clear h2 catch _ => pure g''
        return (hm, g''')
      replaceMainGoal [g]
      let hmFv'? ← simpHypCached cache.hypBase cache.simprocs #[] hmFv
      if (← getGoals).isEmpty then return
      if let some fv' := hmFv'? then
        destructHyp fv'
        if (← getGoals).isEmpty then return
      substSimpleEqs θFv
      if (← getGoals).isEmpty then return
      mergeDuplicateEvalHyps θFv cache (fuel - 1)

/-- Build a proof term for `x ∈ xs` at known 0-based index `idx` in O(idx) time. -/
private def mkListMemProof (idx : Nat) (x xs : Expr) : MetaM Expr := do
  let rec go (k : Nat) (cur : Expr) : MetaM Expr := do
    let cur' ← whnf cur
    if cur'.isAppOfArity ``List.cons 3 then
      let args := cur'.getAppArgs
      let α := args[0]!
      let hd := args[1]!
      let tl := args[2]!
      let u ← getDecLevel α
      match k with
      | 0 => return mkApp3 (mkConst ``List.mem_cons_self [u]) α hd tl
      | k' + 1 =>
        let sub ← go k' tl
        return mkApp5 (mkConst ``List.mem_cons_of_mem [u]) α hd x tl sub
    else
      throwError "mkListMemProof: expected List.cons at index {k}"
  go idx xs

/-- Pure `MetaM` equality normalizer for `closeSimpleSubgoal`: splits `And` hypotheses, substitutes
introduced variable equalities, and applies kernel `injection` to constructor-vs-constructor
equalities (including nested mismatches like `.Comb (.Var _ _) _ = .Comb (.Abs _ _) _`). Returns
`none` if solved by a contradictory `injection`. -/
private partial def normalizeIntroEqs (g : MVarId) (fuel : Nat := 40) : MetaM (Option MVarId) := do
  if fuel == 0 then return some g
  let action ← g.withContext do
    let env ← getEnv
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.isAppOf ``And then
        return some (2, decl.fvarId)
      if let some (_, lhs, rhs) := ty.eq? then
        if lhs == rhs then continue
        let lhs' ← whnf lhs
        let rhs' ← whnf rhs
        let lc := match lhs'.getAppFn.constName? with | some c => env.isConstructor c | none => false
        let rc := match rhs'.getAppFn.constName? with | some c => env.isConstructor c | none => false
        if lc && rc then
          return some (0, decl.fvarId)
        if lhs.isFVar && !(rhs.containsFVar lhs.fvarId!) then
          return some (1, decl.fvarId)
        if rhs.isFVar && !(lhs.containsFVar rhs.fvarId!) then
          return some (1, decl.fvarId)
    return none
  match action with
  | none => return some g
  | some (2, andFv) =>
    try
      let sgs ← g.cases andFv
      match sgs.toList with
      | [sg] => normalizeIntroEqs sg.mvarId (fuel - 1)
      | [] => return none
      | _ => return some g
    catch _ => return some g
  | some (1, eqFv) =>
    try
      let g' ← subst g eqFv
      normalizeIntroEqs g' (fuel - 1)
    catch _ => return some g
  | some (_, eqFv) =>
    try
      match ← injection g eqFv with
      | .solved => return none
      | .subgoal g' _ _ => normalizeIntroEqs g' (fuel - 1)
    catch _ => return some g

/-- Check whether a local hypothesis type `hTy` is an implication/forall whose conclusion has head
constant `targetHead` (so `apply h` is worth attempting). -/
private def hasConclusionHead (hTy : Expr) (targetHead : Name) : MetaM Bool := do
  forallTelescope hTy fun xs body => do
    if xs.isEmpty then return false
    return body.getAppFn.constName? == some targetHead

/-- Fallback constructor application for inductive `Prop` constructors whose conclusion projects
fields of an implicit structure parameter (e.g. `th.asl`, `th.concl`), blocking standard
higher-order unification in `MVarId.apply`. Eta-expands any structure-typed metavariable projected
in the conclusion before unifying, returning `Prop` subgoals first so existential witnesses are
resolved before remaining metavariables are checked. -/
private def applyCtorWithStructEta (g : MVarId) (ctor : Name) : MetaM (Option (List MVarId)) :=
  g.withContext do
    let env ← getEnv
    let target ← instantiateMVars (← g.getType)
    let c ← mkConstWithFreshMVarLevels ctor
    let cTy ← inferType c
    let (mvars, _, concl) ← forallMetaTelescopeReducing cTy
    let mut expanded := false
    let mut extraMvars : Array Expr := #[]
    for m in mvars do
      let mId := m.mvarId!
      if ← mId.isAssigned then continue
      let projectedInConcl := (concl.find? fun e =>
        (e.isProj && e.projExpr! == m) ||
        (e.isApp && e.appArg! == m &&
          match e.appFn!.getAppFn.constName? with
          | some fn => (env.getProjectionFnInfo? fn).isSome
          | none => false)).isSome
      if !projectedInConcl then continue
      let mTy ← whnf (← mId.getType)
      if let some indName := mTy.getAppFn.constName? then
        if isStructure env indName then
          let ctorVal := getStructureCtor env indName
          let ctorConst ← mkConstWithFreshMVarLevels ctorVal.name
          let ctorApp := mkAppN ctorConst (mTy.getAppArgs.extract 0 ctorVal.numParams)
          let (fieldMvars, _, _) ← forallMetaTelescopeReducing (← inferType ctorApp)
          let etaVal := mkAppN ctorApp fieldMvars
          if ← isDefEq m etaVal then
            expanded := true
            extraMvars := extraMvars ++ fieldMvars
    if !expanded then return none
    if !(← isDefEq (← instantiateMVars concl) target) then return none
    g.assign (mkAppN c mvars)
    let mut propGoals : Array MVarId := #[]
    let mut otherGoals : Array MVarId := #[]
    for m in mvars ++ extraMvars do
      let mId := m.mvarId!
      if !(← mId.isAssigned) then
        if ← isProp (← mId.getType) then
          propGoals := propGoals.push mId
        else
          otherGoals := otherGoals.push mId
    return some (propGoals.toList ++ otherGoals.toList)

/-- Try to close a single side-condition subgoal (after applying an inductive constructor or
extracting an existential witness): handles `assumption`, `rfl`, `simp`, `∀`/`→`/`¬` introduction
with constructor injection & substitution, `And` splitting, local continuation hypotheses, and
inductive `Prop` constructors up to bounded depth. -/
private partial def closeSimpleSubgoal (cache : TacticCache) (step4Hyps : Array Expr)
    (g : MVarId) (depth : Nat := 2) : MetaM Bool := do
  if ← g.isAssigned then return true
  -- 1. Direct assumption or rfl
  if (← g.assumptionCore) then return true
  try g.refl; return true catch _ => pure ()
  -- 2. Try `simp` with `cache.evalBase` + `step4Hyps`
  let s ← saveState
  let ctx ← g.withContext <| mkSimpCtxFromCache cache.evalBase step4Hyps
  let (res, _) ← simpGoal g ctx (simprocs := #[cache.simprocs]) (simplifyTarget := true)
  match res with
  | none => return true
  | some (_, g') =>
    if (← g'.assumptionCore) then return true
    try withTransparency .all g'.refl; return true catch _ => pure ()
    let ty ← g'.withContext do instantiateMVars (← g'.getType)
    -- 3. Handle `∀`, `→`, `¬`, and `≠` by introducing, normalizing equalities/injections, and recursing
    if ty.isForall || ty.isAppOf ``Not || ty.isAppOf ``Ne then
      let s2 ← saveState
      try
        let (xs0, g20) ← g'.intros
        let mut xs := xs0
        let mut g2 := g20
        let ty2 ← g2.withContext do instantiateMVars (← g2.getType)
        if ty2.isAppOf ``Not || ty2.isAppOf ``Ne then
          let (x, g3) ← g2.intro1
          xs := xs.push x
          g2 := g3
        if !xs.isEmpty then
          match ← normalizeIntroEqs g2 with
          | none => return true
          | some g3 =>
            let hyps3 ← g3.withContext <| getStep4EqHyps cache.evalConName
            if ← closeSimpleSubgoal cache hyps3 g3 depth then return true
        restoreState s2
      catch _ => restoreState s2
    -- 4. Handle `And`, local continuation hypotheses, and inductive `Prop` constructors
    if depth > 0 then
      if ty.isAppOf ``And then
        let s3 ← saveState
        try
          let sgs ← g'.apply (mkConst ``And.intro)
          let mut ok := true
          for sg in sgs do
            if !(← closeSimpleSubgoal cache step4Hyps sg depth) then
              ok := false; break
          if ok then return true
          restoreState s3
        catch _ => restoreState s3
      if ty.isAppOfArity ``Exists 2 then
        let sEx ← saveState
        try
          let bTy := ty.getAppArgs[0]!
          let bodyLam := ty.getAppArgs[1]!
          let u ← g'.withContext <| getDecLevel bTy
          let sgs0 ← g'.apply (mkApp2 (mkConst ``Exists.intro [u]) bTy bodyLam)
          let mut propGoals : Array MVarId := #[]
          let mut otherGoals : Array MVarId := #[]
          for mId in sgs0 do
            if ← mId.withContext (isProp (← instantiateMVars (← mId.getType))) then
              propGoals := propGoals.push mId
            else
              otherGoals := otherGoals.push mId
          let mut ok := true
          for sg in propGoals.toList ++ otherGoals.toList do
            if !(← closeSimpleSubgoal cache step4Hyps sg depth) then
              ok := false; break
          if ok then return true
          restoreState sEx
        catch _ => restoreState sEx
      if let some headName := ty.getAppFn.constName? then
        -- 4a. Try matching local continuation hypotheses (`h : ∀ ..., ... → Head ...`)
        let candHyps ← g'.withContext do
          let lctx ← getLCtx
          let mut out : Array FVarId := #[]
          for decl in lctx do
            if decl.isImplementationDetail then continue
            let dty ← instantiateMVars decl.type
            if ← hasConclusionHead dty headName then
              out := out.push decl.fvarId
          return out
        for hfv in candHyps do
          let sH ← saveState
          try
            let sgs ← g'.apply (mkFVar hfv)
            let mut ok := true
            for sg in sgs do
              if !(← closeSimpleSubgoal cache step4Hyps sg (depth - 1)) then
                ok := false; break
            if ok then return true
            restoreState sH
          catch _ => restoreState sH
        -- 4b. Try inductive `Prop` constructors (with structure-projection eta fallback)
        if let some (.inductInfo indInfo) := (← getEnv).find? headName then
          if ← g'.withContext (isProp ty) then
            for ctor in indInfo.ctors do
              let s4 ← saveState
              let sgs? : Option (List MVarId) ←
                try
                  pure (some (← g'.apply (mkConst ctor)))
                catch _ =>
                  restoreState s4
                  try
                    applyCtorWithStructEta g' ctor
                  catch _ =>
                    restoreState s4
                    pure none
              if let some sgs := sgs? then
                let mut ok := true
                for sg in sgs do
                  if !(← closeSimpleSubgoal cache step4Hyps sg (depth - 1)) then
                    ok := false; break
                if ok then return true
              restoreState s4
    restoreState s
    return false

/-- Synthesize a present read from exact local reads and the authored
constructor tree. The returned equality is built from checked sequencing
and application laws. An unavailable child stops this derivation. -/
private partial def evaluateFromExactReads (known : Array Expr) (input : Expr) (fuel : Nat := 32) :
    MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  for proof in known do
    let ty ← instantiateMVars (← inferType proof)
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isAppOfArity ``Option.some 2 && (← withNewMCtxDepth <| isDefEq lhs input) then
        return some (rhs, proof)
  if input.isAppOfArity ``Option.some 2 then return some (input, ← mkEqRefl input)
  unless input.isAppOfArity ``evalTerm 4 do return none
  let evalArgs := input.getAppArgs
  let valueType := evalArgs[1]!
  let decoder := evalArgs[2]!
  let raw := evalArgs[3]!
  let symSubst := ``Mettapedia.Logic.LP.Subst.applyTerm
  let hasSubstitution := raw.isAppOfArity symSubst 3
  let tree := if hasSubstitution then raw.getAppArgs[2]! else raw
  unless tree.isAppOfArity ``mkApp 3 do return none
  let treeArgs := tree.getAppArgs
  let head := treeArgs[1]!
  let arguments := treeArgs[2]!
  let rec readList (terms : Expr) : MetaM (Option (Expr × Expr)) := do
    let terms ← whnf terms
    if terms.isAppOfArity ``List.nil 1 then
      return some (← mkAppOptM ``List.nil #[some valueType],
        ← mkAppOptM ``sequenceOption_nil #[some valueType])
    unless terms.isAppOfArity ``List.cons 3 do return none
    let children := terms.getAppArgs
    let term ← if hasSubstitution then mkAppM symSubst #[raw.getAppArgs[1]!, children[1]!]
      else pure children[1]!
    let read ← mkAppM ``evalTerm #[decoder, term]
    let some (result, proof) ← evaluateFromExactReads known read (fuel - 1) | return none
    let some (tail, tailProof) ← readList children[2]! | return none
    let values ← mkAppM ``List.cons #[result.getAppArgs[1]!, tail]
    let assembled ← mkAppM ``sequenceOption_cons_evidence #[proof, tailProof]
    return some (values, assembled)
  let some (values, reads) ← readList arguments | return none
  let result ← withTransparency .all <| whnf (mkApp2 decoder head values)
  unless result.isAppOfArity ``Option.some 2 do return none
  let justification ← if hasSubstitution then
    mkAppM ``evalTerm_substituted_application_from_reads #[decoder, raw.getAppArgs[1]!, head, arguments, reads]
  else
    mkAppM ``evalTerm_application_from_reads #[decoder, head, arguments, reads]
  return some (result, justification)

/-- The finite discriminants actually inspected by a residual result view. -/
private def finiteResultReads (goal : MVarId) : MetaM (Array Expr) := goal.withContext do
  let env ← getEnv
  let target ← instantiateMVars (← goal.getType)
  let found ← IO.mkRef (#[] : Array Expr)
  target.forEach fun node => do
    let some fn := node.getAppFn.constName? | return ()
    let some matcher := getMatcherInfoCore? env fn | return ()
    let inputs := node.getAppArgs.extract matcher.getFirstDiscrPos matcher.getFirstAltPos
    let mut reads ← found.get
    for input in inputs do
      let input := if input.isAppOfArity ``Option.some 2 then input.getAppArgs[1]! else input
      if reads.size >= 6 || reads.contains input || input.hasLooseBVars || input.hasExprMVar ||
        (input.getAppFn.constName?.any env.isConstructor) then continue
      try
        let type ← withReducible <| whnf (← inferType input)
        let some tag := type.getAppFn.constName? | continue
        let some (.inductInfo info) := env.find? tag | continue
        if info.isRec || info.numIndices != 0 || info.ctors.isEmpty || info.ctors.length > 3 ||
          !(info.numParams == 0 || tag == ``Option) ||
          !info.ctors.all (fun n => match env.find? n with
            | some (.ctorInfo data) => data.numFields <= 2
            | _ => false) then continue
        reads := reads.push input
      catch _ => pure ()
    found.set reads
  found.get

/-- Replay the given equations along the observed branches. Generalizing a
computed discriminant also transports its occurrences in exact read premises. -/
private partial def closeFiniteResultReads (goal : MVarId)
    (reductions : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (fuel : Nat)
    (budget : IO.Ref Nat) : TacticM Bool := do
  if ← goal.isAssigned then return true
  let original ← getGoals
  let before ← saveState
  setGoals [goal]
  try
    evalTactic (← `(tactic| simp_all (config := { maxSteps := 1200 }) only [$reductions,*]))
  catch _ => restoreState before; setGoals [goal]
  let goals ← getGoals
  if goals.isEmpty then
    setGoals original
    return true
  -- Prefer newly exposed discriminants after simplification, but also try
  -- the original presentation when simplification hides the case cut.
  let normalized ← saveState
  let views := match goals with
    | [current] => if current == goal then #[ (before, goal) ]
      else #[(normalized, current), (before, goal)]
    | _ => #[(before, goal)]
  restoreState before
  if fuel == 0 then return false
  for (state, current) in views do
    restoreState state
    for read in ← finiteResultReads current do
      let remaining ← budget.get
      if remaining == 0 then break
      budget.set (remaining - 1)
      let prior ← saveState
      try
        let cases ← if read.isFVar then current.cases read.fvarId!
          else do
            let relevant ← current.withContext do
              let mut out : Array FVarId := #[]
              for decl in ← getLCtx do
                if decl.type.find? (· == read) |>.isSome then out := out.push decl.fvarId
              return out
            let (_, generalized, next) ← current.withContext do
              current.generalizeHyp #[{ expr := read }] relevant (transparency := .reducible)
            next.cases generalized[0]!
        let mut closed := true
        for branch in cases do
          if !(← closeFiniteResultReads branch.mvarId reductions (fuel - 1) budget) then
            closed := false
            break
        if closed then
          setGoals original
          return true
        restoreState prior
      catch _ => restoreState prior
  restoreState before
  return false

/-- The fallback uses only explicitly provided laws and exact equality reads.
No side-condition proof is retained unless the local goal actually closes. -/
private def closeWithDeclaredReads (cache : TacticCache) (goal : MVarId) : TacticM Bool := do
  let names ← goal.withContext do
    let mut names : Array Name := #[]
    for decl in ← getLCtx do
      let ty ← instantiateMVars decl.type
      if !decl.isImplementationDetail && ty.eq?.isSome then names := names.push decl.userName
    return names
  let lemmas ← (cache.extraLemmas ++ names).mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let original ← getGoals
  let prior ← saveState
  setGoals [goal]
  try
    evalTactic (← `(tactic| simp only [$lemmas,*]))
    if (← getGoals).isEmpty then
      setGoals original
      return true
    restoreState prior
  catch _ => restoreState prior
  for ruleName in cache.extraLemmas do
    let some declared := (← getEnv).find? ruleName | continue
    unless ← goal.withContext (isProp declared.type) do continue
    let saved ← saveState
    try
      let proofs ← withTransparency .all <| goal.apply (← mkConstWithFreshMVarLevels ruleName)
      let mut complete := true
      for premise in proofs do
        if ← premise.isAssigned then continue
        if ← withTransparency .all premise.assumptionCore then continue
        try
          withTransparency .all premise.refl
        catch _ =>
          complete := false
          break
      if complete then return true
      restoreState saved
    catch _ => restoreState saved
  return false

/-- Try to close a Step 4 goal of shape `∃ b, evalTerm evalCon rhs = some (.tag b) ∧ P b`
(or `∃ b, evalTerm evalCon rhs = some b ∧ P b`) by evaluating `rhs`, instantiating `b`, proving
the decoding equation, and closing `P b`. -/
private def tryCloseExistentialStep4 (cache : TacticCache) (step4Hyps : Array Expr) :
    TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if !ty.isAppOf ``Exists then return false
  let s ← saveState
  try
    let exArgs := ty.getAppArgs
    if exArgs.size < 2 then restoreState s; return false
    let bodyLam := exArgs[1]!
    -- Inspect the body `fun b => evalTerm evalCon rhs = some (tag b) ∧ P b`
    let evalRes? ← g.withContext do
      lambdaTelescope bodyLam fun xs body => do
        if xs.size != 1 then return none
        let bVar := xs[0]!
        let bTy ← inferType bVar
        if !body.isAppOfArity ``And 2 then return none
        let leftConj := body.getAppArgs[0]!
        if let some (_, evalLhs, evalRhs) := leftConj.eq? then
          if evalLhs.containsFVar bVar.fvarId! then return none
          let resolved ← match ← evaluateFromExactReads step4Hyps evalLhs with
            | some exact => pure (some exact)
            | none => do
              let ctx ← mkSimpCtxFromCache cache.evalBase step4Hyps
              let (res, _) ← Lean.Meta.simp evalLhs ctx (simprocs := #[cache.simprocs])
              if res.expr.isAppOfArity ``Option.some 2 then pure (some (res.expr, ← res.getProof))
              else pure none
          let some (out, eqPrf) := resolved | return none
          let valExpr := out.getAppArgs[1]!
          -- Match `evalRhs = Option.some pattern` against `Option.some valExpr` to extract `b`!
          if !evalRhs.isAppOfArity ``Option.some 2 then return none
          let patExpr := evalRhs.getAppArgs[1]!
          let inferred ← withNewMCtxDepth do
            let unknown ← mkFreshExprMVar bTy
            let rhs := evalRhs.replaceFVar bVar unknown
            if ← isDefEq rhs out then
              let witness ← instantiateMVars unknown
              if !witness.hasExprMVar then return some witness
            return none
          let witness? : Option Expr ←
            if let some w := inferred then
              pure (some w)
            else if patExpr == bVar then
              pure (some valExpr)
            else if patExpr.isApp && patExpr.getAppArgs.size == 1 && patExpr.getAppArgs[0]! == bVar then
              -- `some (.tag b)` matched against `some (.tag witness)`
              if valExpr.isApp && valExpr.getAppFn == patExpr.getAppFn && valExpr.getAppArgs.size == 1 then
                pure (some valExpr.getAppArgs[0]!)
              else
                pure none
            else if patExpr.isApp && patExpr.getAppArgs.size == 2 &&
                patExpr.getAppArgs[0]! == (mkProj ``Prod 0 bVar) &&
                patExpr.getAppArgs[1]! == (mkProj ``Prod 1 bVar) then
              -- `some (.oThm b.1 b.2)` (e.g. `get-thm` returning `HThm × Ids`)
              if valExpr.isApp && valExpr.getAppFn == patExpr.getAppFn && valExpr.getAppArgs.size == 2 then
                let p ← mkAppM ``Prod.mk #[valExpr.getAppArgs[0]!, valExpr.getAppArgs[1]!]
                pure (some p)
              else
                pure none
            else
              pure none
          match witness? with
          | none => return none
          | some w => return some (bTy, w, eqPrf)
        else
          return none
    match evalRes? with
    | none => restoreState s; return false
    | some (bTy, witness, eqPrf) =>
      let result ← g.withContext do
        let body := bodyLam.beta #[witness]
        unless body.isAppOfArity ``And 2 do return none
        let fields := body.getAppArgs
        unless ← isDefEq (← inferType eqPrf) fields[0]! do return none
        let prop ← mkFreshExprSyntheticOpaqueMVar fields[1]!
        unless (← closeSimpleSubgoal cache step4Hyps prop.mvarId! 2) ||
            (← closeWithDeclaredReads cache prop.mvarId!) do return none
        let proof ← mkAppM ``And.intro #[eqPrf, prop]
        let proof ← mkAppOptM ``Exists.intro #[some bTy, some bodyLam, some witness, some proof]
        unless ← isDefEq (← inferType proof) (← g.getType) do return none
        return some proof
      match result with
      | none => restoreState s; return false
      | some proof => g.assign proof; setGoals []; return true
  catch _ =>
    restoreState s
    return false

/-- Recover a successful sequence from its list of exact local read proofs, in
argument order. Missing reads fall back to the ordinary simplifier. -/
private partial def sequenceFromReadProofs (seqExpr : Expr) (available : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  unless seqExpr.isAppOfArity ``sequenceOption 2 do return none
  let args := seqExpr.getAppArgs
  let α := args[0]!
  let rec walk (items : Expr) : MetaM (Option (Expr × Expr)) := do
    let items ← whnf items
    if items.isAppOfArity ``List.nil 1 then
      let values ← mkAppOptM ``List.nil #[some α]
      let proof ← mkAppOptM ``sequenceOption_nil #[some α]
      return some (values, proof)
    unless items.isAppOfArity ``List.cons 3 do return none
    let nodes := items.getAppArgs
    let some (rhs, proof) ← evaluateFromExactReads available nodes[1]! | return none
    let some (tail, tailProof) ← walk nodes[2]! | return none
    let value := rhs.getAppArgs[1]!
    let values ← mkAppM ``List.cons #[value, tail]
    let check ← mkAppM ``sequenceOption_cons_evidence #[proof, tailProof]
    return some (values, check)
  walk args[1]!

/-- Resolve parameters determined by a premise's concrete argument vector.
Every proof input must be an equality closed by reflexivity. A parameter not
fixed by these equalities prevents this specialization. -/
private def specializeReflexivePremises (proof : Expr) : MetaM (Option Expr) :=
  withNewMCtxDepth do
    let (args, _, _) ← forallMetaTelescopeReducing (← inferType proof)
    if args.isEmpty then return none
    let mut justified := false
    for arg in args do
      let argType ← whnf (← inferType arg)
      if ← isProp argType then
        let some (_, lhs, rhs) := argType.eq? | return none
        unless ← isDefEq lhs rhs do return none
        arg.mvarId!.assign (← mkEqRefl (← instantiateMVars lhs))
        justified := true
    let application ← instantiateMVars (mkAppN proof args)
    if !justified || application.hasExprMVar then return none
    return some application

/-- Use the authored decoder equations on the finite projections obtained
by constructor inversion, before consuming them at the next premise. -/
private def normalizeProjectedReads (θFv : FVarId) (cache : TacticCache) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let declared ← cache.extraLemmas.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let projections ← (← getMainGoal).withContext do
    let mut names : Array Name := #[]
    for decl in ← getLCtx do
      if let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? then
        if !decl.isImplementationDetail && rhs.isAppOf ``Option.some && !lhs.isAppOf ``evalTerm then
          names := names.push decl.userName
    return names
  for n in projections do
    if (← getGoals).isEmpty then return
    let h := mkIdent n
    let saved ← saveState
    try evalTactic (← `(tactic| simp only [$declared,*] at $h:ident))
    catch _ => restoreState saved
  substSimpleEqs θFv
  if (← getGoals).isEmpty then return

/-- Run `discharge_row_sound` on a single `RowSound evalCon HeadSound Rel r` goal using a cached
`TacticCache`. -/
private def dischargeRowSoundCached (cache : TacticCache) : TacticM Unit := do
  let g ← getMainGoal
  let target ← g.withContext do instantiateMVars (← g.getType)
  if !target.isAppOfArity ``RowSound 6 then
    throwError "discharge_row_sound: expected goal `RowSound ...`, got {target}"
  let rArgs := target.getAppArgs
  let ruleExpr := rArgs[5]!
  let wrapStep (stepName : String) (act : TacticM Unit) : TacticM Unit :=
    try act catch e =>
      throwError "discharge_row_sound ({ruleExpr}) failed at {stepName}: {e.toMessageData}"

  -- Step 0: reduce ONLY the `ModuleRule` argument while preserving `mkApp`
  let (rReduced, calls) ← g.withContext <| reduceModuleRule ruleExpr
  let newTarget := mkAppN target.getAppFn (rArgs.set! 5 rReduced)
  let g ← g.replaceTargetDefEq newTarget
  replaceMainGoal [g]

  -- Step 1: `intro θ hcalls hqueries`, unpack `CallSound` on LHS
  let (fvars, g) ← g.introN 3 [`θ, `hcalls, `hqueries]
  let θFv := fvars[0]!
  let hcallsFv := fvars[1]!
  replaceMainGoal [g]
  wrapStep "step1-lhs-callsound" do
    try evalTactic (← `(tactic| rw [callSound_applyTerm_mkApp_iff]))
    catch _ => simpTargetCached cache.callSoundBase cache.simprocs #[]
  if (← getGoals).isEmpty then return

  let (_, g) ← (← getMainGoal).introN 2 [`vs, `hseq]
  replaceMainGoal [g]

  -- Unfold `HeadSound` at the concrete LHS head string via direct `whnf` (zero `getEqnsFor?`!)
  wrapStep "step1-headsound" do
    let g ← getMainGoal
    let ty' ← g.withContext do whnf (← g.getType)
    let g ← g.replaceTargetDefEq ty'
    replaceMainGoal [g]
  if (← getGoals).isEmpty then return

  let (_, g) ← (← getMainGoal).intros
  replaceMainGoal [g]
  wrapStep "step1-subst" <| substSimpleEqs θFv
  if (← getGoals).isEmpty then return

  -- Expose only the authored argument list before the general inversion.
  if let some sequence ← (← getMainGoal).withContext findSeqHyp then
    let localDecl ← (← getMainGoal).withContext <| sequence.getDecl
    let ident := mkIdent localDecl.userName
    let old ← saveState
    try
      evalTactic (← `(tactic| simp only [List.map_cons, List.map_nil, List.ofFn_succ,
        List.ofFn_zero, List.get_cons_zero, List.get_cons_succ, applyTerm_mkApp,
        evalTerm_mkApp_nil, evalTerm_applyTerm_mkApp_nil, sequenceOption_cons_eq_some_cons,
        sequenceOption_nil_eq_some, Option.some.injEq, List.cons.injEq, and_true, true_and] at $ident:ident))
    catch _ => restoreState old
    unless (← getGoals).isEmpty do
      let some d ← (← getMainGoal).withContext do pure ((← getLCtx).findFromUserName? localDecl.userName)
        | pure ()
      destructHyp d.fvarId
  if (← getGoals).isEmpty then return

  -- Step 2: Dynamically locate `sequenceOption ... = some [...]`, unpack, and invert compound LHS patterns
  if let some seqFv ← (← getMainGoal).withContext findSeqHyp then
    let seqFv'? ← try simpHypCached cache.hypBase cache.simprocs #[] seqFv catch e =>
      throwError "discharge_row_sound ({ruleExpr}) failed at step2-seq: {e.toMessageData}"
    if (← getGoals).isEmpty then return
    if let some fv' := seqFv'? then
      destructHyp fv'
      if (← getGoals).isEmpty then return
    substSimpleEqs θFv
    if (← getGoals).isEmpty then return

  wrapStep "step2-invert" <| invertCompoundHyps θFv cache
  normalizeProjectedReads θFv cache
  if (← getGoals).isEmpty then return
  wrapStep "step2-merge" <| mergeDuplicateEvalHyps θFv cache
  if (← getGoals).isEmpty then return

  -- Step 3: Walk every `.call src tgt` premise in order
  let premsExpr := rReduced.getAppArgs[2]!
  for (idx, premExpr, src, tgt) in calls do
    if (← getGoals).isEmpty then return
    wrapStep s!"step3-prem-{idx}" do
      let g ← getMainGoal
      let (hpremFv, g) ← g.withContext do
        let memPrf ← mkListMemProof idx premExpr premsExpr
        let hcallApp := mkApp3 (mkFVar hcallsFv) src tgt memPrf
        let hcallTy ← inferType hcallApp
        let g' ← g.assert (Name.mkSimple s!"hprem_{idx}") hcallTy hcallApp
        g'.intro1
      replaceMainGoal [g]

      let decl ← g.withContext <| hpremFv.getDecl
      let hyp := mkIdent decl.userName
      let previous ← saveState
      try
        evalTactic (← `(tactic| rw [callSound_applyTerm_mkApp_iff] at $hyp:ident))
        unless (← getGoals).isEmpty do
          evalTactic (← `(tactic| try simp only [List.map_cons, List.map_nil,
            applyTerm_mkApp, evalTerm_mkApp_nil, evalTerm_applyTerm_mkApp_nil] at $hyp:ident))
      catch _ => restoreState previous
      if (← getGoals).isEmpty then return
      let hpremFv ← (← getMainGoal).withContext do
        return (((← getLCtx).findFromUserName? decl.userName).map fun d => d.fvarId).getD hpremFv
      let hpremFv'? ← simpHypCached cache.callSoundBase cache.simprocs #[] hpremFv
      if (← getGoals).isEmpty then return
      let some hpremFv := hpremFv'? | return

      let g ← getMainGoal
      let specialized? ← g.withContext do
        let ty ← whnf (← instantiateMVars (← hpremFv.getType))

        match ty with
        | .forallE _ _ (.forallE _ eqTy _ _) _ =>
          if let some (_, seqExpr, _) := eqTy.eq? then
            let evalHyps ← getEvalTermEqHyps cache.evalConName

            let witness ← match ← sequenceFromReadProofs seqExpr evalHyps with
              | some checked => pure (some checked)
              | none => do
                let ctx ← mkSimpCtxFromCache cache.evalBase evalHyps
                let (res, _) ← Lean.Meta.simp seqExpr ctx (simprocs := #[cache.simprocs])
                if res.expr.isAppOfArity ``Option.some 2 then
                  pure (some (res.expr.getAppArgs[1]!, ← res.getProof))
                else
                  pure none

            let some (valList, eqPrf) := witness | return none
            let spec := mkApp2 (mkFVar hpremFv) valList eqPrf
            let specPrf := (← specializeReflexivePremises spec).getD spec
            let specTy ← whnf (← inferType specPrf)
            return some (specTy, specPrf)
          else
            return none
        | _ => return none

      match specialized? with
      | some (specTy, specPrf) =>
        let beforeFvs ← g.withContext do
          return (← getLCtx).foldl (init := #[]) fun acc d => acc.push d.fvarId
        let (specFv, g) ← g.withContext do
          let g' ← g.assert (Name.mkSimple s!"hres_{idx}") specTy specPrf
          g'.intro1
        let g ← try g.clear hpremFv catch _ => pure g
        replaceMainGoal [g]
        let specFv'? ← simpHypCached cache.premBase cache.simprocs #[] specFv
        if (← getGoals).isEmpty then return
        if let some fv' := specFv'? then
          destructHyp fv'
          if (← getGoals).isEmpty then return
        substSimpleEqs θFv
        if (← getGoals).isEmpty then return
        invertCompoundHyps θFv cache
        normalizeProjectedReads θFv cache
        if (← getGoals).isEmpty then return
        mergeDuplicateEvalHyps θFv cache
        if (← getGoals).isEmpty then return
        -- If `tgt` was compound (e.g. `vs-ok`, `o-thm`), re-simplify newly unpacked non-eval `Prop` hyps
        if tgt.isAppOf ``mkApp then
          let newPropFvs ← (← getMainGoal).withContext do
            let mut out : Array FVarId := #[]
            for decl in ← getLCtx do
              if decl.isImplementationDetail || beforeFvs.contains decl.fvarId then continue
              let dty ← instantiateMVars decl.type
              if ← isProp dty then
                let isEval := match dty.eq? with
                  | some (_, lhs, _) => lhs.isAppOf ``evalTerm
                  | none => false
                if !isEval then out := out.push decl.fvarId
            return out
          for pfv in newPropFvs do
            if (← getGoals).isEmpty then return
            let existsCur ← (← getMainGoal).withContext do return (← getLCtx).contains pfv
            if existsCur then
              let pfv'? ← simpHypCached cache.premBase cache.simprocs #[] pfv
              if (← getGoals).isEmpty then return
              if let some fv' := pfv'? then
                destructHyp fv'
                if (← getGoals).isEmpty then return
          substSimpleEqs θFv
          if (← getGoals).isEmpty then return
          mergeDuplicateEvalHyps θFv cache
      | none =>
        -- Fallback if `src` did not evaluate cleanly
        let evalHyps ← (← getMainGoal).withContext <| getEvalTermEqHyps cache.evalConName
        let fv'? ← simpHypCached cache.evalBase cache.simprocs evalHyps hpremFv
        if (← getGoals).isEmpty then return
        if let some fv' := fv'? then
          destructHyp fv'
          if (← getGoals).isEmpty then return
        substSimpleEqs θFv
        if (← getGoals).isEmpty then return
        invertCompoundHyps θFv cache
        normalizeProjectedReads θFv cache
        if (← getGoals).isEmpty then return
        mergeDuplicateEvalHyps θFv cache

  -- Step 4: Evaluate RHS and close (handles both total-function and existential/relational goals!)
  if (← getGoals).isEmpty then return
  wrapStep "step4-rhs" do
    let old ← saveState
    try evalTactic (← `(tactic| simp only [evalTerm_applyTerm_mkApp_nil, evalTerm_mkApp_nil]))
    catch _ => restoreState old
    if (← getGoals).isEmpty then return
    normalizeProjectedReads θFv cache
    if (← getGoals).isEmpty then return
    let isEquality ← (← getMainGoal).withContext do pure (← (← getMainGoal).getType).eq?.isSome
    if isEquality then
      let saved ← saveState
      try evalTactic (← `(tactic| simp only [applyTerm_mkApp, List.map_cons, List.map_nil,
        evalTerm_mkApp, sequenceOption_nil]))
      catch _ => restoreState saved
    if (← getGoals).isEmpty then return
    let step4Hyps ← (← getMainGoal).withContext <| getStep4EqHyps cache.evalConName
    if ← tryCloseExistentialStep4 cache step4Hyps then
      return
    if (← getGoals).isEmpty then return
    simpTargetCached cache.evalBase cache.simprocs step4Hyps
    if (← getGoals).isEmpty then return
    let g ← getMainGoal
    if ← closeSimpleSubgoal cache step4Hyps g 2 then
      setGoals []
      return
    let base ← saveState
    try
      evalTactic (← `(tactic| exact joinPresentWitness _ _))
      if (← getGoals).isEmpty then return
      restoreState base
    catch _ => restoreState base
    if isEquality then
      let unchanged ← saveState
      let lemmas ← cache.extraLemmas.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
      try
        evalTactic (← `(tactic| simp only [$lemmas,*]))
        if (← getGoals).isEmpty then return
        restoreState unchanged
      catch _ => restoreState unchanged
      try
        evalTactic (← `(tactic| (split <;> simp only [$lemmas,*]) <;> rfl))
        unless (← getGoals).isEmpty do restoreState unchanged
      catch _ => restoreState unchanged
    if !(← getGoals).isEmpty then
      let g ← getMainGoal
      if !(← finiteResultReads g).isEmpty then
        let reductions ← (hypSimpLemmas ++ cache.extraLemmas).mapM fun n =>
          `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
        let budget ← IO.mkRef 24
        if ← closeFiniteResultReads g reductions 3 budget then
          setGoals []
          return
  if (← getGoals).isEmpty then return
  throwError "discharge_row_sound ({ruleExpr}): goal remains open after premise walk:\n{← getMainGoal}"

/-- Run `discharge_row_sound` on a single `RowSound evalCon HeadSound Rel r` goal. -/
def dischargeRowSoundCore (evalConName headSoundName : Name)
    (extraLemmas : Array Name) : TacticM Unit := do
  let cache ← (← getMainGoal).withContext <| buildTacticCache evalConName headSoundName extraLemmas
  dischargeRowSoundCached cache

/-- `discharge_row_sound evalCon HeadSound with [lemma1, lemma2, ...]` closes a single
`RowSound evalCon HeadSound Rel (rowRule rows ⟨k, hk⟩)` goal automatically. -/
syntax "discharge_row_sound" ident ident ("with" "[" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| discharge_row_sound $ec:ident $hs:ident $[with [$ls:ident,*]]?) => do
    let ecName ← resolveGlobalConstNoOverload ec
    let hsName ← resolveGlobalConstNoOverload hs
    let mut extras : Array Name := #[]
    if let some larr := ls then
      for id in larr.getElems do
        extras := extras.push (← resolveGlobalConstNoOverload id)
    dischargeRowSoundCore ecName hsName extras

/-- `discharge_rows_sound evalCon HeadSound with [lemma1, ...]` discharges a batched goal
`∀ i ∈ [i₀, i₁, …], RowSound evalCon HeadSound Rel (rowRule rows i)` using a single shared
`SimpTheorems` cache across all rows in the batch. Any row that cannot be closed automatically
fails loudly with the exact row index and remaining goal. -/
syntax "discharge_rows_sound" ident ident ("with" "[" ident,* "]")? : tactic

private partial def dischargeRowsLoop (cache : TacticCache) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let target ← g.withContext do instantiateMVars (← g.getType)
  if target.isForall then
    try
      evalTactic (← `(tactic| exact List.forall_mem_nil _))
      return
    catch _ =>
      try
        evalTactic (← `(tactic| rw [List.forall_mem_cons]; constructor))
      catch _ =>
        dischargeRowSoundCached cache
        return
      let gs ← getGoals
      match gs with
      | gHead :: gTail =>
        setGoals [gHead]
        dischargeRowSoundCached cache
        setGoals gTail
        dischargeRowsLoop cache
      | [] => return
  else
    dischargeRowSoundCached cache

elab_rules : tactic
  | `(tactic| discharge_rows_sound $ec:ident $hs:ident $[with [$ls:ident,*]]?) => do
    let ecName ← resolveGlobalConstNoOverload ec
    let hsName ← resolveGlobalConstNoOverload hs
    let mut extras : Array Name := #[]
    if let some larr := ls then
      for id in larr.getElems do
        extras := extras.push (← resolveGlobalConstNoOverload id)
    let cache ← (← getMainGoal).withContext <| buildTacticCache ecName hsName extras
    dischargeRowsLoop cache

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

end
