module

public import Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding

/-!
# Linear-Time Array-Backed MMB Machine Verifier (`FastVerify`)

Provides an `Array`-backed implementation of the MMB proof machine (`verifyFast`)
whose expression store, proof heap, unifier heap, and declared table prefixes use
O(1) `.push` and O(1) indexing instead of `List` append (`++ [x]`) and linear indexing.

## Main results
* `verifyFast_eq_verify`: exact Boolean equivalence `verifyFast tables stmts = verify tables stmts`.
* `verifyExportFast_eq_verifyExport`: exact equivalence with `ProofEncoding.verifyExport`.
* `readExportFast?_eq_readExport?`: exact equivalence with `ProofEncoding.readExport?`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.FastVerify

open Mettapedia.Languages.MM0.Kernel (SortInfo Theory TheoremDecl)

private theorem getElem?_toList_take {α : Type} (a : Array α) (lim i : Nat) :
    (if i < lim then a[i]? else none) = (a.toList.take lim)[i]? := by
  simp [List.getElem?_take]

private theorem option_map_bind_eq {α β γ δ : Type}
    (x : Option α) (y : Option γ) (f : α → γ)
    (g₁ : α → Option β) (g₂ : γ → Option δ) (h : β → δ)
    (hxy : x.map f = y)
    (hg : ∀ a, (g₁ a).map h = g₂ (f a)) :
    (x >>= g₁).map h = (y >>= g₂) := by
  cases x with
  | none => cases hxy; rfl
  | some a => cases hxy; exact hg a

private theorem option_map_bind_id_eq {α β δ : Type}
    (x y : Option α) (g₁ : α → Option β) (g₂ : α → Option δ) (h : β → δ)
    (hxy : x = y)
    (hg : ∀ a, (g₁ a).map h = g₂ a) :
    (x >>= g₁).map h = (y >>= g₂) := by
  subst hxy; cases x with
  | none => rfl
  | some a => exact hg a

/-- Array-backed view of declared table prefixes `(take sortLim, take termLim, take thmLim)`. -/
structure FastTables where
  sorts : Array SortInfo
  terms : Array TermEntry
  thms : Array ThmEntry
  sortLim : Nat
  termLim : Nat
  thmLim : Nat

def FastTables.toTables (ft : FastTables) : Tables :=
  ⟨ft.sorts.toList.take ft.sortLim, ft.terms.toList.take ft.termLim, ft.thms.toList.take ft.thmLim⟩

def FastTables.getSort? (ft : FastTables) (i : Nat) : Option SortInfo :=
  if i < ft.sortLim then ft.sorts[i]? else none

def FastTables.getTerm? (ft : FastTables) (i : Nat) : Option TermEntry :=
  if i < ft.termLim then ft.terms[i]? else none

def FastTables.getThm? (ft : FastTables) (i : Nat) : Option ThmEntry :=
  if i < ft.thmLim then ft.thms[i]? else none

theorem FastTables.getSort?_eq (ft : FastTables) (i : Nat) :
    ft.getSort? i = ft.toTables.sorts[i]? :=
  getElem?_toList_take ft.sorts ft.sortLim i

theorem FastTables.getTerm?_eq (ft : FastTables) (i : Nat) :
    ft.getTerm? i = ft.toTables.terms[i]? :=
  getElem?_toList_take ft.terms ft.termLim i

theorem FastTables.getThm?_eq (ft : FastTables) (i : Nat) :
    ft.getThm? i = ft.toTables.thms[i]? :=
  getElem?_toList_take ft.thms ft.thmLim i

/-- Array-backed MMB proof machine state. -/
structure FastState where
  store : Array Alloc
  stack : List Elem
  heap : Array Elem
  hyps : List Nat
  nextBound : Nat
  varCount : Nat

def FastState.toState (s : FastState) : State :=
  ⟨s.store.toList, s.stack, s.heap.toList, s.hyps, s.nextBound, s.varCount⟩

namespace FastState

def typeOf (s : FastState) (e : Nat) : Option ExprType :=
  (s.store[e]?).map (·.type)

theorem typeOf_eq (s : FastState) (e : Nat) :
    s.typeOf e = s.toState.typeOf e := by
  simp [typeOf, State.typeOf, toState]

def alloc : FastState → Alloc → FastState × Nat
  | ⟨store, stack, heap, hyps, nextBound, varCount⟩, a =>
      let idx := store.size
      (⟨store.push a, stack, heap, hyps, nextBound, varCount⟩, idx)

def mapTypeOf (store : Array Alloc) : List Nat → Option (List ExprType)
  | [] => some []
  | idx :: rest => do
      let a ← store[idx]?
      let ts ← mapTypeOf store rest
      pure (a.type :: ts)

theorem mapTypeOf_eq (s : FastState) (args : List Nat) :
    mapTypeOf s.store args = args.mapM s.toState.typeOf := by
  induction args with
  | nil => rfl
  | cons idx rest ih =>
      simp only [mapTypeOf, List.mapM_cons, State.typeOf, FastState.toState, Array.getElem?_toList]
      cases s.store[idx]? with
      | none => rfl
      | some a =>
          simp only [Option.map_some, Option.pure_def]
          rw [ih]
          cases rest.mapM (fun e => (s.store.toList[e]?).map (·.type)) <;> rfl

def push (s : FastState) (elem : Elem) : FastState :=
  { s with stack := elem :: s.stack }

def pop (s : FastState) : Option (Elem × FastState) :=
  match s.stack with
  | [] => none
  | elem :: rest => some (elem, { s with stack := rest })

theorem pop_eq (s : FastState) :
    s.pop.map (fun (el, s') => (el, s'.toState)) = s.toState.pop := by
  cases hs : s.stack <;> simp [pop, State.pop, toState, hs]

def popExpr (s : FastState) : Option (Nat × FastState) := do
  let (elem, s) ← s.pop
  match elem with
  | .expr e => some (e, s)
  | _ => none

theorem popExpr_eq (s : FastState) :
    s.popExpr.map (fun (e, s') => (e, s'.toState)) = s.toState.popExpr := by
  cases hs : s.stack with
  | nil => simp [popExpr, State.popExpr, pop, State.pop, toState, hs]
  | cons el rest =>
      cases el <;> simp [popExpr, State.popExpr, pop, State.pop, toState, hs]

def popExprs (s : FastState) : Nat → Option (List Nat × FastState)
  | 0 => some ([], s)
  | count + 1 => do
      let (last, s) ← s.popExpr
      let (earlier, s) ← s.popExprs count
      pure (earlier ++ [last], s)

theorem popExprs_eq (s : FastState) (count : Nat) :
    (s.popExprs count).map (fun (es, s') => (es, s'.toState)) = s.toState.popExprs count := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
      simp only [popExprs, State.popExprs]
      refine option_map_bind_eq _ _ (fun p => (p.1, p.2.toState)) _ _ _ (popExpr_eq s) ?_
      intro ⟨last, s1⟩
      refine option_map_bind_eq _ _ (fun p => (p.1, p.2.toState)) _ _ _ (ih s1) ?_
      intro ⟨earlier, s2⟩; rfl

def forTermProof : FastState → Nat → FastState
  | ⟨store, stack, heap, hyps, nextBound, _⟩, arguments =>
      ⟨store.pop, stack, heap.pop, hyps, nextBound, arguments⟩

theorem forTermProof_eq (loaded : FastState) (arguments : Nat) :
    (loaded.forTermProof arguments).toState = loaded.toState.forTermProof arguments := by
  cases loaded
  simp [forTermProof, State.forTermProof, toState]

end FastState

/-- Array-backed unification state. -/
structure FastUnifier where
  stack : List Nat
  heap : Array (Nat × Bool)
  main : List Elem
  hyps : List Nat

def FastUnifier.toUnifier (u : FastUnifier) : Unifier :=
  ⟨u.stack, u.heap.toList, u.main, u.hyps⟩

def unifyTermFast (store : Array Alloc) : FastUnifier → Nat → Bool → Option FastUnifier
  | ⟨e :: rest, heap, main, hyps⟩, t, save => do
      let alloc ← store[e]?
      match alloc.node with
      | .app head args =>
          if head = t then
            let heap' := if save then heap.push (e, true) else heap
            some ⟨args ++ rest, heap', main, hyps⟩
          else none
      | .var _ => none
  | ⟨[], _, _, _⟩, _, _ => none

theorem unifyTermFast_eq (store : Array Alloc) (u : FastUnifier) (t : Nat) (save : Bool) :
    (unifyTermFast store u t save).map FastUnifier.toUnifier =
      unifyTerm store.toList u.toUnifier t save := by
  rcases u with ⟨stack, heap, main, hyps⟩
  cases stack with
  | nil => simp [unifyTermFast, unifyTerm, FastUnifier.toUnifier]
  | cons e rest =>
      simp only [unifyTermFast, unifyTerm, FastUnifier.toUnifier]
      refine option_map_bind_id_eq _ _ _ _ _ (by simp) ?_
      intro alloc
      cases alloc.node with
      | var _ => rfl
      | app head args =>
          by_cases h : head = t <;> cases save <;> simp [h, FastUnifier.toUnifier]

def unifyStepFast (store : Array Alloc) (mode : UMode) (u : FastUnifier) :
    UnifyCmd → Option FastUnifier
  | .ref index => do
      let (entry, _) ← u.heap[index]?
      match u.stack with
      | e :: rest => if e = entry then some { u with stack := rest } else none
      | [] => none
  | .term t => unifyTermFast store u t false
  | .termSave t => unifyTermFast store u t true
  | .dummy sort => do
      if mode ≠ .definition then none else
      match u.stack with
      | e :: rest => do
          let alloc ← store[e]?
          match alloc.node with
          | .var _ =>
              if alloc.type.bound ∧ alloc.type.sort = sort ∧
                  u.heap.all (fun (entry, saved) => saved ||
                    ((store[entry]?).map (fun a => decide (Disjoint a.type.deps alloc.type.deps))).getD false) then
                some { u with stack := rest, heap := u.heap.push (e, false) }
              else none
          | .app _ _ => none
      | [] => none
  | .hyp =>
      match mode with
      | .apply =>
          match u.main with
          | .proof e :: rest => some { u with stack := e :: u.stack, main := rest }
          | _ => none
      | .statement =>
          if u.stack = [] then
            match u.hyps with
            | e :: rest => some { u with stack := [e], hyps := rest }
            | [] => none
          else none
      | .definition => none

theorem unifyStepFast_eq (store : Array Alloc) (mode : UMode) (u : FastUnifier) (cmd : UnifyCmd) :
    (unifyStepFast store mode u cmd).map FastUnifier.toUnifier =
      unifyStep store.toList mode u.toUnifier cmd := by
  cases cmd with
  | ref index =>
      simp only [unifyStepFast, unifyStep, FastUnifier.toUnifier]
      refine option_map_bind_id_eq _ _ _ _ _ (by simp) ?_
      intro ⟨entry, saved⟩
      cases u.stack with
      | nil => rfl
      | cons e rest => by_cases h : e = entry <;> simp [h, FastUnifier.toUnifier]
  | term t => exact unifyTermFast_eq store u t false
  | termSave t => exact unifyTermFast_eq store u t true
  | dummy sort =>
      simp only [unifyStepFast, unifyStep, FastUnifier.toUnifier]
      by_cases hm : mode ≠ .definition
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        cases u.stack with
        | nil => rfl
        | cons e rest =>
            refine option_map_bind_id_eq _ _ _ _ _ (by simp) ?_
            intro alloc
            cases alloc.node with
            | app _ _ => rfl
            | var _ =>
                have hall :
                    u.heap.all (fun p => p.2 || ((store[p.1]?).map (fun a => decide (Disjoint a.type.deps alloc.type.deps))).getD false) =
                    u.heap.toList.all (fun p => p.2 || ((store.toList[p.1]?).map (fun a => decide (Disjoint a.type.deps alloc.type.deps))).getD false) := by
                  rw [← Array.all_toList]; congr 1; funext p; simp
                rw [hall]
                simp [FastUnifier.toUnifier]
  | hyp =>
      cases mode <;> simp only [unifyStepFast, unifyStep, FastUnifier.toUnifier]
      · rfl
      · cases u.main with
        | nil => rfl
        | cons el rest => cases el <;> rfl
      · by_cases hs : u.stack = []
        · simp only [hs, ↓reduceIte]
          cases u.hyps <;> rfl
        · simp [hs]

def unifyRunFast (store : Array Alloc) (mode : UMode) :
    FastUnifier → List UnifyCmd → Option FastUnifier
  | u, [] => if u.stack = [] ∧ (mode ≠ .statement ∨ u.hyps = []) then some u else none
  | u, cmd :: cmds => do
      let u ← unifyStepFast store mode u cmd
      unifyRunFast store mode u cmds

theorem unifyRunFast_eq (store : Array Alloc) (mode : UMode) (u : FastUnifier) (cmds : List UnifyCmd) :
    (unifyRunFast store mode u cmds).map FastUnifier.toUnifier =
      unifyRun store.toList mode u.toUnifier cmds := by
  induction cmds generalizing u with
  | nil =>
      simp only [unifyRunFast, unifyRun, FastUnifier.toUnifier]
      by_cases h : u.stack = [] ∧ (mode ≠ .statement ∨ u.hyps = []) <;> simp [h, FastUnifier.toUnifier]
  | cons cmd cmds ih =>
      simp only [unifyRunFast, unifyRun]
      exact option_map_bind_eq _ _ FastUnifier.toUnifier _ _ _ (unifyStepFast_eq store mode u cmd) ih

def stepTermFast (ft : FastTables) (mode : Mode) (state : FastState) (t : Nat) (save : Bool) :
    Option FastState := do
  let entry ← ft.getTerm? t
  let (args, state) ← state.popExprs entry.args.length
  let ⟨store, stack, heap, hyps, nextBound, varCount⟩ := state
  let types ← FastState.mapTypeOf store args
  if (types.zip entry.args).all (fun (source, target) => source.fits target) then
    let type : ExprType := ⟨entry.sort, false, appDeps mode entry.args entry.ret types⟩
    let e := store.size
    let store' := store.push ⟨.app t args, type⟩
    let heap' := if save then heap.push (.expr e) else heap
    pure ⟨store', .expr e :: stack, heap', hyps, nextBound, varCount⟩
  else none

theorem stepTermFast_eq (ft : FastTables) (mode : Mode) (state : FastState) (t : Nat) (save : Bool) :
    (stepTermFast ft mode state t save).map FastState.toState =
      stepTerm ft.toTables mode state.toState t save := by
  simp only [stepTermFast, stepTerm]
  refine option_map_bind_id_eq _ _ _ _ _ (by simp [FastTables.getTerm?_eq]) ?_
  intro entry
  refine option_map_bind_eq _ _ (fun p => (p.1, p.2.toState)) _ _ _
    (FastState.popExprs_eq state entry.args.length) ?_
  intro ⟨args, s1⟩
  rcases s1 with ⟨store, stack, heap, hyps, nextBound, varCount⟩
  refine option_map_bind_id_eq _ _ _ _ _
    (FastState.mapTypeOf_eq ⟨store, stack, heap, hyps, nextBound, varCount⟩ args) ?_
  intro types
  by_cases hfit : (types.zip entry.args).all (fun (source, target) => source.fits target)
  · cases save <;> simp [hfit, State.alloc, State.push, FastState.toState]
  · simp [hfit]

def stepThmFast (ft : FastTables) (state : FastState) (T : Nat) (save : Bool) : Option FastState := do
  let entry ← ft.getThm? T
  let (e, state) ← state.popExpr
  let (args, state) ← state.popExprs entry.args.length
  let ⟨store, stack, heap, hyps, nextBound, varCount⟩ := state
  let types ← FastState.mapTypeOf store args
  if (types.zip entry.args).all (fun (source, target) => source.fits target) &&
      thmArgsDisjoint entry.args types then
    let u ← unifyRunFast store .apply
      ⟨[e], (args.map (·, false)).toArray, stack, hyps⟩ entry.unify
    let heap' := if save then heap.push (.proof e) else heap
    pure ⟨store, .proof e :: u.main, heap', hyps, nextBound, varCount⟩
  else none

theorem stepThmFast_eq (ft : FastTables) (state : FastState) (T : Nat) (save : Bool) :
    (stepThmFast ft state T save).map FastState.toState =
      stepThm ft.toTables state.toState T save := by
  simp only [stepThmFast, stepThm]
  refine option_map_bind_id_eq _ _ _ _ _ (by simp [FastTables.getThm?_eq]) ?_
  intro entry
  refine option_map_bind_eq _ _ (fun p => (p.1, p.2.toState)) _ _ _ (FastState.popExpr_eq state) ?_
  intro ⟨e, s1⟩
  refine option_map_bind_eq _ _ (fun p => (p.1, p.2.toState)) _ _ _
    (FastState.popExprs_eq s1 entry.args.length) ?_
  intro ⟨args, s2⟩
  rcases s2 with ⟨store, stack, heap, hyps, nextBound, varCount⟩
  refine option_map_bind_id_eq _ _ _ _ _
    (FastState.mapTypeOf_eq ⟨store, stack, heap, hyps, nextBound, varCount⟩ args) ?_
  intro types
  by_cases hcond : (types.zip entry.args).all (fun (source, target) => source.fits target) &&
      thmArgsDisjoint entry.args types
  · simp only [hcond, ↓reduceIte]
    have hu := unifyRunFast_eq store .apply
      ⟨[e], (args.map (·, false)).toArray, stack, hyps⟩ entry.unify
    simp only [FastUnifier.toUnifier] at hu
    refine option_map_bind_eq _ _ FastUnifier.toUnifier _ _ _ hu ?_
    intro u'
    cases save <;> simp [FastState.toState, FastUnifier.toUnifier]
  · simp [hcond]

def stepFast (ft : FastTables) (mode : Mode) (state : FastState) : ProofCmd → Option FastState
  | .term t => stepTermFast ft mode state t false
  | .termSave t => stepTermFast ft mode state t true
  | .ref index =>
      match state.heap[index]? with
      | some (.conv left right) =>
          match state.stack with
          | .goal left' right' :: rest =>
              if left' = left ∧ right' = right then some { state with stack := rest } else none
          | _ => none
      | some elem => some (state.push elem)
      | none => none
  | .dummy sort =>
      match ft.getSort? sort with
      | some info =>
          if info.strict = false ∧ info.free = false then
            let ⟨store, stack, heap, hyps, nextBound, varCount⟩ := state
            let e := store.size
            some ⟨store.push ⟨.var varCount, ⟨sort, true, {nextBound}⟩⟩,
              .expr e :: stack, heap.push (.expr e), hyps, nextBound + 1, varCount + 1⟩
          else none
      | none => none
  | .thm T => if mode = .assertion then stepThmFast ft state T false else none
  | .thmSave T => if mode = .assertion then stepThmFast ft state T true else none
  | .hyp =>
      if mode = .assertion then do
        let (e, state) ← state.popExpr
        let ⟨store, stack, heap, hyps, nextBound, varCount⟩ := state
        let type ← (store[e]?).map (·.type)
        let info ← ft.getSort? type.sort
        if info.provable then
          some ⟨store, stack, heap.push (.proof e), e :: hyps, nextBound, varCount⟩
        else none
      else none
  | .conv =>
      match state.stack with
      | .proof right :: .expr left :: rest => some { state with stack := .goal left right :: .proof left :: rest }
      | _ => none
  | .refl =>
      match state.stack with
      | .goal left right :: rest => if left = right then some { state with stack := rest } else none
      | _ => none
  | .symm =>
      match state.stack with
      | .goal left right :: rest => some { state with stack := .goal right left :: rest }
      | _ => none
  | .cong =>
      match state.stack with
      | .goal left right :: rest => do
          let leftAlloc ← state.store[left]?
          let rightAlloc ← state.store[right]?
          match leftAlloc.node, rightAlloc.node with
          | .app t leftArgs, .app t' rightArgs =>
              if t = t' then
                some { state with
                  stack := (leftArgs.zip rightArgs).map (fun (l, r) => Elem.goal l r) ++ rest }
              else none
          | _, _ => none
      | _ => none
  | .unfold =>
      match state.stack with
      | .expr e :: .goal left right :: rest => do
          let leftAlloc ← state.store[left]?
          match leftAlloc.node with
          | .app t args => do
              let entry ← ft.getTerm? t
              let value ← entry.value
              let u ← unifyRunFast state.store .definition
                ⟨[e], (args.map (·, false)).toArray, rest, state.hyps⟩ value
              some { state with stack := .goal e right :: u.main }
          | .var _ => none
      | _ => none
  | .convCut =>
      match state.stack with
      | .goal left right :: rest => some { state with stack := .goal left right :: .conv left right :: rest }
      | _ => none
  | .convSave =>
      let ⟨store, stack, heap, hyps, nextBound, varCount⟩ := state
      match stack with
      | .conv left right :: rest => some ⟨store, rest, heap.push (.conv left right), hyps, nextBound, varCount⟩
      | _ => none
  | .save =>
      let ⟨store, stack, heap, hyps, nextBound, varCount⟩ := state
      match stack with
      | .goal _ _ :: _ => none
      | elem :: _ => some ⟨store, stack, heap.push elem, hyps, nextBound, varCount⟩
      | [] => none

theorem stepFast_eq (ft : FastTables) (mode : Mode) (state : FastState) (cmd : ProofCmd) :
    (stepFast ft mode state cmd).map FastState.toState =
      step ft.toTables mode state.toState cmd := by
  cases cmd with
  | term t => exact stepTermFast_eq ft mode state t false
  | termSave t => exact stepTermFast_eq ft mode state t true
  | ref index =>
      simp only [stepFast, step, FastState.toState, Array.getElem?_toList]
      cases state.heap[index]? with
      | none => rfl
      | some elem =>
          cases elem with
          | conv left right =>
              cases state.stack with
              | nil => rfl
              | cons el rest =>
                  cases el with
                  | goal l' r' => by_cases h : l' = left ∧ r' = right <;> simp [h, FastState.toState]
                  | _ => rfl
          | expr _ | proof _ | goal _ _ => rfl
  | dummy sort =>
      rcases state with ⟨store, stack, heap, hyps, nextBound, varCount⟩
      simp only [stepFast, step, ← FastTables.getSort?_eq]
      cases ft.getSort? sort with
      | none => rfl
      | some info =>
          by_cases h : info.strict = false ∧ info.free = false
          · simp [h, State.alloc, FastState.toState]
          · simp [h]
  | thm T =>
      by_cases hm : mode = .assertion
      · simp only [stepFast, step, hm, ↓reduceIte]; exact stepThmFast_eq ft state T false
      · simp [stepFast, step, hm]
  | thmSave T =>
      by_cases hm : mode = .assertion
      · simp only [stepFast, step, hm, ↓reduceIte]; exact stepThmFast_eq ft state T true
      · simp [stepFast, step, hm]
  | hyp =>
      by_cases hm : mode = .assertion
      · simp only [stepFast, step, hm, ↓reduceIte]
        refine option_map_bind_eq _ _ (fun p => (p.1, p.2.toState)) _ _ _ (FastState.popExpr_eq state) ?_
        intro ⟨e, s1⟩
        rcases s1 with ⟨store, stack, heap, hyps, nextBound, varCount⟩
        refine option_map_bind_id_eq _ _ _ _ _ (by simp [State.typeOf, FastState.toState]) ?_
        intro type
        refine option_map_bind_id_eq _ _ _ _ _ (FastTables.getSort?_eq ft type.sort) ?_
        intro info
        cases info.provable <;> simp [FastState.toState]
      · simp [stepFast, step, hm]
  | conv =>
      simp only [stepFast, step, FastState.toState]
      cases state.stack with
      | nil => rfl
      | cons a rest =>
          cases a with
          | proof _ =>
              cases rest with
              | nil => rfl
              | cons b rest' => cases b <;> rfl
          | _ => rfl
  | refl =>
      simp only [stepFast, step, FastState.toState]
      cases state.stack with
      | nil => rfl
      | cons a rest =>
          cases a with
          | goal l r => by_cases h : l = r <;> simp [h, FastState.toState]
          | _ => rfl
  | symm =>
      simp only [stepFast, step, FastState.toState]
      cases state.stack with
      | nil => rfl
      | cons a rest => cases a <;> rfl
  | cong =>
      simp only [stepFast, step, FastState.toState]
      cases state.stack with
      | nil => rfl
      | cons a rest =>
          cases a with
          | goal left right =>
              refine option_map_bind_id_eq _ _ _ _ _ (by simp) ?_
              intro la
              refine option_map_bind_id_eq _ _ _ _ _ (by simp) ?_
              intro ra
              cases la.node with
              | var _ => rfl
              | app t lArgs =>
                  cases ra.node with
                  | var _ => rfl
                  | app t' rArgs => by_cases h : t = t' <;> simp [h, FastState.toState]
          | _ => rfl
  | unfold =>
      simp only [stepFast, step, FastState.toState]
      cases state.stack with
      | nil => rfl
      | cons a rest =>
          cases a with
          | expr e =>
              cases rest with
              | nil => rfl
              | cons b rest' =>
                  cases b with
                  | goal left right =>
                      refine option_map_bind_id_eq _ _ _ _ _ (by simp) ?_
                      intro la
                      cases la.node with
                      | var _ => rfl
                      | app t args =>
                          refine option_map_bind_id_eq _ _ _ _ _ (FastTables.getTerm?_eq ft t) ?_
                          intro entry
                          refine option_map_bind_id_eq _ _ _ _ _ rfl ?_
                          intro value
                          have hu := unifyRunFast_eq state.store .definition
                            ⟨[e], (args.map (·, false)).toArray, rest', state.hyps⟩ value
                          simp only [FastUnifier.toUnifier] at hu
                          refine option_map_bind_eq _ _ FastUnifier.toUnifier _ _ _ hu ?_
                          intro u'; rfl
                  | _ => rfl
          | _ => rfl
  | convCut =>
      simp only [stepFast, step, FastState.toState]
      cases state.stack with
      | nil => rfl
      | cons a rest => cases a <;> rfl
  | convSave =>
      rcases state with ⟨store, stack, heap, hyps, nextBound, varCount⟩
      simp only [stepFast, step, FastState.toState]
      cases stack with
      | nil => rfl
      | cons a rest => cases a <;> simp [FastState.toState]
  | save =>
      rcases state with ⟨store, stack, heap, hyps, nextBound, varCount⟩
      simp only [stepFast, step, FastState.toState]
      cases stack with
      | nil => rfl
      | cons a rest => cases a <;> simp [FastState.toState]

def runFast (ft : FastTables) (mode : Mode) : FastState → List ProofCmd → Option FastState
  | state, [] => some state
  | state, cmd :: cmds => do
      let state ← stepFast ft mode state cmd
      runFast ft mode state cmds

theorem runFast_eq (ft : FastTables) (mode : Mode) (state : FastState) (cmds : List ProofCmd) :
    (runFast ft mode state cmds).map FastState.toState =
      run ft.toTables mode state.toState cmds := by
  induction cmds generalizing state with
  | nil => rfl
  | cons cmd cmds ih =>
      simp only [runFast, run]
      exact option_map_bind_eq _ _ FastState.toState _ _ _ (stepFast_eq ft mode state cmd) ih

def loadArgStepFast (ft : FastTables) : FastState → ExprType × Nat → Option FastState
  | ⟨store, stack, heap, hyps, nextBound, varCount⟩, (type, position) => do
      let info ← ft.getSort? type.sort
      if type.bound then
        if info.strict = false ∧ type.deps = {nextBound} then
          let e := store.size
          some ⟨store.push ⟨.var position, type⟩, stack, heap.push (.expr e), hyps,
            nextBound + 1, varCount + 1⟩
        else none
      else if type.deps ⊆ Finset.range nextBound then
          let e := store.size
          some ⟨store.push ⟨.var position, type⟩, stack, heap.push (.expr e), hyps,
            nextBound, varCount + 1⟩
        else none

def loadArgsFast (ft : FastTables) (args : List ExprType) : Option FastState :=
  args.zipIdx.foldlM (loadArgStepFast ft) ⟨#[], [], #[], [], 0, 0⟩

theorem loadArgsFast_eq (ft : FastTables) (args : List ExprType) :
    (loadArgsFast ft args).map FastState.toState = loadArgs ft.toTables.sorts args := by
  unfold loadArgsFast loadArgs
  let stepSpec : State → ExprType × Nat → Option State := fun state (type, position) => do
    let info ← ft.toTables.sorts[type.sort]?
    if type.bound then
      if info.strict = false ∧ type.deps = {state.nextBound} then
        let (state, e) := state.alloc ⟨.var position, type⟩
        some { state with
          heap := state.heap ++ [.expr e], nextBound := state.nextBound + 1
          varCount := state.varCount + 1 }
      else none
    else if type.deps ⊆ Finset.range state.nextBound then
        let (state, e) := state.alloc ⟨.var position, type⟩
        some { state with heap := state.heap ++ [.expr e], varCount := state.varCount + 1 }
      else none
  suffices h : ∀ (xs : List (ExprType × Nat)) (init : FastState),
      (xs.foldlM (loadArgStepFast ft) init).map FastState.toState =
        xs.foldlM stepSpec init.toState from
    h args.zipIdx ⟨#[], [], #[], [], 0, 0⟩
  intro xs
  induction xs with
  | nil => intro init; rfl
  | cons p xs ih =>
      intro init
      rcases init with ⟨store, stack, heap, hyps, nextBound, varCount⟩
      rcases p with ⟨type, position⟩
      simp only [List.foldlM_cons]
      have hstep : (loadArgStepFast ft ⟨store, stack, heap, hyps, nextBound, varCount⟩ (type, position)).map FastState.toState =
          stepSpec (FastState.toState ⟨store, stack, heap, hyps, nextBound, varCount⟩) (type, position) := by
        simp only [loadArgStepFast, stepSpec]
        refine option_map_bind_id_eq _ _ _ _ _ (FastTables.getSort?_eq ft type.sort) ?_
        intro info
        by_cases hb : type.bound
        · simp only [hb, ↓reduceIte]
          by_cases hcond : info.strict = false ∧ type.deps = {nextBound}
          · simp [hcond, State.alloc, FastState.toState]
          · simp [hcond, FastState.toState]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          by_cases hsub : type.deps ⊆ Finset.range nextBound
          · simp [hsub, State.alloc, FastState.toState]
          · simp [hsub, FastState.toState]
      exact option_map_bind_eq _ _ FastState.toState _ _ _ hstep ih

def finishAssertionFast (ft : FastTables) (entry : ThmEntry) (state : FastState)
    (isAxiom : Bool) : Bool :=
  let conclusion : Option Nat := match state.stack, isAxiom with
    | [.expr e], true => some e
    | [.proof e], false => some e
    | _, _ => none
  match conclusion with
  | some e =>
      (((state.typeOf e).bind (fun type => ft.getSort? type.sort)).map (·.provable)).getD false &&
        (unifyRunFast state.store .statement
          ⟨[e], ((List.range entry.args.length).map (·, false)).toArray, [], state.hyps⟩ entry.unify).isSome
  | none => false

theorem finishAssertionFast_eq (ft : FastTables) (entry : ThmEntry) (state : FastState)
    (isAxiom : Bool) :
    finishAssertionFast ft entry state isAxiom =
      finishAssertion ft.toTables entry state.toState isAxiom := by
  unfold finishAssertionFast finishAssertion
  dsimp only [FastState.toState]
  have hbody : ∀ e : Nat,
      ((((state.typeOf e).bind (fun type => ft.getSort? type.sort)).map (·.provable)).getD false &&
        (unifyRunFast state.store .statement
          ⟨[e], ((List.range entry.args.length).map (·, false)).toArray, [], state.hyps⟩ entry.unify).isSome) =
      ((((state.toState.typeOf e).bind (fun type => ft.toTables.sorts[type.sort]?)).map (·.provable)).getD false &&
        (unifyRun state.store.toList .statement
          ⟨[e], (List.range entry.args.length).map (·, false), [], state.hyps⟩ entry.unify).isSome) := by
    intro e
    rw [FastState.typeOf_eq]
    simp only [← FastTables.getSort?_eq]
    congr 1
    have hu := unifyRunFast_eq state.store .statement
      ⟨[e], ((List.range entry.args.length).map (·, false)).toArray, [], state.hyps⟩ entry.unify
    simp only [FastUnifier.toUnifier] at hu
    rw [← hu, Option.isSome_map]
  cases state.stack with
  | nil => cases isAxiom <;> rfl
  | cons el rest =>
      cases rest with
      | cons _ _ => cases el <;> cases isAxiom <;> rfl
      | nil =>
          cases el <;> cases isAxiom <;> try rfl
          · exact hbody _
          · exact hbody _

def checkAssertionFast (ft : FastTables) (entry : ThmEntry) (proof : List ProofCmd)
    (isAxiom : Bool) : Bool :=
  match (loadArgsFast ft entry.args).bind (fun state => runFast ft .assertion state proof) with
  | some state => finishAssertionFast ft entry state isAxiom
  | none => false

theorem checkAssertionFast_eq (ft : FastTables) (entry : ThmEntry) (proof : List ProofCmd)
    (isAxiom : Bool) :
    checkAssertionFast ft entry proof isAxiom =
      checkAssertion ft.toTables entry proof isAxiom := by
  unfold checkAssertionFast checkAssertion
  have hrun : ((loadArgsFast ft entry.args).bind (fun state => runFast ft .assertion state proof)).map FastState.toState =
      (loadArgs ft.toTables.sorts entry.args).bind (fun state => run ft.toTables .assertion state proof) :=
    option_map_bind_eq _ _ FastState.toState _ _ _ (loadArgsFast_eq ft entry.args)
      (fun s => runFast_eq ft .assertion s proof)
  cases h : (loadArgsFast ft entry.args).bind (fun state => runFast ft .assertion state proof) with
  | none =>
      rw [h] at hrun; simp only [Option.map_none] at hrun; rw [← hrun]
  | some s1 =>
      rw [h] at hrun; simp only [Option.map_some] at hrun; rw [← hrun]
      exact finishAssertionFast_eq ft entry s1 isAxiom

def checkTermDeclFast (ft : FastTables) (entry : TermEntry) (proof : List ProofCmd) : Bool :=
  match ft.getSort? entry.sort with
  | none => false
  | some info =>
      !info.pure && entry.ret.sort == entry.sort && entry.ret.bound = false &&
      match loadArgsFast ft (entry.args ++ [entry.ret]) with
      | none => false
      | some loaded =>
          let state := loaded.forTermProof entry.args.length
          match entry.value with
          | none => proof.isEmpty
          | some value =>
              match runFast ft .definition state proof with
              | some sEnd =>
                  match sEnd.stack with
                  | [.expr e] =>
                      match (sEnd.store[e]?).map (·.type) with
                      | some type =>
                          type.fits entry.ret && decide (type.deps ⊆ entry.ret.deps) &&
                            (unifyRunFast sEnd.store .definition
                              ⟨[e], ((List.range entry.args.length).map (·, false)).toArray, [], []⟩ value).isSome
                      | none => false
                  | _ => false
              | none => false

theorem checkTermDeclFast_eq (ft : FastTables) (entry : TermEntry) (proof : List ProofCmd) :
    checkTermDeclFast ft entry proof = checkTermDecl ft.toTables entry proof := by
  unfold checkTermDeclFast checkTermDecl
  rw [← FastTables.getSort?_eq]
  cases ft.getSort? entry.sort with
  | none => rfl
  | some info =>
      have hl := loadArgsFast_eq ft (entry.args ++ [entry.ret])
      cases hload : loadArgsFast ft (entry.args ++ [entry.ret]) with
      | none =>
          rw [hload] at hl; simp only [Option.map_none] at hl; rw [← hl]
      | some loaded =>
          rw [hload] at hl; simp only [Option.map_some] at hl; rw [← hl]
          dsimp only
          cases entry.value with
          | none => rfl
          | some value =>
              have hr := runFast_eq ft .definition (loaded.forTermProof entry.args.length) proof
              rw [FastState.forTermProof_eq] at hr
              cases hrun : runFast ft .definition (loaded.forTermProof entry.args.length) proof with
              | none =>
                  rw [hrun] at hr; simp only [Option.map_none] at hr; rw [← hr]
              | some sEnd =>
                  rw [hrun] at hr; simp only [Option.map_some] at hr; rw [← hr]
                  dsimp only [FastState.toState]
                  cases sEnd.stack with
                  | nil => rfl
                  | cons el rest =>
                      cases el with
                      | expr e =>
                          cases rest with
                          | cons _ _ => rfl
                          | nil =>
                              simp only [Array.getElem?_toList]
                              cases sEnd.store[e]? with
                              | none => rfl
                              | some alloc =>
                                  dsimp only [Option.map_some]
                                  congr 1
                                  have hu := unifyRunFast_eq sEnd.store .definition
                                    ⟨[e], ((List.range entry.args.length).map (·, false)).toArray, [], []⟩ value
                                  simp only [FastUnifier.toUnifier] at hu
                                  rw [← hu, Option.isSome_map]
                      | _ => rfl

def verifyFromFast (sorts : Array SortInfo) (terms : Array TermEntry) (thms : Array ThmEntry)
    (s t th : Nat) : List Statement → Bool
  | [] => s == sorts.size && t == terms.size && th == thms.size
  | statement :: rest =>
      let ft : FastTables := ⟨sorts, terms, thms, s, t, th⟩
      match statement.kind with
      | .sort => decide (s < sorts.size) && statement.proof.isEmpty &&
          verifyFromFast sorts terms thms (s + 1) t th rest
      | .term =>
          match terms[t]? with
          | some entry => checkTermDeclFast ft entry statement.proof &&
              verifyFromFast sorts terms thms s (t + 1) th rest
          | none => false
      | .axiomDecl | .theoremDecl =>
          match thms[th]? with
          | some entry =>
              checkAssertionFast ft entry statement.proof (statement.kind == .axiomDecl) &&
                verifyFromFast sorts terms thms s t (th + 1) rest
          | none => false

theorem verifyFromFast_eq (sorts : Array SortInfo) (terms : Array TermEntry) (thms : Array ThmEntry)
    (s t th : Nat) (stmts : List Statement) :
    verifyFromFast sorts terms thms s t th stmts =
      verifyFrom ⟨sorts.toList, terms.toList, thms.toList⟩ s t th stmts := by
  induction stmts generalizing s t th with
  | nil => simp [verifyFromFast, verifyFrom]
  | cons st rest ih =>
      simp only [verifyFromFast, verifyFrom, Array.getElem?_toList]
      cases hk : st.kind with
      | sort => simp [ih]
      | term =>
          dsimp only
          cases terms[t]? with
          | none => rfl
          | some entry =>
              dsimp only
              have h1 := checkTermDeclFast_eq ⟨sorts, terms, thms, s, t, th⟩ entry st.proof
              dsimp only [FastTables.toTables] at h1
              rw [h1, ih]
      | axiomDecl =>
          dsimp only
          cases thms[th]? with
          | none => rfl
          | some entry =>
              dsimp only
              have h1 := checkAssertionFast_eq ⟨sorts, terms, thms, s, t, th⟩ entry st.proof true
              dsimp only [FastTables.toTables] at h1
              simp only [beq_self_eq_true]
              rw [h1, ih]
      | theoremDecl =>
          dsimp only
          cases thms[th]? with
          | none => rfl
          | some entry =>
              dsimp only
              have h1 := checkAssertionFast_eq ⟨sorts, terms, thms, s, t, th⟩ entry st.proof false
              dsimp only [FastTables.toTables] at h1
              have hne : (StatementKind.theoremDecl == StatementKind.axiomDecl) = false := rfl
              rw [hne, h1, ih]

/-- Linear-time array-backed MMB file verifier, proved equal to `Machine.verify`. -/
def verifyFast (tables : Tables) (statements : List Statement) : Bool :=
  verifyFromFast tables.sorts.toArray tables.terms.toArray tables.thms.toArray 0 0 0 statements

theorem verifyFast_eq_verify (tables : Tables) (statements : List Statement) :
    verifyFast tables statements = verify tables statements := by
  unfold verifyFast verify
  rw [verifyFromFast_eq]

/-- Linear-time export verifier, proved equal to `ProofEncoding.verifyExport`. -/
def verifyExportFast (T : Theory) (n : Nat) (t : Tables) (src : List Decode.DecodedStatement)
    (expected : List TheoremDecl) : Bool :=
  let libSrc := src.takeWhile (fun s => !s.isLocal && s.statement.kind != .theoremDecl)
  let postSrc := src.drop libSrc.length
  let lib := Decode.proofStatements libSrc
  let prog := Decode.proofStatements src
  (lib.countP fun s => s.kind == .sort) == t.sorts.length &&
    (lib.countP fun s => s.kind == .term) == t.terms.length &&
    (lib.countP fun s => s.kind == .axiomDecl || s.kind == .theoremDecl) == n &&
    ProofEncoding.matchesLibrary T {t with thms := t.thms.take n} &&
    ProofEncoding.matchesPostLibrary (Array.replicate n true) t.terms (t.thms.drop n) postSrc expected &&
    verifyFast t prog

theorem verifyExportFast_eq_verifyExport (T : Theory) (n : Nat) (t : Tables)
    (src : List Decode.DecodedStatement) (expected : List TheoremDecl) :
    verifyExportFast T n t src expected = ProofEncoding.verifyExport T n t src expected := by
  unfold verifyExportFast ProofEncoding.verifyExport
  dsimp only
  rw [verifyFast_eq_verify]

/-- Linear-time export replayer, proved equal to `ProofEncoding.readExport?`. -/
def readExportFast? (T : Theory) (n : Nat) (file : ByteArray) (expected : List TheoremDecl) :
    Option (Tables × List Decode.DecodedStatement) := do
  let (tables, program) ← Decode.file file
  if verifyExportFast T n tables program expected then some (tables, program) else none

theorem readExportFast?_eq_readExport? (T : Theory) (n : Nat) (file : ByteArray)
    (expected : List TheoremDecl) :
    readExportFast? T n file expected = ProofEncoding.readExport? T n file expected := by
  unfold readExportFast? ProofEncoding.readExport?
  cases Decode.file file with
  | none => rfl
  | some p => simp only [verifyExportFast_eq_verifyExport]

end Mettapedia.Languages.MM0.Formats.MMB.FastVerify
