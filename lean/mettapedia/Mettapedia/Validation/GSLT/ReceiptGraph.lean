module

public import Mettapedia.Validation.GSLT.JudgmentScope
public import Mettapedia.Data.List.ExceptMapM

/-!
# Judgment proofs in dependency order

The printed graph numbers inferences, assumptions, and computations in
one sequence. Check parent references before recovering an application.
The compiled line program contains each shared row once. A use with two
equal children retains two parent positions even if the labels agree.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReceiptGraph

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments
open IndCompiler.Contextual
open LbnfDecode (Decode)
open MovementReceipt (natural)
open ContextualMovement (Piece invoke)
open MovementParameters (Key)

variable (P : Program)

/-- One-based references can only select rows that the reader has already checked. -/
def cited {α : Type} (rows : Array α) : Nat → Decode α
  | 0 => throw "evidence references start at one"
  | i+1 => match rows[i]? with
    | some row => return row
    | none => throw "a parent is missing or refers forward"

theorem cited_eq_prior {α : Type} (rows : Array α) (n : Nat) :
    cited rows n = MovementReceipt.prior rows.toList n := by
  cases n with
  | zero => rfl
  | succ i => cases h : rows[i]? <;> simp [cited,MovementReceipt.prior,h]

theorem cited_iff {α : Type} (rows : Array α) (n : Nat) (x : α) :
    cited rows n = .ok x ↔ 0 < n ∧ n ≤ rows.size ∧ rows[n-1]? = some x := by
  cases n with
  | zero => simp [cited]
  | succ i =>
    simp only [cited, Nat.succ_pos, true_and, Nat.succ_sub_one]
    cases h : rows[i]? with
    | none => simp
    | some y =>
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
      simp [lt, pure, Except.pure]

/-- The selected sequence retains its order and repeated occurrences.
Every position refers to an earlier checked row. -/
theorem ordered_citations {α : Type} {rows : Array α} {refs : List Nat} {ps : List α}
    (ok : refs.mapM (cited rows) = .ok ps) :
    List.Forall₂ (fun i p => 0 < i ∧ i ≤ rows.size ∧ rows[i-1]? = some p) refs ps :=
  (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok).imp
    fun i p read => (cited_iff rows i p).mp read

/-- A row has a single ordered list of binders across all its uses.
Record the first use and require subsequent uses to agree. -/
def remember (rows : Array (Option (List String))) (pos i : Nat) (names : List String) :
    Decode (Array (Option (List String))) :=
  if i < pos then
    match rows[i]? with
    | none => throw "missing or forward parent"
    | some none => .ok (rows.setIfInBounds i (some names))
    | some (some prev) =>
      if prev = names then .ok rows else throw "shared parent under incompatible openings"
  else throw "missing or forward parent"

theorem remember_iff (rows : Array (Option (List String))) (pos i : Nat) (names : List String) :
    (∃ next, remember rows pos i names = .ok next) ↔
      i < pos ∧ (rows[i]? = some none ∨ rows[i]? = some (some names)) := by
  by_cases lt : i < pos
  · cases h : rows[i]? with
    | none => simp [remember, lt, h]
    | some prev =>
      cases prev with
      | none => simp [remember, lt, h]
      | some old =>
        by_cases eq : old = names <;> simp [remember, lt, h, eq]
  · simp [remember, lt]

/-- Assigning an opening fixes this row for all later uses. No other
position gains or loses an opening. -/
theorem remember_at {rows next : Array (Option (List String))} {pos i : Nat}
    {names : List String} (ok : remember rows pos i names = .ok next) (j : Nat) :
    next[j]? = if i = j then some (some names) else rows[j]? := by
  unfold remember at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  · rename_i h
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
    cases ok
    simp [Array.getElem?_setIfInBounds, lt]
  · rename_i prev h
    split at ok <;> try contradiction
    rename_i eq
    cases ok
    by_cases ij : i = j
    · subst j
      simp [h,eq]
    · simp [ij]

/-- Number the authored inferences once for both passes over the graph. -/
abbrev Positions := { a : Array P.root.Index // a.toList = MovementReceipt.inferences P.root }

structure Row where
  view : View P
  piece : Piece P
  name : String
  parents : List Nat
  proof : Option Atom

def rowInputs (ps : List (Row P)) : List (Piece P) :=
  ps.map fun r => (r.piece.1,[])

def assumption (v : View P) (ref : Atom) : Decode (Piece P) := do
  let i+1 ← natural ref | throw "hypothesis positions start at one"
  let some none := v.scope.shape[i]? | throw "no assumption at this position"
  let n := (v.scope.shape.take i).count none
  let s := v.scope
  if lt : n < s.facts.length then
    let some t := Motion.suggest P.root (Motion.allowance P.root.entry)
      (.assumption s.env.context s.facts ⟨n,lt⟩) | throw "ill-typed assumption"
    invoke P v.claim (.inl (.inl t)) []
  else throw "missing local assumption"

/-- The reader tries an inferred substitution and the one recorded at
a premise-only parameter. Both are checked by applying the actual site. -/
def supplied (keys : List Key) (s : Scope P) (r : JudgmentTelescopes.Rule)
    (raw : List Atom) : Decode Match.Bindings := do
  let names := r.arguments.map (·.name)
  let pairs ← raw.mapM fun field => do
    let .expression [id,v] := field | throw "malformed inference argument"
    let x ← match id with
      | .grounded (.string x) => pure x
      | i => do
        let some name := names[← natural i]? | throw "argument position out of range"
        pure name
    unless names.contains x do throw "undeclared inference parameter"
    let (a,_) ← MovementReceipt.value P.root s.env.size s.env.names (← exposeAt P keys s v)
    return (x,a)
  unless (pairs.map Prod.fst).Nodup do throw "repeated substitution"
  return pairs

def candidate (reuse : VerifiedFields.Cache P.root.entry) (s : Scope P) (i : P.root.Index) (args : List (Term s.env.size)) (ps : List (Piece P))
    (q : Motion.Query P.root) : Decode (Piece P) := do
  let t := P.root
  let some ⟨ticket,formed⟩ := ReceiptAssignment.prepare t i s.env.context s.facts args reuse
    | throw "ill-typed substitution"
  let f := Motion.activate t ticket.citation
  let calls := f.obligations.children
  let parents ← MovementReceipt.orderedParents t (fun h c => invoke P h (.inl (.inl c))) calls ps
  unless calls.length == parents.length do throw "changed number of children"
  let checked ← (calls.zip parents).mapM fun (p,c) => ContextualMovement.connect P p c
  let claim : P.Claim := ⟨f.result,formed⟩
  let label : P.Label := .inl (.inl (.inl ticket),checked.map Prod.fst)
  ContextualMovement.displayAs P q (claim,checked.flatMap Prod.snd ++ [(claim,some label)])

def inference (positions : Positions P) (keys : List Key) (reuse : VerifiedFields.Cache P.root.entry)
    (v : View P) (raw start count : Atom) (parents : List (Row P)) :
    Decode (String × Piece P) := do
  let (idx,args) ← match raw with
    | .expression (.symbol "instance" :: i :: xs) => pure (← natural i,xs)
    | i => pure (← natural i,[])
  let some i := positions.val[idx]? | throw "unknown inference position"
  let .inference r := (P.root.original i).statement | throw "not an inference"
  let some d := P.root.judgments[v.slot]? | throw "expected a judgment"
  unless d.header.name == r.conclusion.head && d.header.observation == .ordinary do
    throw "the cited inference has another conclusion"
  let first ← natural start
  let (limit,scopes) := layouts first v.scope.shape r.premises
  unless first < UInt32.size && limit ≤ UInt32.size && limit == first + (← natural count) do
    throw "wrong interval of fresh names"
  for n in [first:limit] do
    if v.scope.shape.contains (some s!"@{n}") then throw "fresh name captures an outer binding"
  -- The native context puts assumptions before its local names and
  -- contracts equal assumptions. The typed parent checks their set.
  let names := fun (l : Layout) => l.filterMap id
  unless scopes.map names == parents.map (fun p => names p.view.scope.shape) do
    throw s!"{r.name} cites a different set of local scopes"
  let bound ← supplied P keys v.scope r args
  let bs := Match.matchArgs r.conclusion.args v.args
  let raw := bs.filterMap fun xs => do
    let both ← Match.mergeBindings xs bound
    let as ← r.arguments.mapM (fun x => Match.Bindings.lookup both x.name)
    readTelescope P.root.entry (n := v.scope.env.size) (fun _ => none)
      (P.root.atIndex i).telescope Fin.elim0 as
  let body := P.root.atIndex i
  let given ← bound.mapM fun (key,arg) => do
    let some x := expression P.root.entry (n := v.scope.env.size) (fun _ => none) arg
      | throw "cannot read explicit parameter"
    let pos := (r.arguments.map (·.name)).idxOf key
    return (body.size - (pos+1),x)
  let clues := ReceiptAssignment.inputs body v.claim.goal (parents.map (·.view.claim))
  let extra : List (List (Term v.scope.env.size)) :=
    if eq : v.claim.depth = v.scope.env.size then
      (ReceiptAssignment.assignment body.size (given ++ (eq ▸ clues))).toList
    else []
  let assignments := (raw ++ extra).eraseDups
  if assignments.isEmpty then throw s!"unresolved parameters in {r.name}"
  let results := assignments.map fun as => candidate P reuse v.scope i as (rowInputs P parents) v.claim
  match results.filterMap Except.toOption with
  | [x] => return (r.name,x)
  | [] =>
    let some (.error e) := results.head? | throw "no application"
    throw s!"{r.name}: {e}"
  | _ => throw s!"ambiguous inference {r.name}"

def occurrences : Atom → List Atom
  | .expression [.symbol "judgment",i] => [i]
  | .expression xs => xs.flatMap occurrences
  | _ => []

def computed (keys : List Key) (v : View P) (site proof : Atom)
    (parents : List (Row P)) (basis : MovementParameters.Basis P := []) : Decode (String × Piece P) := do
  unless (← natural site) == MovementReceipt.producer P.root v.slot do
    throw "wrong computation site"
  let label ← match P.root.judgments[v.slot]? with
    | none => pure "prove"
    | some d => do
      if d.header.observation == .ordinary then throw "ordinary inference expected"
      pure d.header.name
  unless (← (occurrences proof).mapM natural) == (List.range parents.length).map (·+1) do
    throw "the computation does not use its parents in order"
  let raw ← MovementParameters.opened P.root keys 0 proof
  let body ← match raw with
    | .expression [.symbol "scope",.expression (.symbol "sorts" :: sorts),p] => do
      let env ← MovementParameters.parameters P keys
      let ⟨n,Γ,_,inner⟩ ← MovementReceipt.enter P.root sorts env.context env.names p
      unless (⟨n,Γ⟩ : (n : Nat) × Context n) = ⟨v.scope.env.size,v.scope.env.context⟩ do
        throw "wrong computation scope"
      pure inner
    | _ =>
      -- A computation can refer directly to the local names of its
      -- sequent. The first opening above forbids unsupported indices.
      -- A rigid object still refers to its slot beneath those names.
      MovementParameters.opened P.root keys (v.scope.env.size - keys.length) proof
  let inputs := (rowInputs P parents).toArray
  let s := v.scope
  let rec recur : Nat → Atom → Decode (Piece P)
    | 0,_ => throw "incomplete computation"
    | _+1,.expression [.symbol "judgment",i] => do cited inputs (← natural i)
    | n+1,row => do
      if let some permission ← MovementParameters.supplied P basis s.env row then return permission
      ContextualMovement.withAssumptions P (recur n) s.env.context s.facts s.env.names row
  let w ← recur (MovementReceipt.height body) body
  return (label,← ContextualMovement.connect P v.claim w)

/-- Work backwards from the requested sequent. Every parent must be an
earlier row. Two uses of one row must agree on the order in which the
names were introduced. The forward pass then checks each use and sort. -/
def orders (positions : Positions P) (nodes : List Atom) (root : List String) : Decode (Array (Option (List String))) := do
  let n+1 := nodes.length | throw "empty derivation"
  let mut rows : Array (Option (List String)) := Array.replicate (n+1) none
  rows := rows.set! n (some root)
  let mut pos := n
  for node in nodes.reverse do
    -- Composition may identify two hypotheses. Keep the formerly
    -- used row and check it in its own displayed context. An unused
    -- row never supplies a parent merely because its conclusion agrees.
    let order ← match rows[pos]! with
      | some names => pure names
      | none => do
        let .expression (_ :: .expression (.symbol "sequent" :: _ :: fields) :: _) := node
          | throw "missing earlier sequent"
        let some (.expression (.symbol "context" :: hs)) := fields.getLast?
          | throw "missing earlier context"
        pure (hs.filterMap bindingName)
    rows := rows.set! pos (some order)
    let (refs,scopes) ← match node with
      | .expression [.symbol "inference",_,site,.expression [.symbol "fresh",start,_],
          .expression (.symbol "parents" :: refs),_,_] => do
        let label := match site with
          | .expression (.symbol "instance" :: id :: _) => id
          | id => id
        let some i := positions.val[← natural label]?
          | throw "unknown inference position"
        let .inference r := (P.root.original i).statement | throw "expected an inference"
        let (_,ls) := layouts (← natural start) (order.map some) r.premises
        pure (refs,ls.map (fun xs => xs.filterMap id))
      | .expression [.symbol "computed",_,_,_,.expression (.symbol "parents" :: refs)] =>
        pure (refs,List.replicate refs.length order)
      | _ => pure ([],[])
    unless refs.length == scopes.length do throw "different number of premise scopes"
    for (a,ls) in refs.zip scopes do
      let i+1 ← natural a | throw "row references start at one"
      rows ← remember rows pos i ls
    pos := pos - 1
  return rows

structure Local where
  raw : List Atom
  order : Option (List String)
  site : Scope P
  fields : VerifiedFields.Cache P.root.entry

def localScope (keys : List Key) (reuse : List (Local P)) (hs : List Atom)
    (order : Option (List String)) (extra : Supplied) : Decode (Local P × List (Local P)) := do
  if let some known := reuse.find? (fun prior => prior.order == order && prior.raw == hs) then
    return (known,reuse)
  let s ← scopeAt P keys hs order extra
  let checks := s.facts.flatMap (fun x => x.requirements s.env.context)
  let issued := VerifiedFields.cache P.root.entry (Motion.allowance P.root.entry) checks
  let item : Local P := ⟨hs,order,s,issued⟩
  return (item,item :: reuse)

def row (positions : Positions P) (keys : List Key) (earlier : Array (Row P)) (tag : Atom) (data : List Atom)
    (view : View P) (memo : VerifiedFields.Cache P.root.entry)
    (basis : MovementParameters.Basis P := []) : Decode (Row P) := do
  match tag,data with
  | .symbol "assumption",[i] => return ⟨view,← assumption P view i,"assumption",[],none⟩
  | .symbol "inference",[atSite,.expression [.symbol "fresh",start,count],
      .expression (.symbol "parents" :: refs),.expression [.symbol "reads"],.expression [.symbol "members"]] =>
    let ns ← refs.mapM natural
    let (name,piece) ← inference P positions keys memo view atSite start count (← ns.mapM (cited earlier))
    return ⟨view,piece,name,ns,none⟩
  | .symbol "computed",i :: proof :: tail =>
    let ns ← match tail with
      | [] => pure []
      | [.expression (.symbol "parents" :: refs)] => refs.mapM natural
      | _ => throw "malformed computation parents"
    let (name,piece) ← computed P keys view i proof (← ns.mapM (cited earlier)) basis
    return ⟨view,piece,name,ns,some proof⟩
  | _,_ => throw "malformed or unsupported judgment node"

def evidence (r : Row P) (i : Nat) (item : Atom) : Decode Unit := do
  let .expression (.symbol "evidence" :: key :: rawLabel ::
      .expression (.symbol "parents" :: refs) :: more) := item | throw "malformed row"
  let some label := MovementReceipt.freeText rawLabel | throw "malformed evidence label"
  unless (← natural key) == i && label == r.name && (← refs.mapM natural) == r.parents do
    throw "evidence and derivation disagree"
  unless more == r.proof.toList.map (fun p => .expression [.symbol "proof",p]) do
    throw "inconsistent computed witness"

def graph (keys : List Key) (nodes : List Atom) (table : Option (List Atom)) (rootNames : List String := []) (extra : Supplied := [])
    (basis : MovementParameters.Basis P := []) : Decode (View P × Piece P) := do
  if let some es := table then
    unless es.length == nodes.length do throw "evidence count differs"
  let positions : Positions P := ⟨(MovementReceipt.inferences P.root).toArray, by simp⟩
  let opening ← orders P positions nodes rootNames
  let records := table.map List.toArray
  let mut rows : Array (Row P) := Array.emptyWithCapacity nodes.length
  let mut cached := []
  for node in nodes do
    let .expression (tag :: .expression (.symbol "sequent" :: k :: fields) :: data) := node
      | throw "missing sequent"
    let some (.expression (.symbol "context" :: hs)) := fields.getLast?
      | throw "missing local context"
    let some order := opening[rows.size]? | throw "missing opening"
    let (here,more) ← localScope P keys cached hs order extra
    cached := more
    let i ← MovementReceipt.mode P.root (← natural k)
    let (xs,ys) ← splitAtSlot P i fields.dropLast
    let view ← readGoal P here.site i (← (xs ++ ys).mapM (exposeAt P keys here.site))
    let next ← row P positions keys rows tag data view here.fields basis
    if let some es := records then
      let some e := es[rows.size]? | throw "missing evidence row"
      evidence P next (rows.size+1) e
    rows := rows.push next
  let some root := rows.back? | throw "empty derivation"
  return (root.view,root.piece.1,rows.toList.flatMap fun r => r.piece.2)

#print axioms cited_eq_prior
#print axioms cited_iff
#print axioms ordered_citations
#print axioms remember_iff
#print axioms remember_at

end Mettapedia.Validation.GSLT.ReceiptGraph
