module

public import Mettapedia.Tools.ProofsByCases.States
public import Std.Data.HashMap

/-!
# Finding proofs by cases: the search

The search proves a state of a proof. It looks at premises by cases as long as this is of use. Then it looks for a proof
as `CodedDerivations.TypedSearch` does, for a logic whose equations have types: a judgment follows by something that is
known or by an inference, and an equation is a chain of computations from both sides. Every goal without unknowns is a
state of its own, so that in it premises can be looked at by cases again.

* `attempt`: looks for a proof of a clause.
* `prove`, `settled`: a goal, and a state.
* `meet`, `link`, `bridge`, `congruent`, `reach`: equations.
* `coerce`, `nearest`, `oneType`: an equation at another type.

Nothing is claimed about this program. What it finds is checked by `Proof.proves`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.ProofsByCases

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill supplied children)
open Mettapedia.GSLT.Compilation.Correctness CodedDerivations
open Search (Setting State fieldsOf openAt rootAt treeAt unify complete judgmentNumber schemeNumber operationAt isKnown
  newTerms newSorts stepAt parts)
open Reasoning (Proofs)
open TypedSearch (treeHash)

/-! ## What a search remembers -/

/-- A state that was taken up: up to which depth, with what result, and after how many steps. -/
structure Known where
  goal : InferenceCode
  limit : Nat
  result : Option Reasoning.Proof
  cost : Nat

def premiseHash (p : PremiseCode) : UInt64 :=
  p.hypotheses.foldl (fun h t => mixHash h (treeHash (own t)))
    (mixHash (hash p.binders.length) (treeHash (own p.judgment)))

def stateHash (g : InferenceCode) : UInt64 :=
  g.premises.foldl (fun h p => mixHash h (premiseHash p))
    (mixHash (hash g.unknowns.length) (treeHash (own g.conclusion)))

/-- The steps that are left, the results that are collected at the moment, and the states so far. -/
structure Memory where
  steps : Nat
  results : List (Draft × State) := []
  goals : Std.HashMap UInt64 (List Known) := {}

/-- A search: it has one result or none. A choice is made by what follows (`Then`). -/
abbrev Look (A : Type) := OptionT (StateM Memory) A

instance {A : Type} : Inhabited (Look A) := ⟨failure⟩

/-- The value, if there is one. -/
def ifSome {A : Type} (x : Option A) : Look A := OptionT.mk (pure x)

/-- One step. -/
def spend : Look Unit := do
  let m ← get
  if m.steps == 0 then failure else set { m with steps := m.steps - 1 }

/-- A search with at most `k` steps. What it could not find within them is not remembered as impossible. -/
def within {A : Type} (k : Nat) (x : Look A) : Look A := do
  let old ← get
  let small := min k old.steps
  set { old with steps := small }
  let result ← OptionT.lift x.run
  modify fun m => { m with
    steps := old.steps - (small - m.steps), goals := if m.steps == 0 then old.goals else m.goals }
  ifSome result

/-- The first result among these. -/
def firstOf {A B : Type} (as : List A) (f : A → Look B) : Look B := as.foldr (fun a rest => f a <|> rest) failure

/-- What is done with a draft. If it fails, then the next draft is tried. -/
abbrev Then (R : Type) := Draft → State → Look R

/-- The same for the drafts of several goals. -/
abbrev ThenAll (R : Type) := List Draft → State → Look R

/-- All results of a part of the search. -/
def collect (part : Then Unit → Look Unit) : Look (List (Draft × State)) := do
  let before := (← get).results
  modify fun m => { m with results := [] }
  (part fun p s => do
    modify fun m => { m with results := (p, s) :: m.results }
    failure) <|> pure ()
  let all := (← get).results.reverse
  modify fun m => { m with results := before }
  return all

/-! ## Goals -/

section
variable (E : Setting)

/-- The sides and the type of an equation. -/
def equationOf (G : Guide) (t : Tree) : Option (Tree × Tree × Tree) := match t with
  | .node (.judgment i _) (.cons _ a (.cons _ b (.cons _ T .nil))) => if i == G.relation then some (a, b, T) else none
  | _ => none

def equationTree (G : Guide) (a b T : Tree) : Tree := .node (.judgment G.relation []) (fieldsOf [a, b, T])

/-- From `a ≡ b : T` and `b ≡ c : T` to `a ≡ c : T`. -/
def transitive (G : Guide) (a b c T : Tree) (p p' : Draft) : Draft :=
  .step (.inference G.trans [] [a, b, c, T]) [p, p']

/-- From `a ≡ b : T` to `b ≡ a : T`. -/
def reversed (G : Guide) (a b T : Tree) (p : Draft) : Draft := .step (.inference G.symm [] [a, b, T]) [p]

/-- Whether a term is an unknown. -/
def flexible (s : State) (t : Tree) : Bool := !isKnown E s t

/-- Whether nothing is unknown in a tree. -/
def closed (t : Tree) : Bool := TypedSearch.closed E t

/-- The equations that are known. -/
def sources (G : Guide) (_q : SequentCode) : List Fact := G.facts.filterMap fun (j, f) =>
  if j == G.relation then some f
  else if j == G.entry then some (.through G.reading f)
  else if j == G.value then some (.through G.unfolding f) else none

/-- Something known, at new unknowns. -/
def Fact.use (x : Fact) (E : Setting) (q : SequentCode) (s : State) : Option (Applied × State) :=
  ProofsByCases.use E q.context q.hypotheses x s

mutual
/-- Whether an unknown stands in a tree. -/
partial def containsUnknown (i : Nat) : Tree → Bool
  | .idx _ => false
  | .node (.unknown j) fields => i == j || fieldsContainUnknown i fields
  | .node _ fields => fieldsContainUnknown i fields

partial def fieldsContainUnknown (i : Nat) : Fields HeadCode → Bool
  | .nil => false
  | .cons _ t rest => containsUnknown i t || fieldsContainUnknown i rest
end

/-- Whether a hypothesis is one of the judgments that are asked about the unknown `t`. -/
def isSupported (G : Guide) (q : SequentCode) (t : Tree) (asks : List SequentCode) (s' : State) (s : State) : Bool :=
  match rootAt E s t with
  | .node (.unknown i) _ =>
      let about := asks.filter fun ask => containsUnknown i (treeAt E s ask.conclusion)
      about.any fun ask => (q.hypotheses.any fun h => (unify E ask.conclusion h s').isSome) ||
        (G.facts.any fun (j, f) => judgmentNumber ask.conclusion == some j && f.isThrough &&
          ((use E q.context q.hypotheses f s').bind fun (x, s) =>
            if x.asks.isEmpty then unify E ask.conclusion x.gives s else none).isSome) ||
        ((judgmentNumber ask.conclusion).any fun j => G.showing.contains j &&
          (G.principal j).any fun p => rigidAt p (treeAt E s ask.conclusion))
  | _ => false

/-- A new unknown for a term. -/
def newTerm (G : Guide) (Γ : List SortCode) (s : State) : Tree × State :=
  let (ts, s) := newTerms E Γ [([], G.expression)] s
  (ts.head?.getD (.idx 0), s)

/-- A goal with the values that are known. -/
def goalAt (s : State) (q : SequentCode) : SequentCode :=
  { q with hypotheses := q.hypotheses.map (treeAt E s), conclusion := treeAt E s q.conclusion }

/-- Whether a judgment is among the hypotheses or the plain premises. -/
def has (q : SequentCode) (h : Tree) : Bool := q.hypotheses.any (·.equal h) || E.clause.premises.any fun p =>
  p.binders.isEmpty && p.hypotheses.isEmpty && (own p.judgment).equal h

/-- Whether nothing is unknown in a goal. -/
def closedGoal (q : SequentCode) : Bool := closed E q.conclusion && q.hypotheses.all (closed E)

/-- An unknown at something that is no variable: it is not determined by a comparison. -/
def appliedUnknown (s : State) (t : Tree) : Bool := match rootAt E s t with
  | .node h args => (openAt E h).isSome && (children args).any fun a => match rootAt E s a with
      | .idx _ => false
      | _ => true
  | _ => false

/-- How late a goal is taken up: first those without unknowns, and those of which something is known. -/
def urgency (G : Guide) (s : State) (q : SequentCode) : Nat :=
  let q := goalAt E s q
  if closedGoal E q then 0 else match equationOf G q.conclusion with
    | some (a, b, _) => if flexible E s a && flexible E s b then 6 else 3
    | none => match q.conclusion with
      | .node (.judgment i _) (.cons _ a _) =>
          if i == G.entry || i == G.value then if flexible E s a then 5 else 2
          else if G.postponed && (match q.conclusion with
              | .node _ fields => (children fields).any (appliedUnknown E s)
              | _ => false) then 5
          -- What is known says what the unknowns are.
          else if q.hypotheses.any fun h => judgmentNumber h == some i && (unify E h q.conclusion s).isSome then 1
          else if G.facts.any fun (j, f) => j == i &&
              ((use E q.context q.hypotheses f s).bind fun (x, s) =>
                if x.asks.isEmpty then unify E x.gives q.conclusion s else none).isSome then 1
          else if (concluding E G i true).isEmpty || G.facts.any fun (j, f) => j == i &&
              ((use E q.context q.hypotheses f s).bind fun (x, s) => unify E x.gives q.conclusion s).isSome then 2
          else 4
      | _ => 4

/-- The goal that is taken up next, with its place and its urgency. -/
def mostUrgent (G : Guide) (s : State) (left : List (SequentCode × Nat)) : Option (SequentCode × Nat × Nat) :=
  left.foldl (fun best x =>
    let u := urgency E G s x.1
    match best with
    | some (_, _, v) => if u < v then some (x.1, x.2, u) else best
    | none => some (x.1, x.2, u)) none

/-- An inference for a goal. -/
def concludes (_ : Guide) (i : Nat) (q : SequentCode) (s : State) : Look (Applied × State) := do
  spend
  let (x, s) ← ifSome (infer E i q.context q.hypotheses s)
  let s ← ifSome (unify E x.gives q.conclusion s)
  return (x, s)

/-- A draft without unknowns. -/
def finished (p : Draft) (s : State) : Option Draft := (complete E s).map fun s => draftAt E s p

end

/-- How many steps are spent at most on one thing that is made a premise. -/
def openingSteps : Nat := 400

/-! ## The search

`n` is how deep the search goes. A goal without unknowns has one proof or none, and it is remembered as a state
(`settled`). For a goal with unknowns each proof is a choice, and what follows may ask for another one. -/

section
variable (R₀ : Reasoning) (further : List Nat)

mutual
/-- Proves goals, first those whose terms are known. -/
partial def proveAll {R : Type} (E : Setting) (G : Guide) (n : Nat) (qs : List SequentCode) (s : State)
    (next : ThenAll R) : Look R :=
  let rec go (left : List (SequentCode × Nat)) (done : List (Nat × Draft)) (s : State) : Look R :=
    match mostUrgent E G s left with
    | none => next ((done.toArray.qsort fun x y => x.1 < y.1).toList.map (·.2)) s
    | some (q, i, _) => prove E G n q s fun p s => go (left.filter fun x => x.2 != i) ((i, p) :: done) s
  go qs.zipIdx [] s

/-- Proves a goal. If it has no unknowns, then one proof is enough. -/
partial def prove {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R := do
  let q := goalAt E s q
  let bound := G.groups.foldl (· + ·) 0
  let G := if q.context.length > bound then { G with groups := (q.context.length - bound) :: G.groups } else G
  let G := if q.hypotheses.length == G.count then G else withFacts E G q s
  if closedGoal E q then
    let p ← closedOne E G n q
    next p s
  else
    if (equationOf G q.conclusion).isSome then equal E G n [] q s next else other E G n q s next

/-- Proves a goal without unknowns. -/
partial def closedOne (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) : Look Draft := do
  let p ← settled E G n (stateOf E.clause G.groups q) (q.context.isEmpty && q.hypotheses.isEmpty)
  return .done p

/-- **Proves a state**, or remembers that this was not possible. If `same` is true, then what is known of it is there.
First it is proved what the guide asks for, and premises are looked at by cases. Then the state is proved as a goal. -/
partial def settled (E : Setting) (G : Guide) (n : Nat) (g : InferenceCode) (same : Bool) : Look Reasoning.Proof := do
  let isPlain (p : PremiseCode) : Bool := p.binders.isEmpty && p.hypotheses.isEmpty
  let has (g : InferenceCode) (h : SchemeTree) : Bool := g.premises.any fun p => isPlain p && p.judgment.equal h
  if let some i := g.premises.findIdx? fun p => isPlain p && p.judgment.equal g.conclusion then
    return .step (.given i []) .nil
  let key := stateHash g
  let before' := ((← get).goals.getD key []).filter fun x => sameState x.goal g
  match before'.find? fun x => x.result.isSome || n ≤ x.limit with
  | some x => ifSome x.result
  | none =>
    let failed := before'.foldl (fun k x => max k (x.limit + 1)) 0
    let E := { E with clause := g }
    -- What is proved first is proved without what comes after it.
    let G := { G with cuts := G.cuts.takeWhile fun x => (matchedTree x.2.2 g.conclusion []).isNone }
    let G := if same then { G with facts := G.clauseFacts, count := 0, groups := [] } else forState E G further
    let q : SequentCode := ⟨[], [], own g.conclusion⟩
    let here : Place := ⟨g.unknowns.length, g.premises.length, [], [], []⟩
    let whole (p : Draft) : Look Reasoning.Proof :=
      ifSome (converted E.table g.unknowns.length g.premises.length here p)
    let first (G : Guide) (h : SchemeTree) (p : Reasoning.Proof) : Look Reasoning.Proof := do
      let p' ← settled E G n { g with premises := g.premises ++ [⟨[], [], h⟩] } false
      return .step (.cut ⟨[], [], h⟩) (proofsOf [p, p'])
    let part : Look Reasoning.Proof := match readySplit R₀ G g with
      | some (i, step, gs) => do
          let ps ← gs.mapM fun g => settled E { G with taken := i :: G.taken } n g false
          return .step step (proofsOf ps)
      | none => do
        let plain := g.premises.filterMap fun p => if isPlain p then some p.judgment else none
        match G.cuts.findSome? fun (k, hs, h) => if k.all (G.first + · == g.unknowns.length) then
            (lettersFor plain hs []).findSome? fun s => let h := lettersIn s h; if has g h then none else some h
          else none with
        | some h => first G h (← settled E G n { g with conclusion := h } true)
        | none =>
        match ← OptionT.lift (opened E G q).run with
        | some (h, p, f) => first { G with opened := f :: G.opened } (schemeOf id 0 h) (← whole p)
        | none =>
        match ← OptionT.lift (joined E G q).run with
        | some (h, p) => first G (schemeOf id 0 h) (← whole p)
        | none =>
        match if G.extending then extension R₀ G g else none with
        | some (step, g) => return .step step (proofsOf [← settled E { G with extending := false } n g false])
        | none => (firstOf ((List.range (n + 1)).drop failed) fun n => do
            whole (← match equationOf G q.conclusion with
              | some (a, b, T) => if a.equal b then firstResult E (itself E G n q {}) else meet E G n q a b T
              | none => firstResult E (other E G n q {})))
          <|> (if !G.splitting || n == 0 then failure else firstOf (otherSplits R₀ G g) fun (i, step, gs) => do
            let ps ← gs.mapM fun g => settled E { G with taken := i :: G.taken } (n - 1) g false
            return .step step (proofsOf ps))
    let before := (← get).steps
    if let some written := G.trace then dbgTrace s!"{n} {before}: {written g}" fun _ => pure ()
    modify fun m => { m with goals := m.goals.insert key (⟨g, n, none, 0⟩ :: m.goals.getD key []) }
    let result ← OptionT.lift part.run
    let now : Known := ⟨g, n, result, before - (← get).steps⟩
    modify fun m => { m with
      goals := m.goals.insert key (now :: (m.goals.getD key []).filter fun x => !sameState x.goal g) }
    ifSome result

/-- Something that is known, without unknowns, that is not among the hypotheses and should be. -/
partial def opened (E : Setting) (G : Guide) (q : SequentCode) : Look (Tree × Draft × Fact) :=
  firstOf G.facts fun (j, f) =>
    if !G.opening.contains j || G.opened.contains f then failure else do
      spend
      let (x, s) ← ifSome (use E q.context q.hypotheses f {})
      within openingSteps <| proveAll E { G with opening := [] } 3 x.asks s fun ps s => do
        let h := treeAt E s x.gives
        let same : Bool := match h with
          | .node _ (.cons _ l (.cons _ r .nil)) => l.equal r
          | _ => false
        if !closed E h || same || has E q h || !useful G h then failure else
          let p ← ifSome (finished E (x.build ps) s)
          return (h, p, f)

/-- What an inference with two premises says of two things that are known, if it is new. -/
partial def joined (E : Setting) (G : Guide) (q : SequentCode) : Look (Tree × Draft) :=
  firstOf G.forward fun i => do
    let wanted : List Nat := ((E.table.inferences[i]?).map fun r =>
      r.premises.filterMap fun a => schemeNumber a.judgment).getD []
    let [j, k] := wanted | failure
    firstOf (G.facts.filter (·.1 == j)) fun (_, f) => firstOf (G.facts.filter (·.1 == k)) fun (_, g) => do
      if f == g then failure
      spend
      let (x, s) ← ifSome (use E q.context q.hypotheses f {})
      let (y, s) ← ifSome (use E q.context q.hypotheses g s)
      if !x.asks.isEmpty || !y.asks.isEmpty then failure
      let (z, s) ← ifSome (infer E i q.context q.hypotheses s)
      let [a, b] := z.asks | failure
      let s ← ifSome (unify E a.conclusion x.gives s)
      let s ← ifSome (unify E b.conclusion y.gives s)
      let h := treeAt E s z.gives
      let same : Bool := match h with
        | .node _ (.cons _ l (.cons _ r .nil)) => l.equal r
        | _ => false
      if !closed E h || same || has E q h then failure
      let p ← ifSome (finished E (z.build [x.build [], y.build []]) s)
      return (h, p)

/-- The first result of a part of the search, without unknowns. -/
partial def firstResult (E : Setting) (part : Then Draft → Look Draft) : Look Draft :=
  part fun p s => ifSome (finished E p s)

/-- Proves a goal that is no equation. -/
partial def other {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R :=
  (firstOf q.hypotheses.zipIdx fun (h, i) => do
    let s ← ifSome (unify E h q.conclusion s)
    next (.hypothesis i) s)
  <|> (firstOf G.facts fun (j, f) => if judgmentNumber q.conclusion != some j then failure else do
    spend
    let (x, s) ← ifSome (use E q.context q.hypotheses f s)
    let s ← ifSome (unify E x.gives q.conclusion s)
    if x.asks.isEmpty then next (x.build []) s else
      if n == 0 then failure else proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s)
  <|> (if (judgmentNumber q.conclusion).any G.late.contains then byFacts E G n q s next else failure)
  <|> (match judgmentNumber q.conclusion with
    | none => failure
    | some j =>
      let attempt (n i : Nat) : Look R := do
        let (x, s) ← concludes E G i q s
        proveAll E G n x.asks s fun ps s => next (x.build ps) s
      match concluding E G j true with
      | [] =>
          let all := (concluding E G j false).filter fun i => !G.excluded.contains i
          if n == 0 then
            if !G.ending then failure else
              firstOf (all.filter fun i => (E.table.inferences[i]?).any (·.premises.isEmpty)) (attempt 0)
          else firstOf all (attempt (n - 1))
      | definitions => firstOf definitions fun i =>
          -- A judgment with unknowns is replaced by its definition only if that is a single judgment.
          let single := (E.table.inferences[i]?).any fun r => r.premises.length ≤ 1 &&
            r.premises.all fun a => a.binders.isEmpty && a.hypotheses.isEmpty
          if closedGoal E (goalAt E s q) then attempt n i
          else if (G.least j).isSome then
            -- If something of this kind is known, then it says what the unknowns are.
            let open' := q.hypotheses.any (judgmentNumber · == some j) &&
              !(G.principal j).any fun p => rigidAt p (treeAt E s q.conclusion)
            if n == 0 || open' then failure else attempt (n - 1) i
          else if single || G.loose.contains j then attempt n i else failure)
  <|> (if (judgmentNumber q.conclusion).any G.late.contains then failure else byFacts E G n q s next)

/-- Proves a goal by an inference that is a fact. If something is unknown, then only for some judgments. -/
partial def byFacts {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R :=
  match judgmentNumber q.conclusion with
    | none => failure
    | some j => if n == 0 || !(G.sought.contains j || closedGoal E (goalAt E s q)) then failure else
      firstOf G.admissible fun i =>
        if ((E.table.inferences[i]?).bind fun r => schemeNumber r.conclusion) != some j then failure else do
          let (x, s) ← concludes E G i q s
          proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s

/-- Proves `a ≡ b : T`, where nothing is unknown. `lefts` are the terms that `a` is equal to, with proofs, and `rights`
those of `b`. -/
partial def meet (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (a b T : Tree) : Look Draft := do
  let toLeft (x : Tree × Option Draft) (y : Tree) (p : Draft) : Draft := match x.2 with
    | none => p
    | some p' => transitive G a x.1 y T p' p
  let toRight (x : Tree) (y : Tree × Option Draft) (p : Draft) : Draft := match y.2 with
    | none => p
    | some p' => transitive G x y.1 b T p (reversed G b y.1 T p')
  let join (lefts rights : List (Tree × Option Draft)) : Option Draft :=
    lefts.findSome? fun x => (rights.find? fun y => x.1.equal y.1).bind fun y => match x.2, y.2 with
      | none, none => none
      | some p, none => some p
      | none, some p => some (reversed G b y.1 T p)
      | some p, some p' => some (transitive G a x.1 b T p (reversed G b y.1 T p'))
  let grow (old new : List (Tree × Option Draft)) (root : Tree) : Look (List (Tree × Option Draft)) := do
    let mut out : List (Tree × Option Draft) := []
    for x in new do
      for (y, p) in ← reached E G n q x.1 T do
        unless old.any (·.1.equal y) || out.any (·.1.equal y) do
          out := out ++ [(y, some (match x.2 with
            | none => p
            | some p' => transitive G root x.1 y T p' p))]
    return out
  let bridged (lefts rights : List (Tree × Option Draft)) : Look Draft :=
    firstOf lefts fun x => firstOf rights fun y => do
      let p ← firstResult E (bridge E G n { q with conclusion := equationTree G x.1 y.1 T } {})
      return toRight a y (toLeft x y.1 p)
  let rec round (k : Nat) (lefts rights newLefts newRights : List (Tree × Option Draft)) : Look Draft := do
    bridged newLefts rights <|> bridged (lefts.filter fun x => !newLefts.any (·.1.equal x.1)) newRights <|> (do
      if k == 0 || (newLefts.isEmpty && newRights.isEmpty) then failure
      let moreLefts ← grow lefts newLefts a
      match join moreLefts rights with
      | some p => return p
      | none =>
        let moreRights ← grow rights newRights b
        match join (lefts ++ moreLefts) moreRights with
        | some p => return p
        | none => round (k - 1) (lefts ++ moreLefts) (rights ++ moreRights) moreLefts moreRights)
  let rec stations (x : Tree) : List Tree → Look Draft
    | [] => closedOne E G n { q with conclusion := equationTree G x b T }
    | y :: rest => do
        let p ← closedOne E G n { q with conclusion := equationTree G x y T }
        let p' ← stations y rest
        return transitive G x y b T p p'
  let deep := E.clause.unknowns.length - G.first
  let here := G.ways.filter fun (k, _) => k.all (· == deep)
  let way := ((here.find? fun (_, c, way) => c.equal a && !way.any (·.equal b)).map (·.2.2)).getD
    (if deep == 0 then G.through else [])
  let isStation := if deep == 0 then way.any fun y => y.equal a || y.equal b else
    here.any fun (_, c, ways) => c.equal a || ways.any fun y => y.equal a || y.equal b
  let directly : Look Draft := if here.isEmpty || !isStation then failure else
    firstResult E (bridge E G 2 { q with conclusion := equationTree G a b T } {})
  directly <|> if !way.isEmpty && deep != 0 then stations a way else
  (if way.isEmpty || isStation then failure else stations a way)
  <|> round (n + 2) [(a, none)] [(b, none)] [(a, none)] [(b, none)]

/-- The terms that `a` is equal to at the type `T` by one link. -/
partial def reached (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (a T : Tree) : Look (List (Tree × Draft))
    := do
  let (m, s) := newTerm E G q.context {}
  let all ← collect fun next => link E G n { q with conclusion := equationTree G a m T } s next
  return all.foldl (fun out (p, s) => match complete E s with
    | none => out
    | some s =>
      let y := treeAt E s m
      if y.equal a || out.any (·.1.equal y) then out else out ++ [(y, draftAt E s p)]) []

/-- Proves an equation of two unknown terms, only by what is known of two terms. -/
partial def byKnown {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R := do
  let (a, b, T) ← ifSome (equationOf G q.conclusion)
  let (S, s) := newTerm E G q.context s
  let q' : SequentCode := { q with conclusion := equationTree G a b S }
  firstOf (sources G q) fun x => do
    spend
    let (x, s) ← ifSome (x.use E q s)
    let s ← ifSome (unify E x.gives q'.conclusion s)
    if flexible E s a || flexible E s b then failure else
      proveAll E G (n - 1) x.asks s fun ps s => coerce E G 4 (x.build ps) q' T s next

/-- Proves `a ≡ a : T` for an unknown term `a`: a variable that has this type, or a term of which something is known. -/
partial def element {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R :=
  (firstOf (sources G q) fun x => do
    let isVariable : Bool := match x with
      | .hypothesis _ | .through _ (.hypothesis _) => true
      | .given k | .through _ (.given k) => G.firstPremises ≤ k
      | _ => false
    if !isVariable then failure
    let (x, s) ← ifSome (x.use E q s)
    if !x.asks.isEmpty then failure
    let s ← ifSome (unify E x.gives q.conclusion s)
    next (x.build []) s)
  <|> (if n == 0 then failure else byKnown E G (n - 1) q s next)

/-- Proves an equation with unknowns. `seen` are the terms where the chain has been. -/
partial def equal {R : Type} (E : Setting) (G : Guide) (n : Nat) (seen : List Tree) (q : SequentCode) (s : State)
    (next : Then R) : Look R := do
  let (a, b, _) ← ifSome (equationOf G q.conclusion)
  if flexible E s a && flexible E s b then
    if (treeAt E s a).equal (treeAt E s b) then element E G n q s next else byKnown E G n q s next
  else if flexible E s a then do
    let (y, s) ← concludes E G G.symm q s
    let turned ← ifSome y.asks.head?
    equal E G n seen turned s fun p s => next (y.build [p]) s
  else
    (do let s ← ifSome (unify E a b s)
        itself E G n q s next)
    <|> (if n == 0 then failure else
      link E G n q s next
      <|> (if flexible E s b then failure else bridge E G n q s next)
      <|> (if n == 1 then failure else do
        let (x, s) ← concludes E G G.trans q s
        let [first, second] := x.asks | failure
        link E G (n - 1) first s fun p s => do
          let (_, m, _) ← ifSome (equationOf G first.conclusion)
          let m := treeAt E s m
          if flexible E s m || m.equal (treeAt E s a) || seen.any (·.equal m) then failure else
            equal E G (n - 1) (m :: seen) second s fun p' s => next (x.build [p, p']) s))

/-- Proves `a ≡ a : T`: from something known about `a`, or because its parts have types. -/
partial def itself {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R := do
  let (a, b, T) ← ifSome (equationOf G q.conclusion)
  let (S, s) := newTerm E G q.context s
  let q' : SequentCode := { q with conclusion := equationTree G a b S }
  let go (next : Then R) : Look R :=
    (firstOf (sources G q) fun x => do
      spend
      let (x, s) ← ifSome (x.use E q' s)
      let (l, r, _) ← ifSome (equationOf G x.gives)
      if flexible E s l || flexible E s r then failure else
        (do let s ← ifSome (unify E x.gives q'.conclusion s)
            proveAll E G n x.asks s fun ps s => next (x.build ps) s)
        <|> (if (treeAt E s l).equal (treeAt E s r) then failure else do
          -- There and back.
          let (y, s) ← concludes E G G.trans q' s
          let [first, second] := y.asks | failure
          let (z, s) ← concludes E G G.symm second s
          let turned ← ifSome z.asks.head?
          (do let s ← ifSome (unify E x.gives first.conclusion s)
              let s ← ifSome (unify E x.gives turned.conclusion s)
              proveAll E G n x.asks s fun ps s => next (y.build [x.build ps, z.build [x.build ps]]) s)
          <|> (do
            let (v, s) ← concludes E G G.symm first s
            let known ← ifSome v.asks.head?
            let s ← ifSome (unify E x.gives known.conclusion s)
            let (w, s) ← concludes E G G.symm turned s
            let again ← ifSome w.asks.head?
            let s ← ifSome (unify E x.gives again.conclusion s)
            proveAll E G n x.asks s fun ps s =>
              next (y.build [v.build [x.build ps], z.build [w.build [x.build ps]]]) s)))
    <|> (if n == 0 then failure else firstOf G.arrivals fun i => do
        -- There and back, from something that computes to it.
        spend
        let (x, s) ← ifSome (infer E i q.context q.hypotheses s)
        let (y, s) ← concludes E G G.trans q' s
        let [first, second] := y.asks | failure
        let s ← ifSome (unify E x.gives second.conclusion s)
        let (z, s) ← concludes E G G.symm first s
        let turned ← ifSome z.asks.head?
        let s ← ifSome (unify E x.gives turned.conclusion s)
        proveAll E G (n - 1) x.asks s fun ps s => next (y.build [z.build [x.build ps], x.build ps]) s)
    <|> congruent E G n q' s next
    <|> (if n == 0 then failure else firstOf (sources G q) fun x => do
        -- Something about any term of which another judgment is known.
        let (x, s) ← ifSome (x.use E q' s)
        let (l, r, _) ← ifSome (equationOf G x.gives)
        if !flexible E s l || !flexible E s r ||
            x.asks.all fun ask => (equationOf G ask.conclusion).isSome then failure else do
          spend
          let s' := s
          let s ← ifSome (unify E x.gives q'.conclusion s)
          unless isSupported E G q l x.asks s s' do failure
          proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s)
  go fun p s => coerce E G 4 p q' T s next

/-- Proves an equation of terms with the same operation by a congruence. -/
partial def congruent {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R := do
  let (a, _, _) ← ifSome (equationOf G q.conclusion)
  match operationAt E s a with
  | some (.unknown k) => do
      -- An unknown of the clause at an argument that is no variable, or at two arguments.
      let .node _ (.cons _ argument .nil) := rootAt E s a | failure
      let bare := match rootAt E s argument with
        | .idx _ => true
        | .node (.unknown i) .nil => G.first ≤ i && i < E.clause.unknowns.length
        | _ => false
      let (_, b, _) ← ifSome (equationOf G q.conclusion)
      if n == 0 || (bare && (treeAt E s a).equal (treeAt E s b)) then failure
      let (y, s) ← ifSome (infer E G.replacing q.context q.hypotheses s)
      let (l, _, _) ← ifSome (equationOf G y.gives)
      let .node (.unknown body) _ := l | failure
      let place := body - E.clause.unknowns.length
      let old ← ifSome s.terms[place]?
      let value : Tree := .node (.unknown k) (fieldsOf [.idx 0])
      let s := { s with terms := s.terms.set! place { old with value := some value } }
      let s ← ifSome (unify E y.gives q.conclusion s)
      proveAll E G (n - 1) y.asks s fun ps s => next (y.build ps) s
  | some (.operation k _) =>
      let rules := (G.congruences.filter (·.1 == k)).map (·.2)
      (firstOf rules fun i => do
        let (x, s) ← concludes E G i q s
        proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s)
      <|> (if !G.turned.contains k then failure else do
        let (y, s) ← concludes E G G.symm q s
        let ask ← ifSome y.asks.head?
        firstOf rules fun i => do
          let (x, s) ← concludes E G i ask s
          proveAll E G (n - 1) x.asks s fun ps s => next (y.build [x.build ps]) s)
  | _ => failure

/-- Proves `a ≡ b : T` without a term between: by a congruence, or because all terms of the type are equal. -/
partial def bridge {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R := do
  let (a, b, T) ← ifSome (equationOf G q.conclusion)
  let (S, s) := newTerm E G q.context s
  let q' : SequentCode := { q with conclusion := equationTree G a b S }
  let go (next : Then R) : Look R :=
    (firstOf (sources G q) fun x => do
      spend
      let (x, s) ← ifSome (x.use E q' s)
      let (l, r, _) ← ifSome (equationOf G x.gives)
      let again (ask : SequentCode) : Bool := match equationOf G ask.conclusion with
        | some (l', r', _) => (treeAt E s l').equal (treeAt E s l) && (treeAt E s r').equal (treeAt E s r)
        | none => false
      if x.asks.length ≤ 1 || !flexible E s l || !flexible E s r || x.asks.any again then failure else
        (do let s ← ifSome (unify E x.gives q'.conclusion s)
            proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s)
        <|> (do
            let (y, s) ← concludes E G G.symm q' s
            let turned ← ifSome y.asks.head?
            let s ← ifSome (unify E x.gives turned.conclusion s)
            proveAll E G (n - 1) x.asks s fun ps s => next (y.build [x.build ps]) s))
    <|> (if n == 0 || operationAt E s a != operationAt E s b then failure else congruent E G n q' s next)
    <|> (if n == 0 then failure else firstOf G.pairs fun i => do
        let (x, s) ← concludes E G i { q with conclusion := equationTree G a b T } s
        proveAll E G (n - 1) x.asks s fun ps s => do
          let s ← ifSome (unify E S T s)
          next (x.build ps) s)
  go fun p s => coerce E G 4 p q' T s next

/-- Proves `a ≡ b : T`, where `a` is known, by one link. -/
partial def link {R : Type} (E : Setting) (G : Guide) (n : Nat) (q : SequentCode) (s : State) (next : Then R)
    : Look R := do
  let (a, b, T) ← ifSome (equationOf G q.conclusion)
  let (S, s) := newTerm E G q.context s
  let q' : SequentCode := { q with conclusion := equationTree G a b S }
  let go (next : Then R) : Look R :=
    (firstOf (sources G q) fun x => do
      spend
      let (x, s) ← ifSome (x.use E q' s)
      let (l, r, _) ← ifSome (equationOf G x.gives)
      let turned : Look R := do
        let (y, s) ← ifSome (infer E G.symm q.context q.hypotheses s)
        let ask ← ifSome y.asks.head?
        let s ← ifSome (unify E x.gives ask.conclusion s)
        reach E G n ⟨y.gives, x.asks, fun ps => y.build [x.build ps]⟩ q' s next
      -- Something about any term of which another judgment is known.
      let chosen : Look R :=
        if !x.asks.any fun ask => (equationOf G ask.conclusion).isNone then failure else do
          let s ← ifSome (unify E x.gives q'.conclusion s)
          proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s
      match flexible E s l, flexible E s r with
      | false, false => reach E G n x q' s next <|> turned
      | false, true => reach E G n x q' s next
      | true, false => chosen <|> match x.asks.head?.bind fun ask => equationOf G ask.conclusion with
          | some (l, r, _) => do
              let s ← ifSome (unify E x.gives q'.conclusion s)
              let s ← ifSome (unify E l r s)
              proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s
          | none => turned
      | true, true => failure)
    <|> (firstOf G.computations fun i => do
        spend
        let (x, s) ← ifSome (infer E i q.context q.hypotheses s)
        reach E G n x q' s next)
    <|> (firstOf G.others fun i => do
        let (x, s) ← concludes E G i q' s
        proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s)
    <|> (if n ≤ 2 || !flexible E s b then failure else congruent E G 2 q' s next)
  (go fun p s => coerce E G 4 p q' T s next)
  <|> (if !closed E (treeAt E s T) || operationAt E s a == some (.operation G.function []) then failure else
      firstOf G.expansions fun i => do
    let (y, s) ← concludes E G G.symm q s
    let turned ← ifSome y.asks.head?
    let (x, s) ← concludes E G i turned s
    proveAll E G (n - 1) x.asks s fun ps s => next (y.build [x.build ps]) s)
  <|> (do
    -- A function with another domain than its type has.
    let .node (.operation i _) (.cons _ _ (.cons k body .nil)) := rootAt E s a | failure
    let .node (.operation j _) (.cons _ domain _) := rootAt E s T | failure
    if i != G.function || j != G.product || k != 1 then failure
    let s ← ifSome (unify E b (.node (.operation G.function []) (.cons 0 domain (.cons 1 body .nil))) s)
    let (y, s) ← concludes E G G.symm q s
    let ask ← ifSome y.asks.head?
    let (x, s) ← concludes E G G.functions ask s
    proveAll E G (n - 1) x.asks s fun ps s => next (y.build [x.build ps]) s)

/-- Proves `a ≡ b : S` by `x`, which gives an equation. If its left side is not `a`, then `a` is first made equal to it
by a congruence. -/
partial def reach {R : Type} (E : Setting) (G : Guide) (n : Nat) (x : Applied) (q : SequentCode) (s : State)
    (next : Then R) : Look R := do
  let (a, _, _) ← ifSome (equationOf G q.conclusion)
  let (l, _, _) ← ifSome (equationOf G x.gives)
  if !flexible E s l && operationAt E s l != operationAt E s a then failure else
    (do let s ← ifSome (unify E x.gives q.conclusion s)
        proveAll E G (n - 1) x.asks s fun ps s => next (x.build ps) s)
    <|> (if flexible E s l || (operationAt E s l).isNone || n ≤ 1 then failure else do
      let (y, s) ← concludes E G G.trans q s
      let [first, second] := y.asks | failure
      let s ← ifSome (unify E x.gives second.conclusion s)
      -- The premises whose terms are known, then the congruence, then the others.
      let rec go (left : List (SequentCode × Nat)) (reached : Option Draft) (done : List (Nat × Draft))
          (s : State) : Look R :=
        let one (q : SequentCode) (i : Nat) : Look R := prove E G (n - 1) q s fun p s =>
          go (left.filter fun x => x.2 != i) reached ((i, p) :: done) s
        match mostUrgent E G s left, reached with
        | some (q, i, u), none =>
            if u ≤ 2 then one q i else congruent E G (n - 1) first s fun p s => go left (some p) done s
        | none, none => congruent E G (n - 1) first s fun p s => go left (some p) done s
        | some (q, i, _), some _ => one q i
        | none, some p =>
            next (y.build [p, x.build ((done.toArray.qsort fun x y => x.1 < y.1).toList.map (·.2))]) s
      go x.asks.zipIdx none [] s)

/-- From `p`, a proof of the equation `q`, to the same equation at the type `T`, along what is known about types. If
nothing is unknown, then one way is enough. -/
partial def coerce {R : Type} (E : Setting) (G : Guide) (c : Nat) (p : Draft) (q : SequentCode) (T : Tree)
    (s : State) (next : Then R) :
    Look R := do
  let q := goalAt E s q
  let T := treeAt E s T
  if closed E q.conclusion then do
    let (_, _, S) ← ifSome (equationOf G q.conclusion)
    if closed E T then do
      let (p, s) ← nearest (R := Draft × State) E G false c [(p, q, s)] [S] T (fun p s => pure (p, s))
        <|> nearest E G true c [(p, q, s)] [S] T fun p s => pure (p, s)
      next p s
    else nearest E G false c [(p, q, s)] [S] T next
  else along E G c p q T s next

/-- The ways to the type `T` from equations without unknowns, the shortest first. `seen` are the types where a way has
been. If `all` is true, then the last step may use something that has further premises with unknowns. -/
partial def nearest {R : Type} (E : Setting) (G : Guide) (all : Bool) (c : Nat)
    (front : List (Draft × SequentCode × State))
    (seen : List Tree) (T : Tree) (next : Then R) : Look R :=
  (firstOf front fun (p, q, s) => do
    let (_, _, S) ← ifSome (equationOf G q.conclusion)
    let s ← ifSome (unify E S T s)
    next p s)
  <|> (if c == 0 || front.isEmpty then failure else
    (firstOf front fun (p, q, s) => do
      let (p, s) ← toUniverse E G p q T s fun y s => do
        let [ask] := y.asks | failure
        prove (R := Draft × State) E G 3 ask s fun p s => pure (p, s)
      next p s)
    <|> (if !closed E T then failure else firstOf front fun (p, q, s) => oneType E G all p q T s next)
    <|> (firstOf front fun (p, q, s) => do
      let (p, s) ← sameProduct E G p q T s
      next p s)
    <|> (do
      let mut new : List (Draft × SequentCode × State) := []
      let mut seen := seen
      for (p, q, s) in front do
        let (a, b, _) ← ifSome (equationOf G q.conclusion)
        let (U, s) := newTerm E G q.context s
        for (p', s') in ← collect fun next => oneType E G false p q U s next do
          let Y := treeAt E s' U
          unless seen.any (·.equal Y) || !closed E Y do
            seen := Y :: seen
            new := new ++ [(p', { q with conclusion := equationTree G a b Y }, s')]
      nearest E G all (c - 1) new seen T next))

/-- The same if something is unknown: every way is a choice. -/
partial def along {R : Type} (E : Setting) (G : Guide) (c : Nat) (p : Draft) (q : SequentCode) (T : Tree)
    (s : State) (next : Then R) :
    Look R := do
  let (a, b, S) ← ifSome (equationOf G q.conclusion)
  (do let s ← ifSome (unify E S T s)
      next p s)
  <|> (if c == 0 || flexible E s S then failure else do
    let (U, s) := newTerm E G q.context s
    oneType E G false p q U s fun p s =>
      if (treeAt E s U).equal (treeAt E s S) then failure else
        along E G (c - 1) p { q with conclusion := equationTree G a b U } T s next)

/-- From `p`, a proof of the equation `q` between terms of a universe, to the universe `T`, if the levels are equal. -/
partial def toUniverse (E : Setting) (G : Guide) (p : Draft) (q : SequentCode) (T : Tree) (s : State)
    (levels : Applied → State → Look (Draft × State)) : Look (Draft × State) := do
  let (a, b, S) ← ifSome (equationOf G q.conclusion)
  if operationAt E s S != some (.operation G.sort []) || operationAt E s T != some (.operation G.sort []) then failure
  let (z, s) ← ifSome (infer E G.conversion q.context q.hypotheses s)
  let [types, terms] := z.asks | failure
  let s ← ifSome (unify E terms.conclusion q.conclusion s)
  let s ← ifSome (unify E z.gives (equationTree G a b T) s)
  let (y, s) ← concludes E G G.sorts types s
  let (l, s) ← levels y s
  return (z.build [y.build [l], p], s)

/-- From `p`, a proof of the equation `q` between functions, to the type `T`, if this is a product with equal parts. -/
partial def sameProduct (E : Setting) (G : Guide) (p : Draft) (q : SequentCode) (T : Tree) (s : State) :
    Look (Draft × State) := do
  let (a, b, S) ← ifSome (equationOf G q.conclusion)
  let product (S : Tree) : Bool := operationAt E s S == some (.operation G.product [])
  let unknown (S : Tree) : Bool := match operationAt E s S with
    | some (.unknown _) => true
    | _ => false
  if (!product S || !product T) && !(unknown S && operationAt E s S == operationAt E s T) then failure
  let (z, s) ← ifSome (infer E G.conversion q.context q.hypotheses s)
  let [types, terms] := z.asks | failure
  let s ← ifSome (unify E terms.conclusion q.conclusion s)
  let s ← ifSome (unify E z.gives (equationTree G a b T) s)
  congruent (R := Draft × State) E G 3 types s fun p' s => pure (z.build [p', p], s)

/-- From `p`, a proof of the equation `q`, to the same equation at the type `T`, by one thing that is known. If `all` is
false, then its further premises must not have unknowns. -/
partial def oneType {R : Type} (E : Setting) (G : Guide) (all : Bool) (p : Draft) (q : SequentCode) (T : Tree)
    (s : State) (next : Then R) :
    Look R := do
  let (_, _, S) ← ifSome (equationOf G q.conclusion)
  (firstOf (sources G q) fun x => do
    spend
    let (x, s) ← ifSome (x.use E q s)
    let (l, r, Y) ← ifSome (equationOf G x.gives)
    if flexible E s l && flexible E s r then do
      -- What is equal at the type `S` is equal at the type `Y`.
      let l := treeAt E s l
      let r := treeAt E s r
      let i ← ifSome (x.asks.findIdx? fun ask => match equationOf G ask.conclusion with
        | some (l', r', _) => (treeAt E s l').equal l && (treeAt E s r').equal r
        | none => false)
      let ask ← ifSome x.asks[i]?
      let s ← ifSome (unify E ask.conclusion q.conclusion s)
      let s ← ifSome (unify E Y T s)
      let others := x.asks.eraseIdx i
      if !all && others.any (fun ask => !closedGoal E (goalAt E s ask)) then failure else
        proveAll E G 3 others s fun ps s => next (x.build (ps.take i ++ p :: ps.drop i)) s
    else if operationAt E s Y != some (.operation G.sort []) then failure else
      -- An equation of types.
      let convert (x : Applied) (s : State) : Look R := do
        let (z, s) ← ifSome (infer E G.conversion q.context q.hypotheses s)
        let [types, terms] := z.asks | failure
        let s ← ifSome (unify E terms.conclusion q.conclusion s)
        let s ← ifSome (unify E types.conclusion x.gives s)
        let (_, _, Y) ← ifSome (equationOf G z.gives)
        let s ← ifSome (unify E Y T s)
        proveAll E G 2 x.asks s fun ps s => next (z.build [x.build ps, p]) s
      convert x s
      <|> (do
        let (y, s) ← ifSome (infer E G.symm q.context q.hypotheses s)
        let turned ← ifSome y.asks.head?
        let s ← ifSome (unify E x.gives turned.conclusion s)
        convert ⟨y.gives, x.asks, fun ps => y.build [x.build ps]⟩ s))
  <|> (if operationAt E s S != some (.operation G.sort []) then failure else
    firstOf G.facts fun (j, f) => if j != G.level then failure else do
      -- Two universes with equal levels.
      let (m, s) := newTerms E q.context [([], G.levels)] s
      let U : Tree := .node (.operation G.sort []) (.cons 0 (m.head?.getD (.idx 0)) .nil)
      let (p, s) ← toUniverse E G p q U s fun y s => do
        let [ask] := y.asks | failure
        spend
        let (x, s) ← ifSome (use E q.context q.hypotheses f s)
        (do let s ← ifSome (unify E x.gives ask.conclusion s)
            let (ps, s) ← proveAll (R := List Draft × State) E G 2 x.asks s fun ps s => pure (ps, s)
            return (x.build ps, s))
        <|> (do
            let (w, s) ← concludes E G G.levelSymm ask s
            let turned ← ifSome w.asks.head?
            let s ← ifSome (unify E x.gives turned.conclusion s)
            let (ps, s) ← proveAll (R := List Draft × State) E G 2 x.asks s fun ps s => pure (ps, s)
            return (w.build [x.build ps], s))
      let s ← ifSome (unify E U T s)
      next p s)
end

end

/-- **Looks for a proof of a clause** from the inferences of `T`, up to the depth `n` and with at most so many steps.
The judgments `further` may be asked although nothing is known of them. What is remembered comes back as well. -/
def attempt (T : DefinitionCode) (R : Reasoning) (G : Guide) (further : List Nat) (n steps : Nat) (c : InferenceCode) :
    Option Reasoning.Proof × Memory :=
  let E : Setting := ⟨T, c, ⟨T.inferences.length, 0, 0, 0, [], [], []⟩, []⟩
  let G := { G with
    first := c.unknowns.length, firstPremises := c.premises.length
    allComputations := G.computations, allExpansions := G.expansions, allOthers := G.others }
  (settled R further E G n c false).run { steps }

end Mettapedia.Tools.ProofsByCases
