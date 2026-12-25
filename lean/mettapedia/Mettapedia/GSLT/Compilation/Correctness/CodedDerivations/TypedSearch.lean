module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Search
public import Std.Data.HashMap

/-!
# Finding derivations of typed equations

`derivation?` looks for derivations where equality is a congruence without types. In a dependent type theory an equation
has a type, `a ≡ b : T`, and the type of an application depends on the argument. This file has a second program for such
a logic, `typedDerivation?`. Nothing is claimed about it: a derivation that it finds is checked like any other.

An equation is proved by a chain of *links*. A link is something that is known, read from left to right or back, or an
inference that computes at the root. Either may be used although its left side is not there yet: then it is reached by a
congruence. Each link has a type of its own, and the type is changed along what is known about types until it is the
wanted one. From both sides of an equation all terms are collected that are reached by links, until the two collections
have a common term, or two terms that are equal by a congruence.

Of several goals one is taken first whose terms are known. A goal without unknowns is proved only once, and it is
remembered whether that was possible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TypedSearch

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill supplied children)
open Search (Setting State Fact Guide Applied derivationsOf fieldsOf openAt rootAt treeAt unify infer use complete
  derivationAt judgmentNumber schemeNumber concluding operationAt isKnown newTerms)

/-- What the search is told about a table: numbers of judgments and operations, and places of inferences. -/
structure TypedGuide where
  /-- `a ≡ b : T`. -/
  relation : Nat
  /-- `x ∈ A`, which gives `x ≡ x : A` by the inference `reading`. -/
  entry : Nat
  reading : Nat
  /-- `x := v : A`, which gives `x ≡ v : A` by the inference `unfolding`. -/
  value : Nat
  unfolding : Nat
  /-- `a ≡ b : T |- b ≡ a : T`, with the unknowns `a`, `b`, `T` in this order. -/
  symm : Nat
  /-- `a ≡ b : T, b ≡ c : T |- a ≡ c : T`, with the unknowns `a`, `b`, `c`, `T` in this order. -/
  trans : Nat
  /-- `A ≡ B : Sort u, e ≡ f : A |- e ≡ f : B`. -/
  conversion : Nat
  /-- The operation of universes, and the inference by which equal levels give equal universes. -/
  sort : Nat
  sorts : Nat
  /-- `l ≈ m` for levels, its symmetry, and the sort of levels. -/
  level : Nat
  levelSymm : Nat
  levels : SortCode
  /-- The operations of functions and of their types, and the congruence of functions. -/
  function : Nat
  product : Nat
  functions : Nat
  /-- The sort of the terms. -/
  expression : SortCode
  /-- For an operation the inferences by which equal arguments give equal terms. -/
  congruences : List (Nat × Nat)
  /-- Inferences whose left side computes to the right side. -/
  computations : List Nat
  /-- Inferences whose right side is a variable. They are used from right to left as well. -/
  expansions : List Nat
  /-- Inferences by which any two terms of a type are equal. -/
  pairs : List Nat
  /-- Inferences whose sides are given by their premises. -/
  others : List Nat
  /-- Inferences that are not used for goals that are no equations. -/
  excluded : List Nat
  /-- The operations whose congruence has the type of the left side, so that it is also used from right to left. -/
  turned : List Nat
  /-- Judgments that stand among the hypotheses of a goal. -/
  assumed : List Nat
  /-- Terms through which the equations of a clause are proved, from the left side to the right side. -/
  through : List Tree := []
  /-- The computations whose right side can be any term. -/
  arrivals : List Nat := []

/-! ## The search as a program -/

mutual
partial def treeHash : Tree → UInt64
  | .idx i => mixHash 7 (hash i)
  | .node h fields => mixHash (headHash h) (fieldsHash fields)

partial def fieldsHash : Fields HeadCode → UInt64
  | .nil => 11
  | .cons n t rest => mixHash (mixHash (hash n) (treeHash t)) (fieldsHash rest)

partial def headHash : HeadCode → UInt64
  | .operation i _ => mixHash 1 (hash i)
  | .unknown i => mixHash 2 (hash i)
  | .judgment i _ => mixHash 3 (hash i)
  | _ => 5
end

def sequentHash (q : SequentCode) : UInt64 :=
  q.hypotheses.foldl (fun h t => mixHash h (treeHash t)) (mixHash (hash q.context.length) (treeHash q.conclusion))

def sameTrees : List Tree → List Tree → Bool
  | [], [] => true
  | t :: ts, u :: us => t.equal u && sameTrees ts us
  | _, _ => false

def sameSequent (q r : SequentCode) : Bool :=
  q.conclusion.equal r.conclusion && sameTrees q.hypotheses r.hypotheses && SortCode.sameAll q.context r.context

/-- What is remembered of a goal without unknowns: a derivation, or that there is none with chains of at most `limit`
links, or that the goal is just being looked for. `cost` is the number of steps. -/
structure Known where
  goal : SequentCode
  limit : Nat
  result : Option Derivation
  cost : Nat

/-- What the search remembers: the number of steps that are left, results that are being collected, and the goals
without unknowns. -/
structure Memory where
  steps : Nat
  results : List (Derivation × State) := []
  goals : Std.HashMap UInt64 (List Known) := {}

abbrev Look (A : Type) := OptionT (StateM Memory) A

instance {A : Type} : Inhabited (Look A) := ⟨failure⟩

def ifSome {A : Type} (x : Option A) : Look A := OptionT.mk (pure x)

/-- Takes one step, if there is one left. -/
def spend : Look Unit := do
  let m ← get
  if m.steps == 0 then failure else set { m with steps := m.steps - 1 }

def firstOf {A B : Type} (as : List A) (f : A → Look B) : Look B := as.foldr (fun a rest => f a <|> rest) failure

/-- What comes after a goal is proved, for any kind of result. -/
abbrev Then (R : Type) := Derivation → State → Look R

abbrev ThenAll (R : Type) := List Derivation → State → Look R

/-- All results of a part of the search. -/
def collect (part : Then Unit → Look Unit) : Look (List (Derivation × State)) := do
  let before := (← get).results
  modify fun m => { m with results := [] }
  (part fun p s => do
    modify fun m => { m with results := (p, s) :: m.results }
    failure) <|> pure ()
  let all := (← get).results.reverse
  modify fun m => { m with results := before }
  return all

variable (E : Setting) (G : TypedGuide)

/-- The two sides and the type of an equation. -/
def equationOf (t : Tree) : Option (Tree × Tree × Tree) := match t with
  | .node (.judgment i _) (.cons _ a (.cons _ b (.cons _ T .nil))) => if i == G.relation then some (a, b, T) else none
  | _ => none

def equationTree (a b T : Tree) : Tree := .node (.judgment G.relation []) (fieldsOf [a, b, T])

def transitive (a b c T : Tree) (p p' : Derivation) : Derivation :=
  .step (.inference G.trans [] [a, b, c, T]) (derivationsOf [p, p'])

def reversed (a b T : Tree) (p : Derivation) : Derivation := .step (.inference G.symm [] [a, b, T]) (derivationsOf [p])

/-- Whether a tree is an unknown of the search. -/
def flexible (s : State) (t : Tree) : Bool := !isKnown E s t

mutual
/-- Whether a tree has no unknowns of the search. The tree is written with everything that is known. -/
partial def closed : Tree → Bool
  | .idx _ => true
  | .node h fields => (openAt E h).isNone && closedFields fields

partial def closedFields : Fields HeadCode → Bool
  | .nil => true
  | .cons _ t rest => closed t && closedFields rest
end

/-! ## What is known -/

/-- An equation that is known: a hypothesis, a fact about the clause, or what an inference says of one of them. -/
inductive Source where
  | hypothesis (place : Nat)
  | fact (of : Fact)
  | through (inference : Nat) (of : Source)

instance : Inhabited Source := ⟨.hypothesis 0⟩

partial def Source.use (q : SequentCode) : Source → State → Option (Applied × State)
  | .hypothesis i, s => q.hypotheses[i]?.map fun h => (⟨h, [], fun _ => .hypothesis i⟩, s)
  | .fact f, s => Search.use E q.context q.hypotheses f s
  | .through i x, s => do
      let (y, s) ← x.use q s
      let (z, s) ← infer E i q.context q.hypotheses s
      let ask ← z.asks.head?
      let s ← unify E ask.conclusion y.gives s
      some (⟨z.gives, y.asks, fun ps => z.build [y.build ps]⟩, s)

/-- The equations that are known in a sequent. -/
def sources (q : SequentCode) : List Source :=
  let equations (j : Nat) (x : Source) : Option Source :=
    if j == G.relation then some x
    else if j == G.entry then some (.through G.reading x)
    else if j == G.value then some (.through G.unfolding x) else none
  (q.hypotheses.zipIdx.filterMap fun (h, i) => (judgmentNumber h).bind fun j => equations j (.hypothesis i)) ++
    E.facts.filterMap fun (j, f) => equations j (.fact f)

/-- A new unknown term in a context. -/
def newTerm (Γ : List SortCode) (s : State) : Tree × State :=
  let (ts, s) := newTerms E Γ [([], G.expression)] s
  (ts.head?.getD (.idx 0), s)

/-- The goal with everything that is known. -/
def goalAt (s : State) (q : SequentCode) : SequentCode :=
  { q with hypotheses := q.hypotheses.map (treeAt E s), conclusion := treeAt E s q.conclusion }

def closedGoal (q : SequentCode) : Bool := closed E q.conclusion && q.hypotheses.all (closed E)

/-- How soon a goal should be proved: the smaller the number, the sooner. Goals without unknowns come first, then what
only facts can say, then equations of which one side is known, then judgments with definitions, and last what has only
unknown terms. -/
def urgency (s : State) (q : SequentCode) : Nat :=
  let q := goalAt E s q
  if closedGoal E q then 0 else match equationOf G q.conclusion with
    | some (a, b, _) => if flexible E s a && flexible E s b then 5 else 2
    | none => match q.conclusion with
      | .node (.judgment i _) (.cons _ a _) =>
          if i == G.entry || i == G.value then if flexible E s a then 4 else 1
          else if (concluding E i true).isEmpty then 1 else 3
      | _ => 3

/-- The goal that should be proved first, and how soon. -/
def mostUrgent (s : State) (left : List (SequentCode × Nat)) : Option (SequentCode × Nat × Nat) :=
  left.foldl (fun best x =>
    let u := urgency E G s x.1
    match best with
    | some (_, _, v) => if u < v then some (x.1, x.2, u) else best
    | none => some (x.1, x.2, u)) none

/-- The inference `i`, whose conclusion is the goal. -/
def concludes (i : Nat) (q : SequentCode) (s : State) : Look (Applied × State) := do
  spend
  let (x, s) ← ifSome (infer E i q.context q.hypotheses s)
  let s ← ifSome (unify E x.gives q.conclusion s)
  return (x, s)

/-- A derivation without unknowns. -/
def finished (p : Derivation) (s : State) : Option Derivation := (complete E s).map fun s => derivationAt E s p

mutual
/-- Proves goals, first those whose terms are known. -/
partial def proveAll {R : Type} (n : Nat) (qs : List SequentCode) (s : State) (next : ThenAll R) : Look R :=
  let rec go (left : List (SequentCode × Nat)) (done : List (Nat × Derivation)) (s : State) : Look R :=
    match mostUrgent E G s left with
    | none => next ((done.toArray.qsort fun x y => x.1 < y.1).toList.map (·.2)) s
    | some (q, i, _) => prove n q s fun p s => go (left.filter fun x => x.2 != i) ((i, p) :: done) s
  go qs.zipIdx [] s

/-- Proves a goal. If it has no unknowns, then one proof is enough. -/
partial def prove {R : Type} (n : Nat) (q : SequentCode) (s : State) (next : Then R) : Look R := do
  let q := goalAt E s q
  if closedGoal E q then
    let p ← settled n q
    next p s
  else if (equationOf G q.conclusion).isSome then equal n [] q s next else other n q s next

/-- Proves a goal without unknowns, or remembers that this was not possible. -/
partial def settled (n : Nat) (q : SequentCode) : Look Derivation := do
  let key := sequentHash q
  let same := ((← get).goals.getD key []).filter fun x => sameSequent x.goal q
  match same.find? fun x => x.result.isSome || n ≤ x.limit with
  | some x => ifSome x.result
  | none =>
    let failed := same.foldl (fun k x => max k (x.limit + 1)) 0
    let part : Look Derivation := firstOf ((List.range (n + 1)).drop failed) fun n =>
      match equationOf G q.conclusion with
        | some (a, b, T) => if a.equal b then first (itself n q {}) else meet n q a b T
        | none => first (other n q {})
    let before := (← get).steps
    modify fun m => { m with goals := m.goals.insert key (⟨q, n, none, 0⟩ :: m.goals.getD key []) }
    let result ← OptionT.lift part.run
    let now : Known := ⟨q, n, result, before - (← get).steps⟩
    modify fun m => { m with
      goals := m.goals.insert key (now :: (m.goals.getD key []).filter fun x => !sameSequent x.goal q) }
    ifSome result

/-- The first result of a part of the search, without unknowns. -/
partial def first (part : Then Derivation → Look Derivation) : Look Derivation :=
  part fun p s => ifSome (finished E p s)

/-- Proves a goal that is no equation. -/
partial def other {R : Type} (n : Nat) (q : SequentCode) (s : State) (next : Then R) : Look R :=
  (firstOf q.hypotheses.zipIdx fun (h, i) => do
    let s ← ifSome (unify E h q.conclusion s)
    next (.hypothesis i) s)
  <|> (firstOf E.facts fun (j, f) => if judgmentNumber q.conclusion != some j then failure else do
    spend
    let (x, s) ← ifSome (use E q.context q.hypotheses f s)
    let s ← ifSome (unify E x.gives q.conclusion s)
    if x.asks.isEmpty then next (x.build []) s else
      if n == 0 then failure else proveAll (n - 1) x.asks s fun ps s => next (x.build ps) s)
  <|> (match judgmentNumber q.conclusion with
    | none => failure
    | some j =>
      let attempt (n i : Nat) : Look R := do
        let (x, s) ← concludes E i q s
        proveAll n x.asks s fun ps s => next (x.build ps) s
      match concluding E j true with
      | [] => if n == 0 then failure else
          firstOf ((concluding E j false).filter fun i => !G.excluded.contains i) (attempt (n - 1))
      | definitions => firstOf definitions fun i =>
          -- A judgment with unknowns is replaced by its definition only if that is a single judgment.
          let single := (E.table.inferences[i]?).any fun r => r.premises.length ≤ 1
          if single || closedGoal E (goalAt E s q) then attempt n i else failure)

/-- Proves `a ≡ b : T`, where nothing is unknown. `lefts` are the terms that `a` is equal to, with proofs, and `rights`
those of `b`. -/
partial def meet (n : Nat) (q : SequentCode) (a b T : Tree) : Look Derivation := do
  let toLeft (x : Tree × Option Derivation) (y : Tree) (p : Derivation) : Derivation := match x.2 with
    | none => p
    | some p' => transitive G a x.1 y T p' p
  let toRight (x : Tree) (y : Tree × Option Derivation) (p : Derivation) : Derivation := match y.2 with
    | none => p
    | some p' => transitive G x y.1 b T p (reversed G b y.1 T p')
  let join (lefts rights : List (Tree × Option Derivation)) : Option Derivation :=
    lefts.findSome? fun x => (rights.find? fun y => x.1.equal y.1).bind fun y => match x.2, y.2 with
      | none, none => none
      | some p, none => some p
      | none, some p => some (reversed G b y.1 T p)
      | some p, some p' => some (transitive G a x.1 b T p (reversed G b y.1 T p'))
  let grow (old new : List (Tree × Option Derivation)) (root : Tree) : Look (List (Tree × Option Derivation)) := do
    let mut out : List (Tree × Option Derivation) := []
    for x in new do
      for (y, p) in ← reached n q x.1 T do
        unless old.any (·.1.equal y) || out.any (·.1.equal y) do
          out := out ++ [(y, some (match x.2 with
            | none => p
            | some p' => transitive G root x.1 y T p' p))]
    return out
  let bridged (lefts rights : List (Tree × Option Derivation)) : Look Derivation :=
    firstOf lefts fun x => firstOf rights fun y => do
      let p ← first (bridge n { q with conclusion := equationTree G x.1 y.1 T } {})
      return toRight a y (toLeft x y.1 p)
  let rec round (k : Nat) (lefts rights newLefts newRights : List (Tree × Option Derivation)) : Look Derivation := do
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
  let rec stations (x : Tree) : List Tree → Look Derivation
    | [] => settled n { q with conclusion := equationTree G x b T }
    | y :: rest => do
        let p ← settled n { q with conclusion := equationTree G x y T }
        let p' ← stations y rest
        return transitive G x y b T p p'
  let isStation := G.through.any fun y => y.equal a || y.equal b
  (if G.through.isEmpty || !q.context.isEmpty || isStation then failure else stations a G.through)
  <|> round (n + 2) [(a, none)] [(b, none)] [(a, none)] [(b, none)]

/-- The terms that `a` is equal to at the type `T` by one link. -/
partial def reached (n : Nat) (q : SequentCode) (a T : Tree) : Look (List (Tree × Derivation)) := do
  let (m, s) := newTerm E G q.context {}
  let all ← collect fun next => link n { q with conclusion := equationTree G a m T } s next
  return all.foldl (fun out (p, s) => match complete E s with
    | none => out
    | some s =>
      let y := treeAt E s m
      if y.equal a || out.any (·.1.equal y) then out else out ++ [(y, derivationAt E s p)]) []

/-- Proves an equation of two unknown terms, only by what is known of two terms. -/
partial def known {R : Type} (n : Nat) (q : SequentCode) (s : State) (next : Then R) : Look R := do
  let (a, b, T) ← ifSome (equationOf G q.conclusion)
  let (S, s) := newTerm E G q.context s
  let q' : SequentCode := { q with conclusion := equationTree G a b S }
  firstOf (sources E G q) fun x => do
    spend
    let (x, s) ← ifSome (x.use E q s)
    let s ← ifSome (unify E x.gives q'.conclusion s)
    if flexible E s a || flexible E s b then failure else
      proveAll (n - 1) x.asks s fun ps s => coerce 4 (x.build ps) q' T s next

/-- Proves `a ≡ a : T` for an unknown term `a`: a variable that has this type, or a term of which something is known. -/
partial def element {R : Type} (n : Nat) (q : SequentCode) (s : State) (next : Then R) : Look R :=
  (firstOf (sources E G q) fun x => match x with
    | .hypothesis _ | .through _ (.hypothesis _) => do
        let (x, s) ← ifSome (x.use E q s)
        let s ← ifSome (unify E x.gives q.conclusion s)
        next (x.build []) s
    | _ => failure)
  <|> (if n == 0 then failure else known (n - 1) q s next)

/-- Proves an equation with unknowns. `seen` are the terms where the chain has been. -/
partial def equal {R : Type} (n : Nat) (seen : List Tree) (q : SequentCode) (s : State) (next : Then R) : Look R := do
  let (a, b, _) ← ifSome (equationOf G q.conclusion)
  if flexible E s a && flexible E s b then
    if (treeAt E s a).equal (treeAt E s b) then element n q s next else known n q s next
  else if flexible E s a then do
    let (y, s) ← concludes E G.symm q s
    let turned ← ifSome y.asks.head?
    equal n seen turned s fun p s => next (y.build [p]) s
  else
    (do let s ← ifSome (unify E a b s)
        itself n q s next)
    <|> (if n == 0 then failure else
      link n q s next
      <|> (if flexible E s b then failure else bridge n q s next)
      <|> (if n == 1 then failure else do
        let (x, s) ← concludes E G.trans q s
        let [first, second] := x.asks | failure
        link (n - 1) first s fun p s => do
          let (_, m, _) ← ifSome (equationOf G first.conclusion)
          let m := treeAt E s m
          if flexible E s m || m.equal (treeAt E s a) || seen.any (·.equal m) then failure else
            equal (n - 1) (m :: seen) second s fun p' s => next (x.build [p, p']) s))

/-- Proves `a ≡ a : T`: from something known about `a`, or because its parts have types. -/
partial def itself {R : Type} (n : Nat) (q : SequentCode) (s : State) (next : Then R) : Look R := do
  let (a, b, T) ← ifSome (equationOf G q.conclusion)
  let (S, s) := newTerm E G q.context s
  let q' : SequentCode := { q with conclusion := equationTree G a b S }
  let go (next : Then R) : Look R :=
    (firstOf (sources E G q) fun x => do
      spend
      let (x, s) ← ifSome (x.use E q' s)
      let (l, r, _) ← ifSome (equationOf G x.gives)
      if flexible E s l || flexible E s r then failure else
        (do let s ← ifSome (unify E x.gives q'.conclusion s)
            proveAll n x.asks s fun ps s => next (x.build ps) s)
        <|> (if (treeAt E s l).equal (treeAt E s r) then failure else do
          -- There and back.
          let (y, s) ← concludes E G.trans q' s
          let [first, second] := y.asks | failure
          let (z, s) ← concludes E G.symm second s
          let turned ← ifSome z.asks.head?
          (do let s ← ifSome (unify E x.gives first.conclusion s)
              let s ← ifSome (unify E x.gives turned.conclusion s)
              proveAll n x.asks s fun ps s => next (y.build [x.build ps, z.build [x.build ps]]) s)
          <|> (do
            let (v, s) ← concludes E G.symm first s
            let known ← ifSome v.asks.head?
            let s ← ifSome (unify E x.gives known.conclusion s)
            let (w, s) ← concludes E G.symm turned s
            let again ← ifSome w.asks.head?
            let s ← ifSome (unify E x.gives again.conclusion s)
            proveAll n x.asks s fun ps s =>
              next (y.build [v.build [x.build ps], z.build [w.build [x.build ps]]]) s)))
    <|> (if n == 0 then failure else firstOf G.arrivals fun i => do
        -- There and back, from something that computes to it.
        spend
        let (x, s) ← ifSome (infer E i q.context q.hypotheses s)
        let (y, s) ← concludes E G.trans q' s
        let [first, second] := y.asks | failure
        let s ← ifSome (unify E x.gives second.conclusion s)
        let (z, s) ← concludes E G.symm first s
        let turned ← ifSome z.asks.head?
        let s ← ifSome (unify E x.gives turned.conclusion s)
        proveAll (n - 1) x.asks s fun ps s => next (y.build [z.build [x.build ps], x.build ps]) s)
    <|> congruent n q' s next
  go fun p s => coerce 4 p q' T s next

/-- Proves an equation of terms with the same operation by a congruence. -/
partial def congruent {R : Type} (n : Nat) (q : SequentCode) (s : State) (next : Then R) : Look R := do
  let (a, _, _) ← ifSome (equationOf G q.conclusion)
  match operationAt E s a with
  | some (.operation k _) =>
      let rules := (G.congruences.filter (·.1 == k)).map (·.2)
      (firstOf rules fun i => do
        let (x, s) ← concludes E i q s
        proveAll (n - 1) x.asks s fun ps s => next (x.build ps) s)
      <|> (if !G.turned.contains k then failure else do
        let (y, s) ← concludes E G.symm q s
        let ask ← ifSome y.asks.head?
        firstOf rules fun i => do
          let (x, s) ← concludes E i ask s
          proveAll (n - 1) x.asks s fun ps s => next (y.build [x.build ps]) s)
  | _ => failure

/-- Proves `a ≡ b : T` without a term between: by a congruence, or because all terms of the type are equal. -/
partial def bridge {R : Type} (n : Nat) (q : SequentCode) (s : State) (next : Then R) : Look R := do
  let (a, b, T) ← ifSome (equationOf G q.conclusion)
  let (S, s) := newTerm E G q.context s
  let q' : SequentCode := { q with conclusion := equationTree G a b S }
  let go (next : Then R) : Look R :=
    (firstOf (sources E G q) fun x => do
      spend
      let (x, s) ← ifSome (x.use E q' s)
      let (l, r, _) ← ifSome (equationOf G x.gives)
      let again (ask : SequentCode) : Bool := match equationOf G ask.conclusion with
        | some (l', r', _) => (treeAt E s l').equal (treeAt E s l) && (treeAt E s r').equal (treeAt E s r)
        | none => false
      if x.asks.length ≤ 1 || !flexible E s l || !flexible E s r || x.asks.any again then failure else
        let s ← ifSome (unify E x.gives q'.conclusion s)
        proveAll (n - 1) x.asks s fun ps s => next (x.build ps) s)
    <|> (if n == 0 || operationAt E s a != operationAt E s b then failure else congruent n q' s next)
    <|> (if n == 0 then failure else firstOf G.pairs fun i => do
        let (x, s) ← concludes E i { q with conclusion := equationTree G a b T } s
        proveAll (n - 1) x.asks s fun ps s => do
          let s ← ifSome (unify E S T s)
          next (x.build ps) s)
  go fun p s => coerce 4 p q' T s next

/-- Proves `a ≡ b : T`, where `a` is known, by one link. -/
partial def link {R : Type} (n : Nat) (q : SequentCode) (s : State) (next : Then R) : Look R := do
  let (a, b, T) ← ifSome (equationOf G q.conclusion)
  let (S, s) := newTerm E G q.context s
  let q' : SequentCode := { q with conclusion := equationTree G a b S }
  let go (next : Then R) : Look R :=
    (firstOf (sources E G q) fun x => do
      spend
      let (x, s) ← ifSome (x.use E q' s)
      let (l, r, _) ← ifSome (equationOf G x.gives)
      let turned : Look R := do
        let (y, s) ← ifSome (infer E G.symm q.context q.hypotheses s)
        let ask ← ifSome y.asks.head?
        let s ← ifSome (unify E x.gives ask.conclusion s)
        reach n ⟨y.gives, x.asks, fun ps => y.build [x.build ps]⟩ q' s next
      match flexible E s l, flexible E s r with
      | false, false => reach n x q' s next <|> turned
      | false, true => reach n x q' s next
      | true, false => match x.asks.head?.bind fun ask => equationOf G ask.conclusion with
          | some (l, r, _) => do
              let s ← ifSome (unify E x.gives q'.conclusion s)
              let s ← ifSome (unify E l r s)
              proveAll (n - 1) x.asks s fun ps s => next (x.build ps) s
          | none => turned
      | true, true => failure)
    <|> (firstOf G.computations fun i => do
        spend
        let (x, s) ← ifSome (infer E i q.context q.hypotheses s)
        reach n x q' s next)
    <|> (firstOf G.others fun i => do
        let (x, s) ← concludes E i q' s
        proveAll (n - 1) x.asks s fun ps s => next (x.build ps) s)
    <|> (if n ≤ 2 || !flexible E s b then failure else congruent 2 q' s next)
  (go fun p s => coerce 4 p q' T s next)
  <|> (if !closed E (treeAt E s T) || operationAt E s a == some (.operation G.function []) then failure else
      firstOf G.expansions fun i => do
    let (y, s) ← concludes E G.symm q s
    let turned ← ifSome y.asks.head?
    let (x, s) ← concludes E i turned s
    proveAll (n - 1) x.asks s fun ps s => next (y.build [x.build ps]) s)
  <|> (do
    -- A function with another domain than its type has.
    let .node (.operation i _) (.cons _ _ (.cons k body .nil)) := rootAt E s a | failure
    let .node (.operation j _) (.cons _ domain _) := rootAt E s T | failure
    if i != G.function || j != G.product || k != 1 then failure
    let s ← ifSome (unify E b (.node (.operation G.function []) (.cons 0 domain (.cons 1 body .nil))) s)
    let (y, s) ← concludes E G.symm q s
    let ask ← ifSome y.asks.head?
    let (x, s) ← concludes E G.functions ask s
    proveAll (n - 1) x.asks s fun ps s => next (y.build [x.build ps]) s)

/-- Proves `a ≡ b : S` by `x`, which gives an equation. If its left side is not `a`, then `a` is first made equal to it
by a congruence. -/
partial def reach {R : Type} (n : Nat) (x : Applied) (q : SequentCode) (s : State) (next : Then R) : Look R := do
  let (a, _, _) ← ifSome (equationOf G q.conclusion)
  let (l, _, _) ← ifSome (equationOf G x.gives)
  if !flexible E s l && operationAt E s l != operationAt E s a then failure else
    (do let s ← ifSome (unify E x.gives q.conclusion s)
        proveAll (n - 1) x.asks s fun ps s => next (x.build ps) s)
    <|> (if flexible E s l || (operationAt E s l).isNone || n ≤ 1 then failure else do
      let (y, s) ← concludes E G.trans q s
      let [first, second] := y.asks | failure
      let s ← ifSome (unify E x.gives second.conclusion s)
      -- The premises whose terms are known, then the congruence, then the others.
      let rec go (left : List (SequentCode × Nat)) (reached : Option Derivation) (done : List (Nat × Derivation))
          (s : State) : Look R :=
        let one (q : SequentCode) (i : Nat) : Look R := prove (n - 1) q s fun p s =>
          go (left.filter fun x => x.2 != i) reached ((i, p) :: done) s
        match mostUrgent E G s left, reached with
        | some (q, i, u), none =>
            if u ≤ 2 then one q i else congruent (n - 1) first s fun p s => go left (some p) done s
        | none, none => congruent (n - 1) first s fun p s => go left (some p) done s
        | some (q, i, _), some _ => one q i
        | none, some p =>
            next (y.build [p, x.build ((done.toArray.qsort fun x y => x.1 < y.1).toList.map (·.2))]) s
      go x.asks.zipIdx none [] s)

/-- From `p`, a proof of the equation `q`, to the same equation at the type `T`, along what is known about types. If
nothing is unknown, then one way is enough. -/
partial def coerce {R : Type} (c : Nat) (p : Derivation) (q : SequentCode) (T : Tree) (s : State) (next : Then R) :
    Look R := do
  let q := goalAt E s q
  let T := treeAt E s T
  if closed E q.conclusion then do
    let (_, _, S) ← ifSome (equationOf G q.conclusion)
    if closed E T then do
      let (p, s) ← nearest (R := Derivation × State) false c [(p, q, s)] [S] T (fun p s => pure (p, s))
        <|> nearest true c [(p, q, s)] [S] T fun p s => pure (p, s)
      next p s
    else nearest false c [(p, q, s)] [S] T next
  else along c p q T s next

/-- The ways to the type `T` from equations without unknowns, the shortest first. `seen` are the types where a way has
been. If `all` is true, then the last step may use something that has further premises with unknowns. -/
partial def nearest {R : Type} (all : Bool) (c : Nat) (front : List (Derivation × SequentCode × State))
    (seen : List Tree) (T : Tree) (next : Then R) : Look R :=
  (firstOf front fun (p, q, s) => do
    let (_, _, S) ← ifSome (equationOf G q.conclusion)
    let s ← ifSome (unify E S T s)
    next p s)
  <|> (if c == 0 || front.isEmpty then failure else
    (firstOf front fun (p, q, s) => do
      let (p, s) ← toUniverse p q T s fun y s => do
        let [ask] := y.asks | failure
        prove (R := Derivation × State) 3 ask s fun p s => pure (p, s)
      next p s)
    <|> (firstOf front fun (p, q, s) => do
      let (p, s) ← sameProduct p q T s
      next p s)
    <|> (if !closed E T then failure else firstOf front fun (p, q, s) => oneType all p q T s next)
    <|> (do
      let mut new : List (Derivation × SequentCode × State) := []
      let mut seen := seen
      for (p, q, s) in front do
        let (a, b, _) ← ifSome (equationOf G q.conclusion)
        let (U, s) := newTerm E G q.context s
        for (p', s') in ← collect fun next => oneType false p q U s next do
          let Y := treeAt E s' U
          unless seen.any (·.equal Y) || !closed E Y do
            seen := Y :: seen
            new := new ++ [(p', { q with conclusion := equationTree G a b Y }, s')]
      nearest all (c - 1) new seen T next))

partial def along {R : Type} (c : Nat) (p : Derivation) (q : SequentCode) (T : Tree) (s : State) (next : Then R) :
    Look R := do
  let (a, b, S) ← ifSome (equationOf G q.conclusion)
  (do let s ← ifSome (unify E S T s)
      next p s)
  <|> (if c == 0 || flexible E s S then failure else do
    let (U, s) := newTerm E G q.context s
    oneType false p q U s fun p s =>
      if (treeAt E s U).equal (treeAt E s S) then failure else
        along (c - 1) p { q with conclusion := equationTree G a b U } T s next)

/-- From `p`, a proof of the equation `q` between terms of a universe, to the universe `T`, if the levels are equal. -/
partial def toUniverse (p : Derivation) (q : SequentCode) (T : Tree) (s : State)
    (levels : Applied → State → Look (Derivation × State)) : Look (Derivation × State) := do
  let (a, b, S) ← ifSome (equationOf G q.conclusion)
  if operationAt E s S != some (.operation G.sort []) || operationAt E s T != some (.operation G.sort []) then failure
  let (z, s) ← ifSome (infer E G.conversion q.context q.hypotheses s)
  let [types, terms] := z.asks | failure
  let s ← ifSome (unify E terms.conclusion q.conclusion s)
  let s ← ifSome (unify E z.gives (equationTree G a b T) s)
  let (y, s) ← concludes E G.sorts types s
  let (l, s) ← levels y s
  return (z.build [y.build [l], p], s)

/-- From `p`, a proof of the equation `q` between functions, to the type `T`, if this is a product with equal parts. -/
partial def sameProduct (p : Derivation) (q : SequentCode) (T : Tree) (s : State) : Look (Derivation × State) := do
  let (a, b, S) ← ifSome (equationOf G q.conclusion)
  let product (S : Tree) : Bool := operationAt E s S == some (.operation G.product [])
  if !product S || !product T then failure
  let (z, s) ← ifSome (infer E G.conversion q.context q.hypotheses s)
  let [types, terms] := z.asks | failure
  let s ← ifSome (unify E terms.conclusion q.conclusion s)
  let s ← ifSome (unify E z.gives (equationTree G a b T) s)
  congruent (R := Derivation × State) 3 types s fun p' s => pure (z.build [p', p], s)

/-- From `p`, a proof of the equation `q`, to the same equation at the type `T`, by one thing that is known. If `all` is
false, then its further premises must not have unknowns. -/
partial def oneType {R : Type} (all : Bool) (p : Derivation) (q : SequentCode) (T : Tree) (s : State) (next : Then R) :
    Look R := do
  let (_, _, S) ← ifSome (equationOf G q.conclusion)
  (firstOf (sources E G q) fun x => do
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
        proveAll 3 others s fun ps s => next (x.build (ps.take i ++ p :: ps.drop i)) s
    else if operationAt E s Y != some (.operation G.sort []) then failure else
      -- An equation of types.
      let convert (x : Applied) (s : State) : Look R := do
        let (z, s) ← ifSome (infer E G.conversion q.context q.hypotheses s)
        let [types, terms] := z.asks | failure
        let s ← ifSome (unify E terms.conclusion q.conclusion s)
        let s ← ifSome (unify E types.conclusion x.gives s)
        let (_, _, Y) ← ifSome (equationOf G z.gives)
        let s ← ifSome (unify E Y T s)
        proveAll 2 x.asks s fun ps s => next (z.build [x.build ps, p]) s
      convert x s
      <|> (do
        let (y, s) ← ifSome (infer E G.symm q.context q.hypotheses s)
        let turned ← ifSome y.asks.head?
        let s ← ifSome (unify E x.gives turned.conclusion s)
        convert ⟨y.gives, x.asks, fun ps => y.build [x.build ps]⟩ s))
  <|> (if operationAt E s S != some (.operation G.sort []) then failure else
    firstOf E.facts fun (j, f) => if j != G.level then failure else do
      -- Two universes with equal levels.
      let (m, s) := newTerms E q.context [([], G.levels)] s
      let U : Tree := .node (.operation G.sort []) (.cons 0 (m.head?.getD (.idx 0)) .nil)
      let (p, s) ← toUniverse p q U s fun y s => do
        let [ask] := y.asks | failure
        spend
        let (x, s) ← ifSome (use E q.context q.hypotheses f s)
        (do let s ← ifSome (unify E x.gives ask.conclusion s)
            let (ps, s) ← proveAll (R := List Derivation × State) 2 x.asks s fun ps s => pure (ps, s)
            return (x.build ps, s))
        <|> (do
            let (w, s) ← concludes E G.levelSymm ask s
            let turned ← ifSome w.asks.head?
            let s ← ifSome (unify E x.gives turned.conclusion s)
            let (ps, s) ← proveAll (R := List Derivation × State) 2 x.asks s fun ps s => pure (ps, s)
            return (w.build [x.build ps], s))
      let s ← ifSome (unify E U T s)
      next p s)
end

/-- What is known of a clause: its premises, and what they mean, as far as the definitions can be read backwards. -/
def factsAbout (T : DefinitionCode) (c : InferenceCode) (guide : Guide) (depth : Nat) : List (Nat × Fact) :=
  let E : Setting := ⟨T, c, guide, []⟩
  let rec meanings (fuel j : Nat) (f : Fact) : List (Nat × Fact) := (j, f) :: match fuel with
    | 0 => []
    | fuel + 1 => T.inferences.zipIdx.flatMap fun (r, i) =>
        if schemeNumber r.conclusion == some j && T.definitions ≤ i then
          r.premises.zipIdx.flatMap fun (a, k) =>
            if (use E [] [] (.part i k f) {}).isNone then [] else match schemeNumber a.judgment with
              | some j => meanings fuel j (.part i k f)
              | none => []
        else []
  c.premises.zipIdx.flatMap fun (a, k) => match schemeNumber a.judgment with
    | some j => meanings depth j (.given k)
    | none => []

/-- The guide without the inferences that compute from something of which nothing is known. -/
def TypedGuide.restricted (G : TypedGuide) (T : DefinitionCode) (facts : List (Nat × Fact)) : TypedGuide :=
  let known (j : Nat) : Bool := j == G.relation || j == G.entry || j == G.value || G.assumed.contains j ||
    facts.any (·.1 == j)
  let useful (i : Nat) : Bool := match T.inferences[i]? with
    | some r => r.premises.all fun a => (schemeNumber a.judgment).any known
    | none => false
  let arrives (i : Nat) : Bool := match T.inferences[i]? with
    | some r => r.premises.any (fun a => schemeNumber a.judgment != some G.relation) && match r.conclusion with
      | .node _ (.cons _ _ (.cons _ (.node (.inr _) .nil) _)) => true
      | _ => false
    | none => false
  { G with
    arrivals := G.computations.filter fun i => useful i && arrives i
    computations := G.computations.filter useful
    expansions := G.expansions.filter useful
    others := G.others.filter useful }

end TypedSearch

open Search TypedSearch in
/-- **Looks for a derivation of a clause**, with chains of at most `limit` links and with at most `steps` steps for each
length. What is found is checked. -/
def typedDerivation? (T : DefinitionCode) (G : TypedGuide) (limit steps : Nat) (c : InferenceCode) :
    Option Derivation :=
  let guide : Guide := ⟨T.inferences.length, 0, 0, 0, [], [], []⟩
  let facts := factsAbout T c guide 5
  let E : Setting := ⟨T, c, guide, facts⟩
  let G := G.restricted T facts
  (List.range (limit + 1)).findSome? fun n =>
    (((settled E G n ⟨[], [], own c.conclusion⟩).run { steps }).1).filter (derivesClause T c)

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
