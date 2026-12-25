module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Derivations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricSpelling

/-!
# Finding derivations

`Derivation.derives` checks a derivation in numbers. This file has programs that look for one, for a clause and a table
of inferences and definitions. Nothing is claimed about these programs: a derivation that they find is checked like any
other.

* `derivation?` looks for a derivation. A goal is proved by a hypothesis, by a premise of the clause, by what a premise
  means when definitions are used backwards, or by an inference whose conclusion fits. The values of the unknowns of an
  inference are found by unification: each is an unknown over the variables of its place, and an equation that is no
  pattern waits until others are solved. Equality has a strategy of its own: both sides are rewritten with known
  equations, at the root or below an operation.
* `outlined?` follows an outline, which says how a derivation goes and leaves out all terms: at each goal it names an
  inference or a premise, and says what is done with the goals that are left. So a derivation that is too long for the
  search can be written down as the steps that a reader would name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Search

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill supplied children)

/-! ## What is searched -/

/-- What the search is told about a table. For equality: the number of the judgment, the places of reflexivity, symmetry
and transitivity, and for some operations the place of their congruence. The conclusions of some other inferences fit
every goal. An *elimination*, such as `p -> q, p |- q`, is used only if its first premise is known, or comes from what
is known by such inferences. A *conversion* replaces a judgment by an equal one, and is not used twice in a row. -/
structure Guide where
  relation : Nat
  refl : Nat
  symm : Nat
  trans : Nat
  congruences : List (Nat × Nat)
  eliminations : List Nat
  conversions : List Nat

/-- What is known of the clause: a premise, or a premise of the definition of something known. -/
inductive Fact where
  | given (place : Nat)
  | part (place premise : Nat) (of : Fact)

/-- A clause, the table that it is derived from, and what is known. -/
structure Setting where
  table : DefinitionCode
  clause : InferenceCode
  guide : Guide
  facts : List (Nat × Fact)

/-- An unknown of the search: the sorts of its variables, its sort and its value. -/
structure Open where
  context : List SortCode
  sort : SortCode
  value : Option Tree := none

/-- Unknown sorts, unknown terms and equations that wait. -/
structure State where
  sorts : Array (Option SortCode) := #[]
  terms : Array Open := #[]
  waiting : List (Tree × Tree) := []

instance : Inhabited State := ⟨{}⟩
instance : Inhabited SortCode := ⟨.variable 0⟩
instance : Inhabited Tree := ⟨.idx 0⟩
instance : Inhabited (Fields HeadCode) := ⟨.nil⟩

/-- Fields without binders. -/
def fieldsOf (ts : List Tree) : Fields HeadCode := ts.foldr (fun t rest => .cons 0 t rest) .nil

def derivationsOf (ps : List Derivation) : Derivations := ps.foldr .cons .nil

/-- An operation without its sort arguments, and these. -/
def parts : HeadCode → HeadCode × List SortCode
  | .operation i as => (.operation i [], as)
  | .splice k n as => (.splice k n [], as)
  | .lambda a b => (.lambda default default, [a, b])
  | .multiLambda a b n => (.multiLambda default default n, [a, b])
  | .substitute a b => (.substitute default default, [a, b])
  | .collection k a n => (.collection k default n, [a])
  | .unknown i => (.unknown i, [])
  | .judgment i as => (.judgment i [], as)
  | .test i as => (.test i [], as)

variable (E : Setting)

/-! ## Values -/

/-- A sort with everything that is known. -/
partial def sortAt (s : State) : SortCode → SortCode
  | .variable i => if i < E.clause.parameters then .variable i else
      match (s.sorts[i - E.clause.parameters]?).join with
      | some a => sortAt s a
      | none => .variable i
  | .former n as => .former n (as.map (sortAt s))
  | .arrow a b => .arrow (sortAt s a) (sortAt s b)
  | .binders a => .binders (sortAt s a)
  | .collection k a => .collection k (sortAt s a)

/-- An unknown of the search, by its place. -/
def openAt (h : HeadCode) : Option Nat := match h with
  | .unknown i => if i < E.clause.unknowns.length then none else some (i - E.clause.unknowns.length)
  | _ => none

/-- A tree whose operation is known. -/
partial def rootAt (s : State) (t : Tree) : Tree := match t with
  | .idx i => .idx i
  | .node h fields => match openAt E h with
    | none => .node h fields
    | some m => match (s.terms[m]?).bind Open.value with
      | some v => rootAt s (v.substituteMany (supplied 0 (children fields)))
      | none => .node h fields

mutual
/-- A tree with everything that is known. -/
partial def treeAt (s : State) (t : Tree) : Tree := match rootAt E s t with
  | .idx i => .idx i
  | .node h fields => .node (headAt s h) (fieldsAt s fields)

partial def fieldsAt (s : State) : Fields HeadCode → Fields HeadCode
  | .nil => .nil
  | .cons n t rest => .cons n (treeAt s t) (fieldsAt s rest)

partial def headAt (s : State) : HeadCode → HeadCode
  | .operation i as => .operation i (as.map (sortAt E s))
  | .splice k n as => .splice k n (as.map (sortAt E s))
  | .lambda a b => .lambda (sortAt E s a) (sortAt E s b)
  | .multiLambda a b n => .multiLambda (sortAt E s a) (sortAt E s b) n
  | .substitute a b => .substitute (sortAt E s a) (sortAt E s b)
  | .collection k a n => .collection k (sortAt E s a) n
  | .unknown i => .unknown i
  | .judgment i as => .judgment i (as.map (sortAt E s))
  | .test i as => .test i (as.map (sortAt E s))
end

/-! ## Unification -/

partial def occursSort (i : Nat) : SortCode → Bool
  | .variable j => i == j
  | .former _ as => as.any (occursSort i)
  | .arrow a b => occursSort i a || occursSort i b
  | .binders a => occursSort i a
  | .collection _ a => occursSort i a

partial def unifySort (a b : SortCode) (s : State) : Option State :=
  let first := E.clause.parameters
  let give (i : Nat) (a : SortCode) : Option State :=
    if occursSort i a then none else some { s with sorts := s.sorts.set! (i - first) (some a) }
  match sortAt E s a, sortAt E s b with
  | .variable i, .variable j =>
      if i == j then some s else if first ≤ i then give i (.variable j) else if first ≤ j then give j (.variable i)
      else none
  | .variable i, b => if first ≤ i then give i b else none
  | a, .variable j => if first ≤ j then give j a else none
  | .former n as, .former m bs =>
      if n == m && as.length == bs.length then (as.zip bs).foldlM (fun s p => unifySort p.1 p.2 s) s else none
  | .arrow a b, .arrow c d => (unifySort a c s).bind (unifySort b d)
  | .binders a, .binders b => unifySort a b s
  | .collection k a, .collection l b => if k = l then unifySort a b s else none
  | _, _ => none

/-- Different variables, if the fields are such. -/
def variablesAt (s : State) (ts : List Tree) : Option (List Nat) := do
  let is ← ts.mapM fun t => match rootAt E s t with
    | .idx i => some i
    | _ => none
  if is.Nodup then some is else none

mutual
/-- The tree `t` over the places of the variables `is`, below `depth` binders. Unknowns are restricted to what is
there. -/
partial def back (m : Nat) (is : List Nat) (depth : Nat) (t : Tree) (s : State) : Option (Tree × State) :=
  match rootAt E s t with
  | .idx i => if i < depth then some (.idx i, s) else (is.idxOf? (i - depth)).map fun p => (.idx (p + depth), s)
  | .node h fields => match openAt E h with
    | none => (backFields m is depth fields s).map fun (fields, s) => (.node h fields, s)
    | some n => if n == m then none else
        let (kept, s) := (children fields).zipIdx.foldl (fun (kept, s) (t, i) => match back m is depth t s with
          | some (t, s) => (kept ++ [(i, t)], s)
          | none => (kept, s)) (([] : List (Nat × Tree)), s)
        if kept.length == (children fields).length then some (.node h (fieldsOf (kept.map Prod.snd)), s) else
          match s.terms[n]? with
          | none => none
          | some old =>
            let place := E.clause.unknowns.length + s.terms.size
            let less : Open := { context := kept.filterMap fun p => old.context[p.1]?, sort := old.sort }
            let value : Tree := .node (.unknown place) (fieldsOf (kept.map fun p => .idx p.1))
            some (.node (.unknown place) (fieldsOf (kept.map Prod.snd)),
              { s with terms := (s.terms.set! n { old with value := some value }).push less })

partial def backFields (m : Nat) (is : List Nat) (depth : Nat) : Fields HeadCode → State →
    Option (Fields HeadCode × State)
  | .nil, s => some (.nil, s)
  | .cons n t rest, s => do
      let (t, s) ← back m is (depth + n) t s
      let (rest, s) ← backFields m is depth rest s
      some (.cons n t rest, s)
end

mutual
/-- Makes two trees equal, or lets the equation wait. -/
partial def unifyNow (a b : Tree) (s : State) : Option State :=
  let a := rootAt E s a
  let b := rootAt E s b
  let wait : Option State := some { s with waiting := (a, b) :: s.waiting }
  let solve (m : Nat) (fields : Fields HeadCode) (t : Tree) : Option (Option State) :=
    (variablesAt E s (children fields)).map fun is => do
      let (v, s) ← back E m is 0 t s
      let old ← s.terms[m]?
      some { s with terms := s.terms.set! m { old with value := some v } }
  match a, b with
  | .idx i, .idx j => if i == j then some s else none
  | .node g xs, .node h ys => match openAt E g, openAt E h with
    | none, none =>
        let (g, as) := parts g
        let (h, bs) := parts h
        if g.same h && as.length == bs.length then do
          let s ← (as.zip bs).foldlM (fun s p => unifySort E p.1 p.2 s) s
          unifyFields xs ys s
        else none
    | some m, none => (solve m xs b).getD wait
    | none, some n => (solve n ys a).getD wait
    | some m, some n =>
        if m == n then
          if (treeAt E s a).equal (treeAt E s b) then some s else wait
        else match solve m xs b with
          | some done => done
          | none => (solve n ys a).getD wait
  | .node g xs, b => match openAt E g with
    | some m => (solve m xs b).getD wait
    | none => none
  | a, .node h ys => match openAt E h with
    | some n => (solve n ys a).getD wait
    | none => none

partial def unifyFields : Fields HeadCode → Fields HeadCode → State → Option State
  | .nil, .nil, s => some s
  | .cons _ t ts, .cons _ u us, s => (unifyNow t u s).bind (unifyFields ts us)
  | _, _, _ => none
end

/-- Tries the equations that wait again, until nothing changes. -/
partial def settle (s : State) : Option State :=
  let known (s : State) := (s.terms.filter fun o => o.value.isSome).size + (s.sorts.filter Option.isSome).size
  match s.waiting.foldlM (fun s p => unifyNow E p.1 p.2 s) { s with waiting := [] } with
  | none => none
  | some s' => if s'.waiting.isEmpty || known s' == known s then some s' else settle s'

def unify (a b : Tree) (s : State) : Option State := (unifyNow E a b s).bind (settle E)

/-! ## Steps -/

/-- New unknown sorts. -/
def newSorts (n : Nat) (s : State) : List SortCode × State :=
  ((List.range n).map fun i => .variable (E.clause.parameters + s.sorts.size + i),
    { s with sorts := s.sorts ++ Array.replicate n none })

/-- New unknown terms, each over the variables of its field and those of the context. -/
def newTerms (Γ : List SortCode) (arities : List Arity) (s : State) : List Tree × State :=
  (arities.zipIdx.map fun (a, i) => .node (.unknown (E.clause.unknowns.length + s.terms.size + i))
      (fieldsOf ((List.range (a.1.length + Γ.length)).map .idx)),
    { s with terms := s.terms ++ (arities.map fun a => { context := a.1 ++ Γ, sort := a.2 }).toArray })

/-- What a step gives and asks for. -/
structure Applied where
  gives : Tree
  asks : List SequentCode
  build : List Derivation → Derivation

/-- An inference with new unknowns. -/
def infer (i : Nat) (Γ : List SortCode) (hs : List Tree) (s : State) : Option (Applied × State) := do
  let r ← E.table.inferences[i]?
  let (sorts, s) := newSorts E r.parameters s
  let (values, s) := newTerms E Γ (r.unknowns.map (fieldAt sorts)) s
  let value (n : Nat) : Tree := values[n]?.getD (.idx 0)
  some ({
    gives := fill (HeadCode.subst sorts) value 0 r.conclusion
    asks := r.premises.map fun a => ⟨SortCode.substAll sorts a.binders ++ Γ,
      a.hypotheses.map (fill (HeadCode.subst sorts) value a.binders.length) ++ hs.map (·.lift 0 a.binders.length),
      fill (HeadCode.subst sorts) value a.binders.length a.judgment⟩
    build := fun ps => .step (.inference i sorts values) (derivationsOf ps) }, s)

/-- Something that is known, with new unknowns. -/
def use (Γ : List SortCode) (hs : List Tree) : Fact → State → Option (Applied × State)
  | .given k, s => do
      let a ← E.clause.premises[k]?
      let (values, s) := newTerms E Γ (a.binders.map fun b => ([], b)) s
      some ({
        gives := (own a.judgment).substituteMany (supplied 0 values)
        asks := a.hypotheses.map fun h => ⟨Γ, hs, (own h).substituteMany (supplied 0 values)⟩
        build := fun ps => .step (.given k values) (derivationsOf ps) }, s)
  | .part i k f, s => do
      let (known, s) ← use Γ hs f s
      let r ← E.table.inferences[i]?
      let a ← r.premises[k]?
      let (sorts, s) := newSorts E r.parameters s
      let (values, s) := newTerms E Γ (r.unknowns.map (fieldAt sorts)) s
      let (terms, s) := newTerms E Γ ((SortCode.substAll sorts a.binders).map fun b => ([], b)) s
      let value (n : Nat) : Tree := values[n]?.getD (.idx 0)
      let s ← unify E (fill (HeadCode.subst sorts) value 0 r.conclusion) known.gives s
      let place (t : SchemeTree) : Tree := (fill (HeadCode.subst sorts) value a.binders.length t).substituteMany
        (supplied 0 (terms ++ (List.range Γ.length).map .idx))
      some ({
        gives := place a.judgment
        asks := known.asks ++ a.hypotheses.map fun h => ⟨Γ, hs, place h⟩
        build := fun ps => .step (.unfold i k sorts values terms)
          (.cons (known.build (ps.take known.asks.length)) (derivationsOf (ps.drop known.asks.length))) }, s)

/-! ## The end of a search -/

/-- Sorts for the variables of `a`, so that it becomes `b`. -/
partial def fitSort (a b : SortCode) (known : List (Option SortCode)) : Option (List (Option SortCode)) :=
  match a, b with
  | .variable i, b => match known[i]? with
    | some none => some (known.set i (some b))
    | some (some c) => if c.same b then some known else none
    | none => none
  | .former n as, .former m bs =>
      if n == m && as.length == bs.length then (as.zip bs).foldlM (fun known p => fitSort p.1 p.2 known) known else none
  | .arrow a b, .arrow c d => (fitSort a c known).bind (fitSort b d)
  | .binders a, .binders b => fitSort a b known
  | .collection k a, .collection l b => if k = l then fitSort a b known else none
  | _, _ => none

/-- Some term of a sort, for an unknown whose value does not matter. -/
partial def someTerm (depth : Nat) (Γ : List SortCode) (q : SortCode) : Option Tree :=
  let all (Γ' : List SortCode → List SortCode) (as : List Arity) : Option (Fields HeadCode) :=
    as.foldr (fun a rest => do
      let t ← someTerm (depth - 1) (Γ' a.1) a.2
      let ts ← rest
      some (.cons a.1.length t ts)) (some .nil)
  (Γ.zipIdx.findSome? fun (b, i) => if b.same q then some (.idx i) else none)
  <|> (E.clause.unknowns.zipIdx.findSome? fun (a, i) =>
      if a.1.isEmpty && a.2.same q then some (.node (.unknown i) .nil) else none)
  <|> (if depth == 0 then none else
    (E.clause.unknowns.zipIdx.findSome? fun (a, i) =>
      if a.2.same q then (all (fun _ => Γ) (a.1.map fun b => ([], b))).map (.node (.unknown i)) else none)
    <|> (E.table.operations.zipIdx.findSome? fun (o, i) => do
      let known ← fitSort o.result q (List.replicate o.parameters none)
      let sorts := known.map (·.getD (.former 0 []))
      let fields ← all (· ++ Γ) (o.fields.map (fieldAt sorts))
      some (.node (.operation i sorts) fields)))

/-- The unknowns that are left get some value. -/
def complete (s : State) : Option State := do
  let s ← settle E s
  if !s.waiting.isEmpty then none else
    let s : State := { s with sorts := s.sorts.map fun (a : Option SortCode) => some (a.getD (.former 0 [])) }
    let terms ← s.terms.mapM fun (o : Open) => match o.value with
      | some _ => some o
      | none => (someTerm E 2 (o.context.map (sortAt E s)) (sortAt E s o.sort)).map fun t =>
          ({ o with value := some t } : Open)
    some { s with terms }

def stepAt (s : State) : Step → Step
  | .given k values => .given k (values.map (treeAt E s))
  | .inference i sorts values => .inference i (sorts.map (sortAt E s)) (values.map (treeAt E s))
  | .unfold i k sorts values terms =>
      .unfold i k (sorts.map (sortAt E s)) (values.map (treeAt E s)) (terms.map (treeAt E s))

mutual
partial def derivationAt (s : State) : Derivation → Derivation
  | .hypothesis i => .hypothesis i
  | .step x ps => .step (stepAt E s x) (derivationsAt s ps)

partial def derivationsAt (s : State) : Derivations → Derivations
  | .nil => .nil
  | .cons p ps => .cons (derivationAt s p) (derivationsAt s ps)
end

/-! ## The search -/

/-- The number of a judgment. -/
def judgmentNumber (t : Tree) : Option Nat := match t with
  | .node (.judgment i _) _ => some i
  | _ => none

def schemeNumber (t : SchemeTree) : Option Nat := match t with
  | .node (.inl (.judgment i _)) _ => some i
  | _ => none

/-- The places of the inferences that conclude the judgment `j`: those that are definitions, or the others. -/
def concluding (j : Nat) (definitions : Bool) : List Nat :=
  E.table.inferences.zipIdx.filterMap fun (r, i) =>
    if schemeNumber r.conclusion == some j && (E.table.definitions ≤ i) == definitions then some i else none

/-- The two sides of an equation. -/
def sides (t : Tree) : Option (Tree × Tree) := match t with
  | .node (.judgment i _) (.cons _ a (.cons _ b .nil)) => if i == E.guide.relation then some (a, b) else none
  | _ => none

/-- The operation of a tree, if it is known. -/
def operationAt (s : State) (t : Tree) : Option HeadCode := match rootAt E s t with
  | .idx _ => none
  | .node h _ => match openAt E h with
    | some _ => none
    | none => some (parts h).1

/-- A part of the search: the number of steps that are left, and what is found. -/
abbrev Attempt (A : Type) := OptionT (StateM Nat) A

instance {A : Type} : Inhabited (Attempt A) := ⟨failure⟩

def ifSome {A : Type} (x : Option A) : Attempt A := OptionT.mk (pure x)

/-- Takes one step, if there is one left. -/
def spend : Attempt Unit := do
  let n ← get
  if n == 0 then failure else set (n - 1)

def firstOf {A B : Type} (as : List A) (f : A → Attempt B) : Attempt B := as.foldr (fun a rest => f a <|> rest) failure

/-- What comes after a goal is proved. -/
abbrev Next := Derivation → State → Attempt Derivation

abbrev NextAll := List Derivation → State → Attempt Derivation

/-- The inference `i` with the goal as its conclusion. -/
def fits (i : Nat) (q : SequentCode) (s : State) : Attempt (Applied × State) := do
  spend
  let (x, s) ← ifSome (infer E i q.context q.hypotheses s)
  let s ← ifSome (unify E x.gives q.conclusion s)
  return (x, s)

/-- An equation whose sides become equal. -/
def same (q : SequentCode) (s : State) (next : Next) : Attempt Derivation := do
  let (x, s) ← fits E E.guide.refl q s
  next (x.build []) s

def allSame : List SequentCode → State → NextAll → Attempt Derivation
  | [], s, next => next [] s
  | q :: qs, s, next => same E q s fun p s => allSame qs s fun ps s => next (p :: ps) s

/-- The congruence of an operation. -/
def congruenceOf (s : State) (t : Tree) : Option Nat := match operationAt E s t with
  | some (.operation i _) => (E.guide.congruences.find? (·.1 == i)).map Prod.snd
  | _ => none

/-- The equations of the table that are no laws of equality. -/
def equations : List Nat :=
  let laws := E.guide.refl :: E.guide.symm :: E.guide.trans :: E.guide.congruences.map Prod.snd
  (concluding E E.guide.relation false).filter (!laws.contains ·)

/-- Whether a tree is no unknown of the search. -/
def isKnown (s : State) (t : Tree) : Bool := match rootAt E s t with
  | .idx _ => true
  | .node h _ => (openAt E h).isNone

/-- How a goal may be proved: only from what is known, by eliminations and conversions, or in every way; and whether it
comes from a conversion. -/
structure Manner where
  neutral : Bool := false
  converted : Bool := false

/-- How the first premise of the inference `i` may be proved, if a goal may be proved in the manner `m` by `i`. -/
def mannerOf (i : Nat) (m : Manner) : Option Manner :=
  if E.guide.eliminations.contains i then some { neutral := true }
  else if E.guide.conversions.contains i then if m.converted then none else some { m with converted := true }
  else if m.neutral then none else some {}

mutual
/-- Proves a goal with at most `depth` inferences above one another, and goes on. -/
partial def prove (depth : Nat) (m : Manner) (q : SequentCode) (s : State) (next : Next) : Attempt Derivation :=
  if (sides E q.conclusion).isSome then equal depth q s next else
  known depth q s next
  <|> (if depth == 0 then failure else match judgmentNumber q.conclusion with
    | none => failure
    | some j =>
      let attempt (i : Nat) : Attempt Derivation := do
        let first ← ifSome (mannerOf E i m)
        let (x, s) ← fits E i q s
        match x.asks with
        | [] => next (x.build []) s
        | q :: qs =>
          prove (depth - 1) first q s fun p s => proveAll (depth - 1) qs s fun ps s => next (x.build (p :: ps)) s
      match concluding E j true with
      | [] => firstOf (concluding E j false) attempt
      | definitions => firstOf definitions attempt)

partial def proveAll (depth : Nat) (qs : List SequentCode) (s : State) (next : NextAll) : Attempt Derivation :=
  match qs with
  | [] => next [] s
  | q :: qs => prove depth {} q s fun p s => proveAll depth qs s fun ps s => next (p :: ps) s

/-- A hypothesis or something that is known of the clause. -/
partial def known (depth : Nat) (q : SequentCode) (s : State) (next : Next) : Attempt Derivation :=
  (firstOf q.hypotheses.zipIdx fun (h, i) => do
    let s ← ifSome (unify E h q.conclusion s)
    next (.hypothesis i) s)
  <|> (firstOf E.facts fun (j, f) => if judgmentNumber q.conclusion != some j then failure else do
      spend
      let (x, s) ← ifSome (use E q.context q.hypotheses f s)
      let s ← ifSome (unify E x.gives q.conclusion s)
      if x.asks.isEmpty then next (x.build []) s else
        if depth == 0 then failure else proveAll (depth - 1) x.asks s fun ps s => next (x.build ps) s)

/-- An equation by one step at the root: something known or an equation of the table, or the reverse of one. An equation
of the table is reversed only if its left side has the operation `wanted`. -/
partial def rewrite (depth : Nat) (wanted : Option HeadCode) (q : SequentCode) (s : State) (next : Next) :
    Attempt Derivation :=
  let direct (reversed : Bool) (q : SequentCode) (s : State) (next : Next) : Attempt Derivation :=
    known depth q s next
    <|> (firstOf (equations E) fun i => do
      let (x, s) ← ifSome (infer E i q.context q.hypotheses s)
      let (l, _) ← ifSome (sides E x.gives)
      if reversed && (wanted.isNone || operationAt E s l != wanted) then failure else
        spend
        let s ← ifSome (unify E x.gives q.conclusion s)
        proveAll (depth - 1) x.asks s fun ps s => next (x.build ps) s)
  direct false q s next
  <|> (do
    let (x, s) ← fits E E.guide.symm q s
    let goal ← ifSome x.asks.head?
    direct true goal s fun p s => next (x.build [p]) s)

/-- An equation by one step: at the root, or in one argument of the operation of the left side. -/
partial def oneStep (depth inside : Nat) (wanted : Option HeadCode) (q : SequentCode) (s : State) (next : Next) :
    Attempt Derivation :=
  rewrite depth wanted q s next
  <|> (if inside == 0 then failure else do
    let (a, _) ← ifSome (sides E q.conclusion)
    let place ← ifSome (congruenceOf E s a)
    let (x, s) ← fits E place q s
    firstOf (List.range x.asks.length) fun k => atOne depth (inside - 1) k x.asks s fun ps s => next (x.build ps) s)

/-- One step in the equation number `k`; the others become equal. -/
partial def atOne (depth inside k : Nat) (qs : List SequentCode) (s : State) (next : NextAll) : Attempt Derivation :=
  match qs, k with
  | [], _ => failure
  | q :: qs, 0 => oneStep depth inside none q s fun p s => allSame E qs s fun ps s => next (p :: ps) s
  | q :: qs, k + 1 => same E q s fun p s => atOne depth inside k qs s fun ps s => next (p :: ps) s

/-- Proves an equation: by one step at the root, in the arguments of an operation, or by a step on one of the sides and
an equation that is left. -/
partial def equal (depth : Nat) (q : SequentCode) (s : State) (next : Next) : Attempt Derivation :=
  same E q s next
  <|> rewrite depth none q s next
  <|> (if depth == 0 then failure else do
    let (a, b) ← ifSome (sides E q.conclusion)
    (do let i ← ifSome (congruenceOf E s a)
        let k ← ifSome (congruenceOf E s b)
        if i != k then failure else
          let (x, s) ← fits E i q s
          proveAll (depth - 1) x.asks s fun ps s => next (x.build ps) s)
    <|> (if !isKnown E s a then failure else do
      let (x, s) ← fits E E.guide.trans q s
      let [first, second] := x.asks | failure
      oneStep (depth - 1) 2 (operationAt E s b) first s fun p s => equal (depth - 1) second s fun p' s =>
        next (x.build [p, p']) s)
    <|> (if !isKnown E s b then failure else do
      let (x, s) ← fits E E.guide.trans q s
      let [first, second] := x.asks | failure
      let (y, s) ← fits E E.guide.symm second s
      let turned ← ifSome y.asks.head?
      oneStep (depth - 1) 2 (operationAt E s a) turned s fun p s => equal (depth - 1) first s fun p' s =>
        next (x.build [p', y.build [p]]) s))
end
end Search

open Search in
/-- What is known of a clause: its premises, and what they mean. -/
def factsOf (T : DefinitionCode) (c : InferenceCode) : List (Nat × Fact) :=
  let rec meanings (fuel j : Nat) (f : Fact) : List (Nat × Fact) := (j, f) :: match fuel with
    | 0 => []
    | fuel + 1 => T.inferences.zipIdx.flatMap fun (r, i) =>
        if schemeNumber r.conclusion == some j && T.definitions ≤ i then
          r.premises.zipIdx.flatMap fun (a, k) => match schemeNumber a.judgment with
            | some j => meanings fuel j (.part i k f)
            | none => []
        else []
  c.premises.zipIdx.flatMap fun (a, k) => match schemeNumber a.judgment with
    | some j => meanings 2 j (.given k)
    | none => []

open Search in
/-- **Looks for a derivation of a clause**, with more and more inferences above one another, at most `limit`, and with
at most `steps` steps for each depth. What is found is checked. -/
def derivation? (T : DefinitionCode) (guide : Guide) (limit steps : Nat) (c : InferenceCode) : Option Derivation :=
  let E : Setting := ⟨T, c, guide, factsOf T c⟩
  (List.range (limit + 1)).findSome? fun depth =>
    (prove E depth {} ⟨[], [], own c.conclusion⟩ {} (fun p s => do
      let s ← ifSome (complete E s)
      let p := derivationAt E s p
      if derivesClause T c p then return p else failure) |>.run steps).1

/-! ## Outlines -/

open Mettapedia.GSLT.LanguageDef

/-- How a goal is proved: by the inference with this number, by the premise with this number, by a hypothesis, or by a
search with at most this many inferences above one another. -/
inductive Outline where
  | inference (place : Nat) (parts : List Outline)
  | premise (place : Nat) (parts : List Outline)
  | hypothesis (place : Nat)
  | search (depth : Nat)

instance : Inhabited Outline := ⟨.search 0⟩

/-- An inference by its name. -/
def Outline.named {K : Parametric.Sorts} (rules : List (Parametric.Scheme K ModuleSource.ParametricDecode.Rule))
    (name : String) (parts : List Outline := []) : Outline :=
  .inference (rules.findIdx (·.body.label == name)) parts

namespace Search
variable (E : Setting)

mutual
/-- Proves a goal as the outline says, and goes on. -/
partial def follow (o : Outline) (q : SequentCode) (s : State) (next : Next) : Attempt Derivation := match o with
  | .inference i os => do
      let (x, s) ← fits E i q s
      followAll os x.asks s fun ps s => next (x.build ps) s
  | .premise k os => do
      let (x, s) ← ifSome (use E q.context q.hypotheses (.given k) s)
      let s ← ifSome (unify E x.gives q.conclusion s)
      followAll os x.asks s fun ps s => next (x.build ps) s
  | .hypothesis i => do
      let h ← ifSome q.hypotheses[i]?
      let s ← ifSome (unify E h q.conclusion s)
      next (.hypothesis i) s
  | .search depth => prove E depth {} q s next

/-- Proves goals as the outlines say, one for each. -/
partial def followAll (os : List Outline) (qs : List SequentCode) (s : State) (next : NextAll) : Attempt Derivation :=
  match os, qs with
  | [], [] => next [] s
  | o :: os, q :: qs => follow o q s fun p s => followAll os qs s fun ps s => next (p :: ps) s
  | _, _ => failure
end
end Search

open Search in
/-- **The derivation of a clause that an outline describes**, if it passes the check. -/
def outlined? (T : DefinitionCode) (guide : Guide) (steps : Nat) (c : InferenceCode) (o : Outline) :
    Option Derivation :=
  let E : Setting := ⟨T, c, guide, factsOf T c⟩
  (follow E o ⟨[], [], own c.conclusion⟩ {} (fun p s => do
    let s ← ifSome (complete E s)
    let p := derivationAt E s p
    if derivesClause T c p then return p else failure) |>.run steps).1

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
