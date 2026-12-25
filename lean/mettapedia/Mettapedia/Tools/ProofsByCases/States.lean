module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCases
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TypedSearch

/-!
# Finding proofs by cases: states, and what is known in them

`Reasoning.Proof` is a proof of a clause by cases and by induction, and `Proof.proves` checks it. The files of this
folder look for such proofs. Nothing is claimed about these programs, and no theorem uses them, because what they find
is checked.

A state of a proof has unknowns and premises. Below variables and hypotheses the search goes on as in
`CodedDerivations.TypedSearch`, with derivations. This file has what leads from one to the other.

* `stateOf`: a goal below variables and hypotheses, as a state of its own.
* `Draft` and `converted`: a proof in the making, and the proof of the state that it becomes.
* `Fact`: something that is known in a state, and how. `factsAbout` finds what follows from the premises.
* `Guide`: what the search is told about the judgments and the inferences of a page.
* `readySplit`, `otherSplits`: the premises that can be looked at by cases.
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

/-! ## Proofs below variables and hypotheses -/

/-- **A proof in the making**, below variables and hypotheses of a state: a hypothesis, the step of a derivation, or a
finished proof of the state that belongs to a goal (`stateOf`). -/
inductive Draft where
  | hypothesis (place : Nat)
  | step (s : Step) (parts : List Draft)
  | done (p : Reasoning.Proof)

instance : Inhabited Reasoning.Proof := ⟨.step (.cases 0) .nil⟩
instance : Inhabited Draft := ⟨.hypothesis 0⟩
instance : Inhabited InferenceCode := ⟨⟨0, [], [], .idx 0⟩⟩
instance : Inhabited SchemeTree := ⟨.idx 0⟩
instance : Inhabited (Fields (HeadCode ⊕ Nat)) := ⟨.nil⟩

/-- A list of proofs. -/
def proofsOf (ps : List Reasoning.Proof) : Proofs := ps.foldr .cons .nil

mutual
/-- A tree as a scheme: the variable `i` is the unknown `name i`. -/
partial def schemeOf (name : Nat → Nat) (depth : Nat) : Tree → SchemeTree
  | .idx i => if i < depth then .idx i else .node (.inr (name (i - depth))) .nil
  | .node (.unknown n) fields => .node (.inr n) (schemesOf name depth fields)
  | .node h fields => .node (.inl h) (schemesOf name depth fields)

partial def schemesOf (name : Nat → Nat) (depth : Nat) : Fields HeadCode → Fields (HeadCode ⊕ Nat)
  | .nil => .nil
  | .cons d t rest => .cons d (schemeOf name (depth + d) t) (schemesOf name depth rest)
end

/-- The unknowns of a pattern from this number on are its letters. -/
def firstLetter : Nat := 900

mutual
/-- What the letters of a pattern stand for. A letter without arguments stands for a term, and one with arguments for an
unknown. -/
partial def matchedTree : SchemeTree → SchemeTree → List (Nat × SchemeTree) → Option (List (Nat × SchemeTree))
  | .idx i, .idx j, s => if i == j then some s else none
  | .node (.inr k) .nil, t, s =>
      if firstLetter ≤ k then match s.lookup k with
        | some u => if u.equal t then some s else none
        | none => some ((k, t) :: s)
      else match t with
        | .node (.inr j) .nil => if k == j then some s else none
        | _ => none
  | .node (.inr k) as, .node (.inr j) bs, s =>
      if firstLetter ≤ k then match s.lookup k with
        | some u => if u.equal (.node (.inr j) .nil) then matchedFields as bs s else none
        | none => matchedFields as bs ((k, .node (.inr j) .nil) :: s)
      else if k == j then matchedFields as bs s else none
  | .node (.inl h) as, .node (.inl j) bs, s =>
      if (.node (.inl h) .nil : SchemeTree).equal (.node (.inl j) .nil) then matchedFields as bs s else none
  | _, _, _ => none

partial def matchedFields : Fields (HeadCode ⊕ Nat) → Fields (HeadCode ⊕ Nat) → List (Nat × SchemeTree) →
    Option (List (Nat × SchemeTree))
  | .nil, .nil, s => some s
  | .cons _ a as, .cons _ b bs, s => (matchedTree a b s).bind (matchedFields as bs)
  | _, _, _ => none
end

mutual
/-- A pattern with what its letters stand for. -/
partial def lettersIn (s : List (Nat × SchemeTree)) : SchemeTree → SchemeTree
  | .idx i => .idx i
  | .node (.inr k) as => match s.lookup k with
      | some (.node (.inr j) .nil) => .node (.inr j) (lettersInFields s as)
      | some t => t
      | none => .node (.inr k) (lettersInFields s as)
  | .node h as => .node h (lettersInFields s as)

partial def lettersInFields (s : List (Nat × SchemeTree)) : Fields (HeadCode ⊕ Nat) → Fields (HeadCode ⊕ Nat)
  | .nil => .nil
  | .cons d t rest => .cons d (lettersIn s t) (lettersInFields s rest)
end

/-- All ways in which the patterns are among the judgments. -/
def lettersFor (known : List SchemeTree) : List SchemeTree → List (Nat × SchemeTree) → List (List (Nat × SchemeTree))
  | [], s => [s]
  | p :: ps, s => known.flatMap fun h => match matchedTree p h s with
    | some s => lettersFor known ps s
    | none => []

mutual
/-- A term with other numbers for the unknowns. -/
partial def renamedTree (ν : Nat → Nat) : SchemeTree → SchemeTree
  | .idx i => .idx i
  | .node (.inr n) fields => .node (.inr (ν n)) (renamedFields ν fields)
  | .node (.inl h) fields => .node (.inl h) (renamedFields ν fields)

partial def renamedFields (ν : Nat → Nat) : Fields (HeadCode ⊕ Nat) → Fields (HeadCode ⊕ Nat)
  | .nil => .nil
  | .cons d t rest => .cons d (renamedTree ν t) (renamedFields ν rest)
end

/-- A step with other numbers for the unknowns and for the premises of its state. -/
def renamedStep (ν π : Nat → Nat) : ProofStep → ProofStep
  | .given k values => .given (π k) (values.map (renamedTree ν))
  | .clause k values => .clause k (values.map (renamedTree ν))
  | .cut ⟨bs, hs, j⟩ => .cut ⟨bs, hs.map (renamedTree ν), renamedTree ν j⟩
  | .cases k => .cases (π k)
  | .identify k => .identify (π k)
  | .extend sorts hs values => .extend sorts (hs.map (renamedTree ν)) (values.map (renamedTree ν))
  | .absurd k => .absurd (π k)
  | .induction k => .induction (π k)

mutual
/-- A proof with other numbers for the unknowns and for the premises of its state. -/
partial def renamed (ν π : Nat → Nat) : Reasoning.Proof → Reasoning.Proof
  | .step x ps => .step (renamedStep ν π x) (renamedAll ν π ps)

partial def renamedAll (ν π : Nat → Nat) : Proofs → Proofs
  | .nil => .nil
  | .cons p ps => .cons (renamed ν π p) (renamedAll ν π ps)
end

/-- The numbers of the variables of a context as unknowns, from `u` on. Variables that are bound together are a group.
The last group stands first in the context, and the first group has the first numbers. -/
def namesOf (u : Nat) (groups : List Nat) : List Nat :=
  let rec go : List Nat → List Nat × Nat
    | [] => ([], u)
    | n :: rest => let (names, next) := go rest; ((List.range n).map (next + ·) ++ names, next + n)
  (go groups).1

/-- **The state that belongs to a goal**: the variables become unknowns, and the hypotheses become premises. -/
def stateOf (g : InferenceCode) (groups : List Nat) (q : SequentCode) : InferenceCode :=
  let u := g.unknowns.length
  let names := namesOf u groups
  let name (i : Nat) : Nat := (names[i]?).getD 0
  let sorts := (List.range q.context.length).map fun n =>
    ((names.idxOf? (u + n)).bind fun i => q.context[i]?).getD (.variable 0)
  { parameters := 0
    unknowns := g.unknowns ++ sorts.map fun s => ([], s)
    premises := g.premises ++ q.hypotheses.map fun h => ⟨[], [], schemeOf name 0 h⟩
    conclusion := schemeOf name 0 q.conclusion }

/-- Where a part of a proof stands. -/
structure Place where
  /-- How many unknowns and premises its state has. -/
  unknowns : Nat
  premises : Nat
  /-- How many variables have been bound together, the last ones first. -/
  groups : List Nat := []
  /-- The unknown for every variable, and the premise for every hypothesis. -/
  names : List Nat := []
  places : List Nat := []

/-- **A proof of the state with `u` unknowns and `m` premises**, from a draft of it. -/
partial def converted (T : DefinitionCode) (u m : Nat) (f : Place) : Draft → Option Reasoning.Proof
  | .hypothesis i => (f.places[i]?).map fun p => .step (.given p []) .nil
  | .done p =>
      let canonical := namesOf u f.groups
      let c := canonical.length
      let h := f.places.length
      let ν (n : Nat) : Nat := if n < u then n else if n < u + c then
        ((canonical.idxOf? n).bind fun i => f.names[i]?).getD 0 else n - (u + c) + f.unknowns
      let π (k : Nat) : Nat := if k < m then k else if k < m + h then (f.places[k - m]?).getD 0 else
        k - (m + h) + f.premises
      some (renamed ν π p)
  | .step s ps =>
    let name (i : Nat) : Nat := (f.names[i]?).getD 0
    match s with
    | .given k values => do
        let ps ← ps.mapM (converted T u m f)
        some (.step (.given k (values.map (schemeOf name 0))) (proofsOf ps))
    | .inference i _ values => do
        let r ← T.inferences[i]?
        let schemes := values.zipIdx.map fun (v, n) => schemeOf name (((r.unknowns[n]?).map (·.1.length)).getD 0) v
        let ps ← (r.premises.zip ps).mapM fun (a, p) =>
          let n := a.binders.length
          let k := a.hypotheses.length
          converted T u m {
            unknowns := f.unknowns + n, premises := f.premises + k
            groups := if n == 0 then f.groups else n :: f.groups
            names := (List.range n).map (f.unknowns + ·) ++ f.names
            places := (List.range k).map (f.premises + ·) ++ f.places } p
        some (.step (.clause i schemes) (proofsOf ps))
    | .unfold i k _ values terms => do
        let r ← T.inferences[i]?
        let first :: others := ps | none
        let first ← converted T u m f first
        let value (n : Nat) : Tree := values[n]?.getD (.idx 0)
        let known := schemeOf name 0 (fill id value 0 r.conclusion)
        let others ← others.mapM (converted T u m { f with
          unknowns := f.unknowns + r.unknowns.length, premises := f.premises + 1 + r.premises.length })
        some (.step (.cut ⟨[], [], known⟩) (proofsOf [first, .step (.cases f.premises) (proofsOf
          [.step (.given (f.premises + 1 + k) (terms.map (schemeOf name 0))) (proofsOf others)])]))

/-! ## What is known -/

/-- **Something that is known**: a premise of the clause, a hypothesis (counted from the last one), what an inference
says of something known that is its first premise, or a premise of the only inference by which it can hold. -/
inductive Fact where
  | given (place : Nat)
  | hypothesis (level : Nat)
  | through (inference : Nat) (of : Fact)
  | part (place premise : Nat) (of : Fact)
  deriving BEq, Inhabited

/-- Whether an inference was used to find something. -/
def Fact.isThrough : Fact → Bool
  | .through _ _ => true
  | .part _ _ f => f.isThrough
  | _ => false

/-- Whether this inference was used to find something. -/
def Fact.uses (i : Nat) : Fact → Bool
  | .through j f => i == j || f.uses i
  | .part _ _ f => f.uses i
  | _ => false

/-- **What the search is told** about the judgments and the inferences of a page, and what it remembers on the way. -/
structure Guide extends TypedSearch.TypedGuide where
  /-- The inferences that define a judgment. A goal is replaced by the premises of its definition, and what is known of
  such a judgment gives its premises. -/
  isDefinition : Nat → Bool
  /-- The inferences of a judgment that holds only by them. -/
  least : Nat → Option (List Nat)
  /-- One of these arguments has to begin with an operation before a premise is looked at by cases. -/
  principal : Nat → List Nat
  /-- Judgments that are looked at by cases only if this argument begins with one of these operations. -/
  heads : Nat → Option (List Nat) := fun _ => none
  /-- What is known of these judgments is made a hypothesis. -/
  opening : List Nat
  /-- Judgments that are a hypothesis only if they speak of a variable. -/
  ofVariables : List Nat
  /-- Further inferences for judgments with definitions. -/
  admissible : List Nat
  /-- Inferences with one premise, that are used on what is known: the judgment of the premise and the place. -/
  inductions : List (Nat × Nat)
  /-- Those of them that are used on what they gave: their conclusion is about a part of the term. -/
  repeated : List Nat := []
  /-- Inferences with two premises, that are used on hypotheses and premises of the clause. -/
  forward : List Nat := []
  /-- Those of the repeated facts that ask only for the first argument to begin with an operation. -/
  single : List Nat := []
  /-- The judgments for which admissible inferences are used even if something is unknown, and those for which they are
  tried before the definitions. -/
  sought : List Nat
  late : List Nat
  /-- The inference by which equal arguments give equal terms, for an unknown of the clause. -/
  replacing : Nat
  /-- Statements that are proved first where these premises are there. A number says in which states: in those with so
  many more unknowns than the clause has. -/
  cuts : List (Option Nat × List SchemeTree × SchemeTree) := []
  /-- The terms through which an equation with this left side is proved, in the same states. -/
  ways : List (Option Nat × Tree × List Tree) := []
  /-- Judgments whose definitions are used even if something is unknown. -/
  loose : List Nat := []
  /-- Judgments that say what an unknown is, if one of their principal arguments begins with an operation. -/
  showing : List Nat := []
  /-- More variables are wanted for a statement about texts. -/
  extending : Bool := false
  /-- Every premise with few cases may be split, if nothing else helps. -/
  splitting : Bool := false
  /-- Statements about an unknown at something that is no variable come late. -/
  postponed : Bool := false
  /-- Inferences without premises are tried at the end as well. -/
  ending : Bool := false
  /-- How a state is printed when it is taken up. Without this nothing is printed. -/
  trace : Option (InferenceCode → String) := none
  /-- What is known of the premises of the state, with the number of its judgment. -/
  clauseFacts : List (Nat × Fact) := []
  /-- The premises of a state with what is known of each. -/
  kept : List (PremiseCode × List (Nat × Fact)) := []
  /-- The same with what is known of the hypotheses, and the number of these hypotheses. -/
  facts : List (Nat × Fact) := []
  count : Nat := 0
  /-- The premises that have been looked at by cases, and the facts that have been made premises. -/
  taken : List Nat := []
  opened : List Fact := []
  /-- How many variables have been bound together, the last ones first. -/
  groups : List Nat := []
  /-- The computations, expansions and other equations of the page. Those of which nothing is known are left out in a
  state (`restricted`). -/
  allComputations : List Nat := []
  allExpansions : List Nat := []
  allOthers : List Nat := []
  /-- The number of unknowns and of premises of the clause. -/
  first : Nat := 0
  firstPremises : Nat := 0

/-- The places of the inferences that conclude the judgment `j`: its definitions, or the others. -/
def concluding (E : Setting) (G : Guide) (j : Nat) (definitions : Bool) : List Nat :=
  E.table.inferences.zipIdx.filterMap fun (r, i) =>
    if schemeNumber r.conclusion == some j && G.isDefinition i == definitions then some i else none

/-- Something that can be used: what it gives, what it asks, and the draft that is made of the answers. -/
structure Applied where
  gives : Tree
  asks : List SequentCode
  build : List Draft → Draft

section
variable (E : Setting)

/-- The first step of a derivation. -/
def stepOf (p : Derivation) : Step := match p with
  | .step s _ => s
  | .hypothesis i => .given i []

/-- An inference at new unknowns. -/
def infer (i : Nat) (Γ : List SortCode) (hs : List Tree) (s : State) : Option (Applied × State) :=
  (Search.infer E i Γ hs s).map fun (x, s) =>
    let step := stepOf (x.build [])
    (⟨x.gives, x.asks, fun ps => .step step ps⟩, s)

/-- Something known, at new unknowns where it has variables. -/
def use (Γ : List SortCode) (hs : List Tree) : Fact → State → Option (Applied × State)
  | .given k, s => (Search.use E Γ hs (.given k) s).map fun (x, s) =>
      let step := stepOf (x.build [])
      (⟨x.gives, x.asks, fun ps => .step step ps⟩, s)
  | .hypothesis l, s => if l < hs.length then
      let i := hs.length - 1 - l
      hs[i]?.map fun h => (⟨h, [], fun _ => .hypothesis i⟩, s)
    else none
  | .through i f, s => do
      let (y, s) ← use Γ hs f s
      let (z, s) ← infer E i Γ hs s
      let ask ← z.asks.head?
      let s ← unify E ask.conclusion y.gives s
      some (⟨z.gives, y.asks ++ z.asks.tail, fun ps =>
        z.build (y.build (ps.take y.asks.length) :: ps.drop y.asks.length)⟩, s)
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
          (known.build (ps.take known.asks.length) :: ps.drop known.asks.length) }, s)

/-- A draft with the values that are known. -/
partial def draftAt (s : State) : Draft → Draft
  | .hypothesis i => .hypothesis i
  | .step x ps => .step (stepAt E s x) (ps.map (draftAt s))
  | .done p => .done p

/-- Whether an argument of a judgment begins with an operation. -/
def rigidAt (p : Nat) (t : Tree) : Bool := match t with
  | .node (.judgment _ _) fields => match (children fields)[p]? with
    | some (.node (.operation _ _) _) => true
    | _ => false
  | _ => false

/-- The operation with which an argument of a judgment begins. -/
def headAt (p : Nat) (t : Tree) : Option Nat := match t with
  | .node (.judgment _ _) fields => match (children fields)[p]? with
    | some (.node (.operation i _) _) => some i
    | _ => none
  | _ => none

/-- What follows from something known by the definitions, read backwards. -/
partial def unfoldings (G : Guide) (q : SequentCode) (s : State) (fuel j : Nat) (f : Fact) : List (Nat × Fact) :=
  (j, f) :: (if fuel == 0 then [] else (G.inductions.filter (·.1 == j)).flatMap fun (_, i) =>
      let again := G.repeated.contains i
      if f.uses i && !again then [] else
        match use E q.context q.hypotheses f s with
        | none => []
        | some (x, s') =>
          if again && !(rigidAt 0 (treeAt E s' x.gives) && rigidAt 1 (treeAt E s' x.gives)) &&
              !(G.single.contains i && rigidAt 0 (treeAt E s' x.gives)) then [] else
          if (use E q.context q.hypotheses (.through i f) s).isNone then [] else
          match (E.table.inferences[i]?).bind fun r => schemeNumber r.conclusion with
          | some j => unfoldings G q s (fuel - 1) j (.through i f)
          | none => []) ++ match fuel with
  | 0 => []
  | fuel + 1 =>
    if f.isThrough && G.opening.contains j then [] else
    let definitions := concluding E G j true
    let allowed := definitions.length ≤ 1 || match G.principal j with
      | [] => true
      | ps => match use E q.context q.hypotheses f s with
        | some (x, s) => ps.any fun p => rigidAt p (treeAt E s x.gives)
        | none => false
    if !allowed then [] else definitions.flatMap fun i =>
      ((E.table.inferences[i]?).map (·.premises.zipIdx)).getD [] |>.flatMap fun (a, k) =>
        if (use E q.context q.hypotheses (.part i k f) s).isNone then [] else match schemeNumber a.judgment with
          | some j => unfoldings G q s fuel j (.part i k f)
          | none => []

/-- Whether something is worth to be a hypothesis. -/
def useful (G : Guide) (h : Tree) : Bool := match h with
  | .node (.judgment _ _) (.cons _ (.idx _) _) | .node (.judgment _ _) (.cons _ (.node (.unknown _) _) _) => true
  | .node (.judgment j _) _ => !G.ofVariables.contains j
  | _ => true

/-- The guide with what is known from the hypotheses of a sequent. -/
def withFacts (G : Guide) (q : SequentCode) (s : State) : Guide :=
  let n := q.hypotheses.length
  let new := q.hypotheses.zipIdx.flatMap fun (h, i) =>
    match judgmentNumber h with
      | some j => unfoldings E G q s 12 j (.hypothesis (n - 1 - i))
      | none => []
  { G with facts := new ++ G.clauseFacts, count := n }

/-- Whether two premises are the same. -/
def samePremise (p r : PremiseCode) : Bool :=
  p.binders.length == r.binders.length && p.judgment.equal r.judgment && p.hypotheses.length == r.hypotheses.length &&
    (p.hypotheses.zip r.hypotheses).all fun (t, u) => t.equal u

/-- What is known of a state: its premises, and what they mean. -/
def factsAbout (G : Guide) : List (PremiseCode × List (Nat × Fact)) :=
  go G.kept 0 E.clause.premises
where
  new (a : PremiseCode) (k : Nat) : List (Nat × Fact) := match schemeNumber a.judgment with
    | some j => unfoldings E G ⟨[], [], .idx 0⟩ {} 12 j (.given k)
    | none => []
  go : List (PremiseCode × List (Nat × Fact)) → Nat → List PremiseCode → List (PremiseCode × List (Nat × Fact))
    | _, _, [] => []
    | [], k, a :: as => (a, new a k) :: go [] (k + 1) as
    | (b, facts) :: old, k, a :: as => (a, if samePremise a b then facts else new a k) :: go old (k + 1) as

/-- The guide without the inferences that compute from something of which nothing is known. -/
def restricted (G : Guide) (T : DefinitionCode) (further : List Nat) : Guide :=
  let known (j : Nat) : Bool := j == G.relation || j == G.entry || j == G.value || G.assumed.contains j ||
    G.clauseFacts.any (·.1 == j) || further.contains j
  let useful (i : Nat) : Bool := match T.inferences[i]? with
    | some r => r.premises.all fun a => (schemeNumber a.judgment).any known
    | none => false
  let arrives (i : Nat) : Bool := match T.inferences[i]? with
    | some r => r.premises.any (fun a => schemeNumber a.judgment != some G.relation) && match r.conclusion with
      | .node _ (.cons _ _ (.cons _ (.node (.inr _) .nil) _)) => true
      | _ => false
    | none => false
  { G with
    arrivals := G.allComputations.filter fun i => useful i && arrives i
    computations := G.allComputations.filter useful
    expansions := G.allExpansions.filter useful
    others := G.allOthers.filter useful }

/-- The guide for a state. -/
def forState (G : Guide) (further : List Nat) : Guide :=
  let kept := factsAbout E G
  let G := { G with kept, clauseFacts := kept.flatMap (·.2) }
  { restricted G E.table further with facts := G.clauseFacts, count := 0, groups := [] }

/-- Whether two states are the same. -/
def sameState (g r : InferenceCode) : Bool :=
  g.unknowns.length == r.unknowns.length && g.conclusion.equal r.conclusion && g.premises.length == r.premises.length &&
    (g.premises.zip r.premises).all fun (p, p') => samePremise p p'

/-- One more unknown with a premise `x ∈ A`, if a premise of the state has a variable of this type. -/
def extension (R : Reasoning) (G : Guide) (g : InferenceCode) : Option (ProofStep × InferenceCode) :=
  g.premises.findSome? fun p => p.hypotheses.findSome? fun h => match p.binders, h with
    | [s], .node (.inl (.judgment i [])) (.cons 0 (.idx 0) (.cons 0 (.idx 0) (.cons 0 A .nil))) =>
        if i != G.relation then none else
          let step := ProofStep.extend [s] [.node (.inl (.judgment G.entry [])) (.cons 0 (.idx 0) (.cons 0 A .nil))]
            [A]
          match R.asked (fun _ => none) g step with
          | some [g'] => some (step, g')
          | _ => none
    | _, _ => none

/-- **A premise that can be looked at by cases**, with the step and its cases. -/
def readySplit (R : Reasoning) (G : Guide) (g : InferenceCode) : Option (Nat × ProofStep × List InferenceCode) :=
  if !R.quiet g then none else
  let new (x : Nat × ProofStep × List InferenceCode) : Option (Nat × ProofStep × List InferenceCode) :=
    if x.2.2.any (sameState g) then none else some x
  let all := g.premises.zipIdx.filterMap fun (p, i) =>
    if G.taken.contains i then none else do
      let j ← schemeNumber p.judgment
      if j == G.entry && p.binders.isEmpty && p.hypotheses.isEmpty && R.nowhere p.judgment then
        return (i, .absurd i, [])
      let _ ← G.least j
      if !(p.binders.isEmpty && p.hypotheses.isEmpty) then
        if R.reflexive j then (R.identified g p).bind fun gs => new (i, .identify i, gs) else none
      else
        let h := own p.judgment
        if (G.heads j).any fun allowed => !(G.principal j).any fun p => (headAt p h).any allowed.contains then none
        let cases ← R.casesOf g p.judgment
        if cases.length ≤ 1 || (G.principal j).any fun p => rigidAt p h then new (i, .cases i, cases) else none
  (all.find? fun x => x.2.2.isEmpty).orElse fun _ => (all.find? fun x => x.2.2.length ≤ 1).orElse fun _ => all.head?

/-- The premises that can be looked at by cases although nothing is known of their arguments. -/
def otherSplits (R : Reasoning) (G : Guide) (g : InferenceCode) : List (Nat × ProofStep × List InferenceCode) :=
  if !R.quiet g then [] else g.premises.zipIdx.filterMap fun (p, i) =>
    if G.taken.contains i || !(p.binders.isEmpty && p.hypotheses.isEmpty) then none else do
      let j ← schemeNumber p.judgment
      let _ ← G.least j
      let cases ← R.casesOf g p.judgment
      if cases.length ≤ 3 && !cases.any (sameState g) then some (i, .cases i, cases) else none
end

end Mettapedia.Tools.ProofsByCases
