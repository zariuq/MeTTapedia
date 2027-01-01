module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DenialHeaders
public import Mettapedia.GSLT.Compilation.Correctness.ContextualCaptures
public import Mettapedia.GSLT.Compilation.Correctness.Binding.ArgumentSlots
public import Mettapedia.GSLT.Compilation.Correctness.Binding.IndexedParameters
public import Mettapedia.GSLT.Compilation.Correctness.InferenceVariables
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ParametricInputs
public import Mettapedia.GSLT.Compilation.Correctness.DependentGrammar
public import Mettapedia.GSLT.Control.DeclaredFrames
public import Mettapedia.GSLT.Compilation.Correctness.MovementReading
public import Mettapedia.GSLT.LanguageDef.LanguageSortInference
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications

/-!
# Resolving implicit premises of ordinary movement declarations

A premise may ask a relation whose signature follows from its uses.
Derive the missing ports and clause variables together. Their sorts
are proposals for the dependent reader, never facts of the relation.
A literal may need the constructor of its surrounding carrier. Keep
the original scope and require a unique well-formed reading at each site.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open Mettapedia.GSLT.Control
open Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)

structure Port where
  head : String
  arity : Nat
  slot : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- Only the single-premise, unrestricted congruence spelling grants
a port. Side conditions and explicit pattern restrictions stay rules. -/
def position (s : Site) : Option Port := do
  let .movement m := s.statement | none
  guard (!m.producesEquation && m.context.isEmpty)
  let [.proving (.holds .step) [] none x y] := m.premises | none
  let .apply head xs := m.left | none
  let r : RewriteRule := ⟨m.label,[],[.congruence x y],m.left,m.right,none⟩
  let i ← (List.range xs.length).find? fun j =>
    FrameSet.argumentRule r head xs.length j || FrameSet.portRule r head xs.length j
  let width ← match xs[i]? with
    | some (.fvar _) => some 0
    | some (.lambda ..) => some 1
    | some (.multiLambda k ..) => if k > 0 then some k else none
    | _ => none
  return ⟨head,xs.length,i,width⟩

namespace Ordinary

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax
open ModuleSource
open MovementTelescopes (Site Statement Selection)
open LbnfDecode (Decode)
open DependentJudgments
open SchemaSortInference (Schema)

/-- The type projection discards the length of a proof. Its original
claim, scope and endpoints are retained in the actual clause. -/
def projection : ParametricDecode.Hypothesis TypeExpr → Option Premise
  | .call c => some (.relationQuery c.head c.args)
  | .each xs x p => return .forAll xs x (← projection p)
  | .absent x t => some (.freshness ⟨x,t⟩)
  | .proving _ [] none a b => some (.congruence a b)
  | .proving _ bs (some (s,t)) a b =>
    if s = t then some (.scopedStep ⟨bs,s,a,b⟩) else none
  | _ => none
termination_by structural p => p

/-- What a premise says about the sorts of its names. The term of a
freshness test has some sort, like the ends of a step from it to itself. -/
def sorting : ParametricDecode.Hypothesis TypeExpr → Option Premise
  | .absent _ t => some (.congruence t t)
  | .each xs x p => return .forAll xs x (← sorting p)
  | p => projection p
termination_by structural p => p

def schema (m : Movements.Movement) : Schema :=
  ⟨m.context,m.premises.filterMap sorting,m.left,m.right⟩

/-- The sorts at which both sides are read. An undeclared name that is the
whole left side has none, so the right side gives it. -/
def candidates (l : LanguageDef.Source) (m : Movements.Movement) : List TypeExpr :=
  let left := SchemaSortInference.ruleCandidates l ⟨m.label,m.context,[],m.left,m.right,none⟩
  let both := EquationSortInference.candidates l ⟨m.label,m.context,[],m.left,m.right,none⟩
  match m.producesEquation,m.left with
  | true,_ => both
  | false,.fvar _ => if left.isEmpty then both else left
  | false,_ => left

def ordinary (s : Site) : Option Movements.Movement := do
  guard (position s).isNone
  let .movement m := s.statement | none
  m.ordinary?

/-- A position counts object blocks only. Restrict the available
constructors before resolving a literal introduced in that interval. -/
def grammar (src : Selection) (n : Nat) : LanguageDef.Source :=
  let blocks := (src.parts.filterMap fun
    | .objects b => some b
    | _ => none).take n
  let types := blocks.flatMap (fun | .types ts => ts | _ => [])
  let terms := blocks.flatMap (fun | .terms fs _ _ => fs | _ => [])
  LanguageDef.Source.mk (String.intercalate "." src.target) types terms [] []

/-- Fields in a condition use the same abstraction slots as fields in
the conclusion. Local names introduced inside a condition do not
provide binding sites for a parameter of the surrounding rule. -/
def premiseSlots (l : LanguageDef.Source) : ParametricDecode.Hypothesis TypeExpr → List (String × Nat) :=
  Motion.LocalReplies.fold (R := List (String × Nat)) fun p children =>
    let slots := Mettapedia.OSLF.MeTTaIL.CoreReduction.slotDepths l 0
    let under := fun (x : String) => children.flatten.filter fun pair => pair.1 != x
    match p with
    | .call c | .assuming c _ => c.args.flatMap slots ++ children.flatten
    | .fresh x _ _ | .each _ x _ => under x
    | .proving _ _ _ a b => slots a ++ slots b
    | .absent _ t => slots t

/-- Read the names of a rule as constants, binders and parameters. -/
def lexical (l : LanguageDef.Source) (m : Movements.Movement) : Movements.Movement :=
  let names := (l.terms.filter (fun f => f.params.isEmpty)).map GrammarRule.label
  let constants := fun m => match Movements.resolve names (.movement m) with
    | .movement v => v
    | _ => m
  let known := constants m
  let v := if known.premises.isEmpty || !Captures.implicit known.left known.right known.premises
    then known
    else constants <| Captures.resolveBinders
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar l) known m
  let bodies := (Mettapedia.OSLF.MeTTaIL.CoreReduction.bodyNames v.context).filterMap fun x => do
    let k ← (Mettapedia.OSLF.MeTTaIL.CoreReduction.applicationDepths x v.left).min?
    guard (0 < k)
    return (x,k)
  let slots := Mettapedia.OSLF.MeTTaIL.CoreReduction.slotDepths l 0
  let candidates := slots v.left ++ slots v.right ++ v.premises.flatMap (premiseSlots l) ++ bodies
  -- A use as a whole value limits the depth available on opening a body.
  let shared := [v.left,v.right].flatMap fun p =>
    Captures.implicitSites [] (ArgumentSlots.term l v.context [] 0 p)
  let expanded := candidates.map fun (x,n) =>
    (x,shared.foldl (fun k u => if u.name == x then min k u.names.length else k) n)
  let atRoot := fun p => CollectionLiteralKinds.rekind l none
    (ArgumentSlots.term l v.context expanded 0 p)
  Movements.change {Change.identity with term := atRoot} v

def header (d : LogicRelationDecl) : Decode JudgmentTelescopes.Header := do
  return {name := d.name, inputs := ← d.argTypes.mapM (JudgmentTelescopes.ordinary ""), outputs := [],
          externalRelation := true}

theorem header_ordinary (d : LogicRelationDecl) {h : JudgmentTelescopes.Header}
    (made : header d = .ok h) :
    h.name = d.name ∧ h.observation = .ordinary ∧ h.outputs = [] := by
  obtain ⟨_,_,eq⟩ := SortReadback.bind_ok made
  cases eq
  exact ⟨rfl,rfl,rfl⟩

/-- The sort that the declaration of a judgment gives to an argument. -/
def argumentSort (l : LanguageDef.Source) : InductiveSyntax.Term → Option TypeExpr
  | .name s => do guard (l.types.any (·.name == s)); return .base s
  | .arrow a b => return .arrow (← argumentSort l a) (← argumentSort l b)
  | .app (.name k) a => do
    let kind ← [CollType.hashBag,.hashSet,.vec].find? (JudgmentTelescopes.collTypeName · == k)
    return .collection kind (← argumentSort l a)
  | _ => none

/-- The signature of a declared judgment, if the type of no argument depends
on a value. -/
def signature? (l : LanguageDef.Source) (h : JudgmentTelescopes.Header) : Option LogicRelationDecl := do
  guard (h.fields.all fun a => a.locals.isEmpty && !l.types.any (·.name == a.name))
  return ⟨h.name,← h.fields.mapM fun a => argumentSort l a.result⟩

def declaredSignatures (src : Selection) (l : LanguageDef.Source) : List LogicRelationDecl :=
  (JudgmentTelescopes.headers src.parts).filterMap (signature? l)

def called : Judgments.Premise → List String
  | .call c => [c.head]
  | .assuming c ps => c.head :: ps.flatMap called
  | .fresh _ _ ps => ps.flatMap called
  | .proving .. => []
termination_by p => sizeOf p
decreasing_by all_goals simp_wf; decreasing_tactic

/-- The conclusion and every premise, including calls inside local scopes
and the generated judgments for negative calls. These heads determine how
far the declaration must look ahead for its signatures. -/
def inferenceHeads (r : JudgmentTelescopes.Rule) : List String :=
  r.conclusion.head :: r.premises.flatMap called

/-- The solver for applied parameters reconstructs each supplied signature
in the grammar at this occurrence. An unrelated later declaration can use
a sort that is unavailable there. Keep all declarations for the separate
formation check of the full signature. -/
def inferenceSignatures (r : JudgmentTelescopes.Rule) (js : List LogicRelationDecl) :=
  let uses := inferenceHeads r
  js.filter fun j => uses.contains j.name

theorem inferenceSignatures_find (r : JudgmentTelescopes.Rule) (js : List LogicRelationDecl)
    {name : String} (used : name ∈ inferenceHeads r) :
    (inferenceSignatures r js).find? (·.name == name) = js.find? (·.name == name) := by
  rw [inferenceSignatures, List.find?_filter]
  congr 1
  funext j
  by_cases same : j.name = name
  · simp [same, used]
  · simp [same]

def inferRule (src : Selection) (l : LanguageDef.Source) (r : JudgmentTelescopes.Rule) :
    Decode JudgmentTelescopes.Rule := do
  let g := grammar src src.parts.length
  let rule ← InferenceVariables.read l (JudgmentTelescopes.headers src.parts)
    (inferenceSignatures r (declaredSignatures src g)) (argumentSort g) r
  for field in rule.arguments.drop r.arguments.length do
    for head in g.terms do
      if head.params.isEmpty && (head.label == field.name ||
          head.syntaxPattern == [.terminal field.name]) then
        throw s!"undeclared parameter {field.name} in {r.name} also spells the constructor {head.label}"
  if src.parts.any (fun | .objects (.inductives _) => true | _ => false) then
    return IndexedParameters.complete src.parts rule
  return rule

/-- A forward judgment call waits for its signature. Its names resolve
when the declaration becomes available. Already resolved clauses keep
their earlier vocabulary. -/
def available (src : Selection) (s : Site) : Site := Id.run do
  let .inference r := s.statement | return s
  let uses := inferenceHeads r
  let n := (JudgmentTelescopes.headers src.parts).foldl (fun k h =>
    if uses.contains h.name then max k (h.afterObjects.getD 0) else k) s.afterObjects
  return {s with afterObjects := n}

theorem available_origin (src : Selection) (s : Site) :
    (available src s).origin = s.origin := by
  cases s with
  | mk o v k => cases v <;> rfl

open Mettapedia.OSLF.MeTTaIL.CoreReduction
  (Direction guardAnchors boundFreshness)

def direction (m : Movements.Movement) :=
  if m.producesEquation then Direction.equation else .rewrite

def asRule (m : Movements.Movement) : RewriteRule :=
  ⟨m.label,m.context,m.premises.filterMap projection,m.left,m.right,none⟩

/-- Lexical binders and quantified members are not literal free names. -/
def literalNames (bound : List String) (p : ParametricDecode.Hypothesis TypeExpr) : List String :=
  Motion.LocalReplies.fold (R := List String → List String) (fun p inner bound => match p with
    | .absent x _ => if bound.contains x || (Captures.binder? x).isSome then [] else [x]
    | .each _ x _ | .fresh x _ _ => inner.flatMap (· (x :: bound))
    | _ => inner.flatMap (· bound)) p bound

/-- A relation call and both ends of a movement premise can assign
formals. A support test asks a question. The private assignments of a
member test do not leave their quantifier. -/
def assignments : ParametricDecode.Hypothesis TypeExpr → List String
  | .call c => c.args.flatMap ModuleGrammar.Movements.names
  | .proving _ _ _ a b => ModuleGrammar.Movements.names a ++ ModuleGrammar.Movements.names b
  | _ => []

def supplied (m : Movements.Movement) :=
  ModuleGrammar.Movements.names m.left ++ m.premises.flatMap assignments

/-- A name is a formal if the context declares it or if the rule uses it
outside an exclusion. -/
def formals (m : Movements.Movement) : List String :=
  m.context.map Prod.fst ++ ModuleGrammar.Movements.missing m

/-- The binders of the rule around each formal. A declared name is always
the parameter. -/
def anchors (l : LanguageDef.Source) (m : Movements.Movement) :=
  Captures.anchors (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar l)
    (m.context.map Prod.fst) m

/-- The type projection cannot express local assumptions or fresh names.
Inspect the original premise tree, masking names bound inside it. -/
def scopeConflicts (anchors : Mettapedia.OSLF.MeTTaIL.CoreReduction.Anchors)
    (p : ParametricDecode.Hypothesis TypeExpr) : List String :=
  Motion.LocalReplies.fold (R := Mettapedia.OSLF.MeTTaIL.CoreReduction.Anchors → List String)
    (fun p inner anchors => match p with
      | .absent x t =>
        (Mettapedia.OSLF.MeTTaIL.CoreReduction.conflict anchors (.freshness ⟨x,t⟩)).toList
      | .each _ x _ | .fresh x _ _ =>
        inner.flatMap (· (anchors.filter (fun a => a.1 != x && a.2.1 != x)))
      | _ => inner.flatMap (· anchors)) p anchors

/-- A binder named in a local exclusion may shadow a global constructor
with the same spelling. Check the original spelling before resolving
nullary heads. -/
def checkNames (l : LanguageDef.Source) (m : Movements.Movement) : Decode Unit := do
  if let some x := (m.premises.flatMap (scopeConflicts (anchors l m))).head? then
    throw s!"a local freshness subject contains the excluded name {x} in {m.label}"
  let written := LanguageDef.Source.patternBinderNames m.left ++ LanguageDef.Source.patternBinderNames m.right
  let remains := fun p => LanguageDef.Source.patternBinderNames (Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve [] p)
  for p in m.premises do
    let .absent x _ := p | continue
    if written.contains x && !(m.context.map Prod.fst).contains x &&
        !(remains m.left ++ remains m.right).contains x then
      throw s!"the freshness test in {m.label} names the binder of a substitution"

def asked (hs : List JudgmentTelescopes.Header) (seen : List Captures.Place) :
    ParametricDecode.Hypothesis TypeExpr → List String :=
  Motion.LocalReplies.fold fun p children =>
    let root := fun t => (Captures.implicitSites [] t).filterMap fun u =>
      if u.names.isEmpty then some u.name else none
    match p with
    | .call c =>
      let n := ((hs.find? (·.name == c.head)).map (·.inputs.length)).getD c.args.length
      (c.args.take n).flatMap root
    | .proving (.holds .equation) [] _ a b | .proving .apart [] _ a b => root a ++ root b
    | .proving _ [] _ (.fvar _) _ => []
    | .proving _ [] _ x _ => root x
    | .each xs x _ =>
      if (Captures.decisive [] seen xs).any (!·.names.isEmpty) then []
      else children.flatten.filter (· != x)
    | _ => []

/-- An input to a guard cannot supply its own missing binder. The output
of a judgment, or a step opened on a body, can supply a place. -/
def checkInputs (hs : List JudgmentTelescopes.Header) (l : LanguageDef.Source) (m : Movements.Movement) :
    Decode Unit := do
  let shape := lexical l m
  let outputs := shape.premises.flatMap fun p => match p with
    | .call c =>
      let n := ((hs.find? (·.name == c.head)).map (·.inputs.length)).getD c.args.length
      ((c.args.drop n).flatMap InferenceVariables.names).map Captures.root
    | _ => []
  let steps := shape.premises.filter fun
    | .call _ | .proving (.holds .equation) .. | .proving .apart .. => false
    | _ => true
  let seen := outputs ++ (Captures.places l {shape with premises := steps} []).filter (!·.source)
  let binders := LanguageDef.Source.patternBinderNames shape.left ++ LanguageDef.Source.patternBinderNames shape.right
  for x in shape.premises.flatMap (asked hs seen) do
    if (m.context.map Prod.fst).contains x then continue
    match Captures.decisive [] seen x with
    | some site =>
      unless site.names.isEmpty do throw s!"the condition in {m.label} asks for {x} outside its binders"
    | none =>
      if binders.contains x then throw s!"the condition in {m.label} names the absent binder {x}"

/-- Only movement queries may introduce an open relation. A declaration
of the same name remains authoritative, including its input/output split. -/
def signatureHints (src : Selection) (l : LanguageDef.Source) : Decode (List LogicRelationDecl) := do
  let headers := JudgmentTelescopes.headers src.parts
  for m in src.sites.filterMap ordinary do
    unless m.premises.isEmpty do
      checkNames l m
      checkInputs headers l m
  let known := headers.map (·.name)
  let problems := src.sites.filterMap fun site => do
    let m := lexical (grammar src site.afterObjects) (← ordinary site)
    return (schema m, candidates l m)
  let wanted := LanguageSortInference.queriedRelations problems
  if wanted.all fun p => known.contains p.1 then return []
  let declared := declaredSignatures src l
  let inferred ← (LanguageSortInference.inferSignatures l declared problems).mapError reprStr
  return inferred.filter fun h => !(known.contains h.name)

/-! ### Names without a declaration

A rule in a context holds for all values of that context. A name of the
rule is never fixed to a value: renaming it cannot change the rule, and
a step stays a step under every substitution for the context. This is
also the meaning of a name that only the result has, and of a declared
name that stands nowhere.

If the context leaves out a name, the positions of the name give its
sort. A field of a constructor and an argument of a call fix it, also in
the term of an exclusion. The end of a step does not, because a step can
change the sort, and neither does an exclusion of which the name is the
whole term. A name that is one whole side and stands nowhere else takes
the sort of the other side. With every sort instead, an unrelated new sort
of the language would change the rule. If the other side has no sort
either, a step stays inside one sort, and each sort gives one reading of
the rule. An equation between two such names has no reading. The end of a
step in a premise is like the side of a step: such a premise asks whether
there is a step at all, and each sort gives one reading. -/

/-- A term without names that brings no sort. -/
def blank : Pattern := .apply "" []

def lone : Pattern → List String
  | .fvar x => [x]
  | _ => []

/-- The names of an end that is more than a name. -/
def inner (p : Pattern) : List String :=
  if (lone p).isEmpty then ModuleGrammar.Movements.names p else []

/-- The names of a premise at positions that have a sort. The end of a step
has none, and neither has a name that is the whole subject of an exclusion. -/
def placed : ParametricDecode.Hypothesis TypeExpr → List String := Motion.LocalReplies.fold fun p within =>
  match p with
  | .call c => c.args.flatMap ModuleGrammar.Movements.names
  | .assuming c _ => c.args.flatMap ModuleGrammar.Movements.names ++ within.flatten
  | .proving _ _ none a b => inner a ++ inner b
  | .proving _ _ _ a b => ModuleGrammar.Movements.names a ++ ModuleGrammar.Movements.names b
  | .absent _ t => inner t
  | .fresh x _ _ => within.flatten.filter (· != x)
  | .each xs x _ => xs :: within.flatten.filter (· != x)

/-- The names of a premise at an end without a sort. -/
def atEnds : ParametricDecode.Hypothesis TypeExpr → List String := Motion.LocalReplies.fold fun p within =>
  match p with
  | .proving _ _ none a b => lone a ++ lone b
  | .fresh x _ _ | .each _ x _ => within.flatten.filter (· != x)
  | _ => within.flatten

/-- Undeclared names that stand only at the ends of steps. The two sides of
an equation have one sort and fix it, unless they are the same name. If
nothing else names two bare sides, the right one follows the left one. -/
def openEnds (m : Movements.Movement) : List String :=
  let bare := match m.left,m.right with
    | .fvar x,.fvar y => if x == y || !m.producesEquation then [x,y] else []
    | _,_ => []
  let side := if m.producesEquation && bare.isEmpty then ModuleGrammar.Movements.names else inner
  let fixed := m.context.map Prod.fst ++ side m.left ++ side m.right ++ m.premises.flatMap placed
  let ends := (m.premises.flatMap atEnds).eraseDups.filter (!fixed.contains ·)
  ends ++ if bare.any (fixed ++ ends).contains then [] else bare.take 1

/-- One reading of the rule for every choice of sorts for its open ends. -/
def openings (l : LanguageDef.Source) (m : Movements.Movement) : List Movements.Movement :=
  (FormationChoices.contexts (l.types.map fun t => .base t.name) (openEnds m)).map fun more =>
    {m with context := m.context ++ more}

/-- Both ends of a step at one sort, if `joined`, or each at the sorts of
its own root. Equal ends have the same sorts. -/
def ends (joined : Bool) : Premise → List (List Premise)
  | .congruence a b =>
    if a = b then [[.congruence a b]] else
      (if joined then [[.congruence a b]] else []) ++ [[.congruence a blank,.congruence blank b]]
  | .forAll xs x p => (ends joined p).map fun ps => ps.map (.forAll xs x)
  | p => [[p]]

/-- The readings of a rule in which a step changes the sort. A name that is
a whole side is left out, or compared with the other side at the end. The
sides of an equation have one sort. If both are names, only the premises
can give it, and no end of a step does. -/
def apart (l : LanguageDef.Source) (m : Movements.Movement) (premises : List Premise) :
    List (Schema × List TypeExpr) := do
  let equated := m.producesEquation && !(lone m.left).isEmpty && !(lone m.right).isEmpty
  let bare := !m.producesEquation || equated
  let root := fun p => if bare && !(lone p).isEmpty then blank else p
  let ps ← premises.mapM (ends !equated)
  let sides := [Premise.congruence m.left m.right]
  let last ← if equated then [sides] else if bare then [[],sides] else [[]]
  let sorts := EquationSortInference.candidates l ⟨m.label,m.context,[],root m.left,root m.right,none⟩
  return (⟨m.context,ps.flatten ++ last,root m.left,root m.right⟩,
    if sorts.isEmpty && bare then [.base ""] else sorts)

/-- The ends of steps whose sorts the author states. -/
def stated (m : Movements.Movement) : List (Pattern × TypeExpr) :=
  m.premises.flatMap fun
    | .proving _ _ (some (s,t)) a b => [(a,s),(b,t)]
    | _ => []

/-- Add the sorts of the names without a declaration. The signatures of the
declared judgments come first. An argument that is written without the
constructor of its carrier does not fit them, so they are not required. -/
def fill (l : LanguageDef.Source) (declared js : List LogicRelationDecl) (m : Movements.Movement) :
    Decode Movements.Movement := do
  let needed := ModuleGrammar.Movements.missing m
  if needed.isEmpty then return m
  let l := Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar l
  -- At the root, a bare collection has no enclosing field. Its
  -- constructor elements can still determine a unique rest sort.
  let hinted := match m.left with
    | .collection k xs (some tail) => Id.run do
      if !(needed.contains tail) then return m
      let types := (xs.flatMap (fun x =>
        (EquationSortInference.rootSorts l m.context x).getD [])).eraseDups
      let [t] := types | return m
      return {m with context := m.context ++ [(tail,.collection k t)]}
    | _ => m
  -- An end at a stated sort is an argument of a call with that sort.
  let known := stated m
  let steps := m.premises.filterMap fun
    | .proving _ _ (some _) _ _ => none
    | p => sorting p
  let premises := if known.isEmpty then steps else .relationQuery "$ends" (known.map Prod.fst) :: steps
  let read (js : List LogicRelationDecl) (s : Schema) (types : List TypeExpr) :
      Decode (List (String × TypeExpr)) := do
    let sorts := SchemaSortInference.signatureSorts (⟨"$ends",known.map Prod.snd⟩ :: js)
    let found ← (SchemaSortInference.inferTypeContext l sorts s types).mapError
      fun e => s!"{m.label}: {reprStr e}"
    needed.mapM fun x => do
      let some a := found.lookup x | throw s!"undetermined variable {x} in {m.label}"
      return (x,a)
  let attempt (js : List LogicRelationDecl) : Decode (List (String × TypeExpr)) :=
    match read js ⟨hinted.context,premises,m.left,m.right⟩ (candidates l hinted) with
    | .ok extra => .ok extra
    | .error e =>
      match ((apart l hinted premises).filterMap fun (s,ts) => (read js s ts).toOption).eraseDups with
      | [extra] => .ok extra
      | _ => .error e
  let extra ← match attempt (declared ++ js) with
    | .ok extra => pure extra
    | .error e => match attempt js with
      | .ok extra => pure extra
      | .error _ => (ParametricInputs.ordinary l m needed).mapError fun _ => e
  return {m with context := m.context ++ extra}

def spellings (l : LanguageDef.Source) (m : Movements.Movement) : List Movements.Movement := do
  let w := JudgmentViews.views l
  let ps ← m.premises.mapM (ModuleGrammar.Movements.conditions l)
  let left ← CollectionViews.term w m.left
  let right ← CollectionViews.term w m.right
  return {m with premises := ps, left, right}

def checks (e : Entry) (js : Signature) (advice : Motion.Advice) (site : Site) : Bool := Id.run do
  let some r := Motion.lower e js (advice e site) site | return false
  let some h := propose e (Motion.allowance e) r.formation | return false
  return replay e _ h

def registrations (src : Selection) (s : Site) : List (Option String × String) := Id.run do
  let some m := ordinary s | return []
  if (m.premises.flatMap (literalNames (m.context.map Prod.fst))).isEmpty then return []
  let m := lexical (grammar src s.afterObjects) m
  return (m.premises.flatMap (literalNames (formals m))).map (none,·)

def nominals (words : List (Option String × String)) (added pending : List String) :
    List JudgmentTelescopes.Section → List JudgmentTelescopes.Section
  | [] => []
  | .objects (.types ss) :: xs =>
    .objects (.types ss) :: nominals words added (pending ++ ss.map (·.name)) xs
  | .objects (.terms fs bare lines) :: xs =>
    let sorts := (pending ++ fs.map (·.category)).eraseDups.filter (!added.contains ·)
    let more : List GrammarRule := sorts.flatMap fun sort =>
      let labels := ((words.filter (fun p => p.1.all (· == sort))).map Prod.snd).eraseDups
      labels.map fun value =>
        {label := Motion.nominalHead sort value, category := sort, params := [], syntaxPattern := []}
    .objects (.terms (fs ++ more) bare lines) :: nominals words (sorts ++ added) [] xs
  | head :: xs => head :: nominals words added pending xs

/-- There need not be a constructor declaration between a type and
its first use. Make room for a nominal in that lexical scope, moving
just the object cutoffs of the subsequent declarations. -/
def nominalSlots (src : Selection) (words : List (Option String × String)) : Selection :=
  let needs : Block → Bool
    | .types ts => ts.any fun t => words.any fun p => p.1.all (· == t.name)
    | _ => false
  let parts := src.parts.flatMap fun
    | .objects b => if needs b then [.objects b,.objects (.terms [])] else [.objects b]
    | row => [row]
  let objects := src.parts.filterMap fun | .objects b => some b | _ => none
  let placed := src.sites.map fun row =>
    MovementTelescopes.shift ((objects.take row.afterObjects).countP needs) row
  show Selection from ⟨⟨JudgmentTelescopes.locate 0 parts,placed⟩,src.target,by
    simp only [placed,List.map_map]
    exact src.distinct⟩

/-- Local declarations and a family's finite vocabulary introduce names
in the same lexical scopes. Neither changes the address of a rule. -/
def register (src : Selection) (names : List (Option String × String)) : Selection :=
  if names.isEmpty then src else
    let out := nominalSlots src names
    {out with parts := nominals names [] [] out.parts}

theorem registered_sites (src : Selection) (names : List (Option String × String)) :
    (register src names).sites.map Site.origin = src.sites.map Site.origin := by
  unfold register
  split
  · rfl
  · simp only [nominalSlots,List.map_map]; rfl

/-- Only names mentioned by the source receive distinguished leaves.
Terms of the same spelling at different sorts keep different types. -/
def withNominals (src : Selection) : Selection :=
  register src (src.sites.flatMap (registrations src)).eraseDups

theorem nominal_sites (src : Selection) :
    (withNominals src).sites.map Site.origin = src.sites.map Site.origin :=
  registered_sites src _

/-- Extend an already selected presentation without redeclaring a
name supplied by an earlier rule. Only declared sorts have slots. -/
def withObjects (names : List (String × String)) (src : Selection) : Selection :=
  let declared := (grammar src src.parts.length).terms
  register src <| names.eraseDups.filterMap fun (s,x) =>
    if declared.any (·.label == Motion.nominalHead s x) then none else some (some s,x)

theorem object_sites (names : List (String × String)) (src : Selection) :
    (withObjects names src).sites.map Site.origin = src.sites.map Site.origin :=
  registered_sites src _

mutual

def mark (l : LanguageDef.Source) (bound : List String) :
    ParametricDecode.Hypothesis TypeExpr → Decode (ParametricDecode.Hypothesis TypeExpr)
  | .absent x t => do
    if bound.contains x then return .absent x t
    let some r := l.terms.find? fun r => Motion.nominalName? r.label == some x
      | throw s!"no sort is available for literal {x}"
    return .absent r.label t
  | .each v x q => return .each v x (← mark l (x :: bound) q)
  | .fresh x a ps => return .fresh x a (← marks l (x :: bound) ps)
  | .assuming c ps => return .assuming c (← marks l bound ps)
  | p => pure p
termination_by structural p => p

def marks (l : LanguageDef.Source) (bound : List String) : List (ParametricDecode.Hypothesis TypeExpr) →
    Decode (List (ParametricDecode.Hypothesis TypeExpr))
  | [] => return []
  | p :: ps => return (← mark l bound p) :: (← marks l bound ps)
termination_by structural ps => ps

end

/-- At implicit binder occurrences reconstruct the declared application
before reading the term. The order and sorts of the dependencies matter. -/
def captured (l : LanguageDef.Source) (m : Movements.Movement) : Decode Movements.Movement := do
  unless m.producesEquation do
    let captures := supplied m
    for x in SortedRewriting.restNames m.right do
      unless captures.contains x do throw s!"unbound result collection {x} in {m.label}"
  unless Captures.implicit m.left m.right m.premises do return m
  Captures.read (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar l) m

def dependencies (l : LanguageDef.Source) (m : Movements.Movement) : Decode Movements.Movement := do
  let v ← captured l m
  return {v with premises := ← marks l (v.context.map Prod.fst) v.premises}

def resolveAt (src : Selection) (e : Entry) (ds : Signature) (advice : Motion.Advice)
    (js : List LogicRelationDecl) (site : Site) : Decode Site := do
  let l := grammar src site.afterObjects
  if let .inference r := site.statement then
    let ready := available src site
    let known := if ready.afterObjects == site.afterObjects then l else grammar src ready.afterObjects
    return {ready with statement := .inference (← inferRule src known r)}
  let some m := ordinary site | return site
  let m ← fill l (declaredSignatures src l) js (lexical l m)
  let m ← dependencies l m
  let choices := spellings l m
  let atSite := fun v => {site with statement := .movement (.ofSyntax v)}
  match choices with
  | [v] => return atSite v
  | _ =>
    let viable := (choices.map atSite).filter (checks e ds advice)
    match viable with
    | [s] => return s
    | [] => throw s!"no well-formed collection reading in {m.label}"
    | _ => throw s!"ambiguous collection literal in {m.label}"

def resolve (written : Selection) (advice : Motion.Advice) : Decode Selection := do
  let src ← withDenials written
  let g := grammar src src.parts.length
  let hasInferences := src.sites.any fun s => s.statement matches .inference _
  if !hasInferences && g.terms.isEmpty && (src.sites.flatMap (registrations src)).isEmpty then return src
  let js ← signatureHints src g
  let hs ← js.mapM header
  let out := if hs.isEmpty then src else {src with parts := src.parts ++ [.judgments hs]}
  let out := withNominals out
  let e ← assemble out.parts (Motion.collections out)
  let some ds := signature e (JudgmentTelescopes.headers out.parts)
    | throw "ill-scoped dependent judgment signature"
  let sites ← out.sites.mapM (resolveAt out e ds advice js)
  if same : sites.map Site.origin = src.sites.map Site.origin then
    return ⟨⟨out.parts,sites⟩,src.target,by rw [same]; exact src.distinct⟩
  else throw "movement declaration positions changed"

theorem origins {src response : Selection} {advice}
    (made : resolve src advice = .ok response) :
    response.sites.map Site.origin = src.sites.map Site.origin ∧ response.target = src.target := by
  unfold resolve at made
  obtain ⟨selected,read,made⟩ := SortReadback.bind_ok made
  obtain ⟨sites,target⟩ := denial_origins read
  rw [← sites,← target]
  dsimp only at made
  split at made
  · cases made; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,made⟩ := SortReadback.bind_ok made
  obtain ⟨_,_,made⟩ := SortReadback.bind_ok made
  obtain ⟨_,_,made⟩ := SortReadback.bind_ok made
  split at made
  · obtain ⟨_,_,made⟩ := SortReadback.bind_ok made
    split at made
    · rename_i same
      cases made
      exact ⟨same,rfl⟩
    · contradiction
  · contradiction

/-- The declarations admit several readings of an unannotated
projection. A binder group shares one domain. Each slot still occupies
its own de Bruijn position. -/
def projectionTypes (sorts : List TypeExpr) : Pattern → List TypeExpr := fun p => Id.run do
  let rec choices (domains : List TypeExpr) : Pattern → List TypeExpr
    | .bvar i => domains[i]?.toList
    | .lambda _ t => sorts.flatMap fun a => (choices (a :: domains) t).map (.arrow a)
    | .multiLambda k _ t => sorts.flatMap fun a =>
      let block := List.replicate k a
      (choices (block ++ domains) t).map (fun b => block.foldr .arrow b)
    | _ => []
  return (choices [] (Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] p)).eraseDups

def alternatives (sorts : List TypeExpr) (m : Movements.Movement) : List TypeExpr :=
  let left := projectionTypes sorts m.left
  if left.isEmpty then [] else
    let right := projectionTypes sorts m.right
    left.filter right.contains

theorem at_both {sorts : List TypeExpr} {m : Movements.Movement} {t : TypeExpr}
    (member : t ∈ alternatives sorts m) :
    t ∈ projectionTypes sorts m.left ∧ t ∈ projectionTypes sorts m.right := by
  unfold alternatives at member
  dsimp only at member
  split at member
  · contradiction
  · simpa using member

/-- Distinguish typed readings at one occurrence without creating
an additional source rule. Every reading still passes the ordinary
dependent formation check. -/
def projectedParameters (l : LanguageDef.Source) (m : Movements.Movement) : List Movements.Movement :=
  let types := (l.types.map fun t => TypeExpr.base t.name) ++
    (l.terms.flatMap (·.params)).filterMap WellSorted.parameterType?
  let atSide := fun x p => (projectionTypes types.eraseDups p).map fun t =>
    {m with context := [(x,t)]}
  match m.left,m.right with
  | .fvar x,p | p,.fvar x => atSide x p
  | _,_ => []

def choices (src : Selection) (s : Site) : List Site := Id.run do
  let some m := ordinary s | return [s]
  let closed := m.context.isEmpty && m.premises.isEmpty
  unless closed || !(openEnds m).isEmpty do return [s]
  let l := grammar src s.afterObjects
  let v := lexical l m
  let variants :=
    if !(openEnds v).isEmpty then openings l v
    else if closed then
      projectedParameters l v ++ (alternatives (l.types.map fun t => TypeExpr.base t.name) v).map fun _ => v
    else []
  if variants.isEmpty then return [s]
  return variants.zipIdx.map fun (q,i) =>
    {s with origin := {s.origin with reading := i}, statement := .movement (.ofSyntax q)}

def enumerate (src : Selection) : Decode Selection := do
  let sites := src.sites.flatMap (choices src)
  if h : (sites.map Site.origin).Nodup then
    return ⟨⟨src.parts,sites⟩,src.target,h⟩
  else throw "duplicated occurrence among the possible endpoint types"

/-- The dependency domains recovered by the grammar extend the original
parameter. Keep the actual codomain of an indexed field, including its
indices. Formation checks each resulting dependent argument. -/
def extendDomain (original : InductiveSyntax.Term) (prior : TypeExpr) :
    TypeExpr → Decode InductiveSyntax.Term
  | .arrow a b => do
    if prior == .arrow a b then return original
    return .arrow (← JudgmentTelescopes.simple a) (← extendDomain original prior b)
  | t => do
    unless prior == t do throw "the original result of a captured slot changed"
    return original

def indexedTest (site : Site) : Bool := Id.run do
  let .movement m := site.statement | return false
  unless m.context.any (·.2.isRight) do return false
  -- A declared name in a member test is already an indexed operand.
  -- Only an external spelling may refer to a lexical binder.
  let names := m.context.map Prod.fst
  if m.premises.any (fun p => !(literalNames names p).isEmpty) then return true
  let concrete := m.context.all (fun (_,ty) => match ty with
    | .inr (.name x) => x != "Type"
    | .inl (.base x) => x != "Type"
    | _ => false)
  return concrete && Captures.implicit m.left m.right m.premises

/-- A joined or parameterized rule may be represented entirely by
operation telescopes. Use the same lexical freshness test at its
declaration. The grammatical shape proposes only dependency domains. -/
def protect (src : Selection) : Decode Selection := do
  if !src.sites.any indexedTest then return src
  let e ← assemble src.parts (Motion.collections src)
  let sites ← src.sites.mapM fun site => do
    if !indexedTest site then return site
    let .movement m := site.statement | throw "expected a movement"
    let some active := e.atPosition (some site.afterObjects) | throw "missing declaration scope"
    let some args := m.context.mapM fun (x,a) =>
        return ContextualOperationDeclarations.Argument.mk x [] (← Motion.domain a)
      | throw "malformed parameter types"
    let some env := parameters active args | throw "malformed movement parameters"
    let some sorts := Objects.parameters active env.context | throw "unknown local dependency sorts"
    let names := m.context.map Prod.fst
    unless sorts.length = names.length do throw "wrong number of dependency sorts"
    let raw : Movements.Movement :=
      ⟨m.label,names.zip sorts,m.premises,m.producesEquation,m.left,m.right⟩
    let visible := grammar src site.afterObjects
    checkNames visible raw
    let ops := (active.view.filter Objects.fields).filterMap (Objects.production active)
    let l := {visible with terms := ops, types := visible.types ++ Objects.families active visible}
    let checked ← dependencies l (lexical l raw)
    let context ← (m.context.zip sorts).mapM fun ((x,domain),ty) => do
      let some result := checked.context.lookup x | throw "lost a rule parameter"
      let original ← match domain with
        | .inl a => JudgmentTelescopes.simple a
        | .inr a => pure a
      return (x,(Sum.inr (← extendDomain original ty result) : TypeExpr ⊕ InductiveSyntax.Term))
    let out := {m with context, premises := checked.premises, left := checked.left, right := checked.right}
    return {site with statement := .movement out}
  if same : sites.map Site.origin = src.sites.map Site.origin then
    return ⟨⟨src.parts,sites⟩,src.target,by rw [same]; exact src.distinct⟩
  else throw "a guard changed its declaration position"

end Ordinary

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
