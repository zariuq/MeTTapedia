module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualOrdinary
public import Mettapedia.GSLT.Compilation.Correctness.DependentGrammar
public import Mettapedia.GSLT.Compilation.Correctness.CollectionFormations
public import Mettapedia.GSLT.Compilation.Correctness.FormationLaws
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryArguments

/-!
# Reading a conversion at its declared indices

One literal can have several typed readings at the same source position.
Read the two operands before deciding whether the equation is structural.
For a sort with a declared conversion judgment, both diagonal premises
and the conclusion use the same fresh index variables.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Formation

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource
open MovementTelescopes (Site Statement Selection)
open LbnfDecode (Decode)
open DependentJudgments

/-- The order of successfully formed alternatives is part of an occurrence. -/
def readings (s : Site) (choices : List Statement) : List Site :=
  choices.zipIdx.map fun (v,i) =>
    {s with statement := v, origin := {s.origin with reading := i}}

theorem origin (s : Site) (choices : List Statement) (x : Site) (h : x ∈ readings s choices) :
    x.origin = {s.origin with reading := x.origin.reading} ∧
    choices[x.origin.reading]? = some x.statement ∧ x.afterObjects = s.afterObjects := by
  obtain ⟨⟨v,i⟩,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,by simpa using List.mem_zipIdx_iff_getElem?.mp mem,rfl⟩

def rule (i : Judgments.Inference) : Decode JudgmentTelescopes.Rule := do
  let args ← i.context.mapM (fun (n,t) => JudgmentTelescopes.ordinary n t)
  return ⟨i.name,args,i.premises,i.conclusion,none,[]⟩

def guardReadings (l : LanguageDef.Source) (m : Movements.Movement) :
    ParametricDecode.Hypothesis TypeExpr → List Judgments.Premise
  | .call c => [.call c]
  | .proving k [] (some (a,b)) x y => [.proving k a b x y]
  | .proving k [] none x y => do
    let a ← (EquationSortInference.rootSorts l m.context x).getD []
    let b ← (EquationSortInference.rootSorts l m.context y).getD []
    return .proving k a b x y
  | _ => []

def instanceAt (h : FormationLaws.Header) (s : Site) (m : Movements.Movement)
    (gs : List Judgments.Premise) : FormationLaws.Record :=
  ⟨s.origin.position,h.carrier,h.declaration,
    FormationLaws.formals (m.context.map Prod.fst) 0 h.indices,
    ⟨m.label,m.context,[],m.left,m.right,none⟩,gs⟩

/-- The two formation tests are additional premises of the original
law, including when both endpoints have the same term spelling. -/
theorem diagonals (h : FormationLaws.Header) (s : Site) (m : Movements.Movement)
    (gs : List Judgments.Premise) :
    let r := instanceAt h s m gs
    r.inference.premises = gs ++ [.call (r.call m.left m.left),.call (r.call m.right m.right)] ∧
    r.inference.conclusion = r.call m.left m.right ∧
    r.indices.map Prod.snd = h.indices ∧
    ((m.context.map Prod.fst).Nodup →
      (m.context.map Prod.fst ++ r.indices.map Prod.fst).Nodup) := by
  exact ⟨rfl,rfl,FormationLaws.formal_sorts _ _ _,FormationLaws.formal_fresh _ _ _⟩

def diagonalRules (l : LanguageDef.Source) (hs : List FormationLaws.Header) (e : Entry)
    (ds : Signature) (advice : Motion.Advice) (s : Site) (m : Movements.Movement) :
    Decode (List Statement) := do
  let raw := Statement.movement (.ofSyntax m)
  let current := {s with statement := raw}
  if !m.producesEquation || hs.isEmpty then return [raw]
  let some r := Motion.lower e ds (advice e current) current
    | throw s!"cannot read the two endpoints of {m.label}"
  let .equation t _ _ := r.conclusion | throw s!"expected an equation at {m.label}"
  let some ty := Objects.shape e t | throw s!"cannot recover the endpoint sort of {m.label}"
  let some h := FormationLaws.select hs ty | return [raw]
  let guards := m.premises.mapM (guardReadings l m)
  if guards.isEmpty then throw s!"unresolved formation premise at {m.label}"
  guards.mapM fun gs => do return .inference (← rule (instanceAt h s m gs).inference)

def inferenceReadings (l : LanguageDef.Source) (r : JudgmentTelescopes.Rule) : List Statement := do
  let ps ← r.premises.mapM (JudgmentViews.premise l)
  let c ← JudgmentViews.call l r.conclusion
  return .inference {r with premises := ps, conclusion := c}

/-- The declarations marked bare in the scope of this occurrence.
Two unqualified endpoints of the same collection kind share a carrier.
Explicit heads and independent arguments of a judgment remain independent. -/
def marked (src : Selection) (n : Nat) : List String :=
  ((src.parts.filterMap fun | .objects b => some b | _ => none).take n).flatMap fun
    | .terms _ bare _ => bare
    | _ => []

/-- A marked literal notation hides implicit competitors only at the
same result type and kind. The named constructor remains available. -/
def notationAt (l : LanguageDef.Source) (marks : List String) : LanguageDef.Source :=
  let priorities := l.terms.filterMap fun c => do
    guard (marks.contains c.label)
    return (c.category,← CollectionViews.kind c)
  {l with terms := l.terms.map fun c =>
    match CollectionViews.kind c with
    | some k =>
      if !marks.contains c.label && priorities.contains (c.category,k) then
        {c with collectionRepresentation := .wrapped}
      else c
    | none => c}

/-- Use the types of the elaborated endpoints to constrain a literal.
In particular a constructor returning D cannot supply a literal demanded
at P merely because the same collection type occurs inside it. -/
def endpoints (l : LanguageDef.Source) (e : Entry) (ds : Signature) (advice : Motion.Advice)
    (s : Site) (m v : Movements.Movement) : Bool := Id.run do
  let site := {s with statement := Statement.movement (.ofSyntax v)}
  let some r := Motion.lower e ds (advice e site) site | return false
  let .step x y := r.conclusion | return true
  let some a := Objects.shape e x.type | return true
  let some b := Objects.shape e y.type | return true
  return ResolvedCollections.endpointsFit l none m.left m.right v.left v.right a b

def unambiguous (marks : List String) (written : Pattern) (choices : List Pattern) : Bool :=
  match written with
  | .collection .. =>
    ((choices.filterMap ResolvedCollections.carrierHead).filter
      (fun head => !(marks.contains head))).eraseDups.length ≤ 1
  | _ => true

def expand (src : Selection) (hs : List FormationLaws.Header) (e : Entry) (ds : Signature)
    (advice : Motion.Advice) (js : List LogicRelationDecl) (s : Site) : Decode (List Site) := do
  let ready := Ordinary.available src s
  let marks := marked src ready.afterObjects
  let l := notationAt (Ordinary.grammar src ready.afterObjects) marks
  let valid := fun v => Ordinary.checks e ds advice {ready with statement := v}
  let proposals ← match s.statement with
    | .inference r => pure (inferenceReadings l (← Ordinary.inferRule src l r))
    | .movement x => do
      if (position s).isSome then return [s]
      let some m := x.ordinary? | do
        if hs.isEmpty || !x.producesEquation then return [s]
        throw "a formation equation needs an ordinary context"
      let parts ← (Ordinary.openings l (Ordinary.lexical l m)).mapM fun m => do
        let m ← Ordinary.fill l (Ordinary.declaredSignatures src l) js m
        let m ← Ordinary.dependencies l m
        let good := (Ordinary.spellings l m).eraseDups.filter fun a =>
          ResolvedCollections.paired l none marks m.left m.right a.left a.right &&
            endpoints l e ds advice s m a && valid (.movement (.ofSyntax a))
        unless unambiguous marks m.left (good.map (·.left)) &&
            unambiguous marks m.right (good.map (·.right)) do
          throw s!"ambiguous collection literal in {m.label}"
        return (← good.mapM (diagonalRules l hs e ds advice s)).flatten
      pure parts.flatten
  let choices := proposals.filter valid
  if choices.isEmpty then throw s!"no formed reading for {s.statement.name}"
  return readings ready choices

/-- The compiler enumerates all authored inferences of an application
before the inferences derived from its equations. A later imported block
can therefore precede an earlier equation. Keep each occurrence's scope
and preserve order within both groups. -/
def authored (written issued : Site) : Bool :=
  match written.statement,issued.statement with
  | .movement _,.inference _ => false
  | _,_ => true

def ordered (entries : List (Bool × Site)) : List Site :=
  (entries.filter Prod.fst ++ entries.filter (fun p => !p.1)).map Prod.snd

theorem ordered_perm (entries : List (Bool × Site)) :
    (ordered entries).Perm (entries.map Prod.snd) :=
  (List.filter_append_perm Prod.fst entries).map Prod.snd

/-- A parameter with a value for each member of a test is a vector, also if
the context leaves out its name. An exclusion about a binder of the rule is
no place of a value: it only takes the binder away from the parameter. -/
def answerKinds (src : Selection) : List CollType :=
  src.sites.flatMap fun s => match Ordinary.ordinary s with
    | some m =>
      let known := Ordinary.lexical (Ordinary.grammar src s.afterObjects) m
      let goal := Motion.outcome (.ofSyntax known)
      let asked := known.premises.filter fun p => (Captures.own p).isNone
      if (m.context.map Prod.fst ++ ModuleGrammar.Movements.missing known).any fun x =>
        0 < Motion.LocalReplies.level goal asked x then [.vec] else []
    | none => []

def assembleSites (written : Selection) (hs : List FormationLaws.Header)
    (advice : Motion.Advice) : Decode Selection := do
  let src ← withDenials written
  let g := Ordinary.grammar src src.parts.length
  let js ← Ordinary.signatureHints src g
  let headers ← js.mapM Ordinary.header
  let out := if headers.isEmpty then src else {src with parts := src.parts ++ [.judgments headers]}
  let out := Ordinary.withNominals out
  let e ← assemble out.parts (Motion.collections out ++ answerKinds out)
  let some ds := signature e (JudgmentTelescopes.headers out.parts)
    | throw "ill-scoped formation signature"
  let groups ← out.sites.mapM fun original => do
    let issued ← expand out hs e ds advice js original
    return issued.map fun row => (authored original row,row)
  let sites := ordered groups.flatten
  if unique : (sites.map Site.origin).Nodup then
    return ⟨⟨out.parts,sites⟩,src.target,unique⟩
  else throw "duplicated occurrence in a formed equation"

/-- Collect the annotations from precisely the selected application.
Their effect is discharged by the diagonal premises in assembleSites. -/
def annotated (selected : TheoryArguments.Selected) (advice : Motion.Advice) :
    Decode (Option Selection) := do
  let blocks := selected.blocks
  let role := fun b => (LbnfDecode.node b).toOption.map Prod.fst
  let markers := blocks.filter fun b => role b == some "BFormation"
  if markers.isEmpty then return none
  let (ann,_) ← Judgments.Decode.splitBlocks markers
  let (js,_) ← Judgments.Decode.splitBlocks (blocks.filter fun b => role b == some "BJudgments")
  unless (ann.formation.map Prod.fst).Nodup do throw "duplicate formation for a sort"
  let hs ← ann.formation.mapM (FormationLaws.header js.declarations)
  let src ← selected.read (fun o b =>
    if role b == some "BFormation" then pure {} else MovementTelescopes.sectionAt o b)
  return some (← assembleSites src hs advice)

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Formation
