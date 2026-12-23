module

public import Mettapedia.GSLT.Compilation.Correctness.Families.IndexedReadings

/-!
# Finite refinements of a written family

The search supplies a cone where the author left the receiving
routes open. For a presented shape the proposal also contains a
derivation for each required path equation. The same formation check
applies to a supplied cone and an authored one.

The triangles of an ordinary diagram are tested on the whole
interpretation. Finding one cone does not justify a universal claim
about all further refinements.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Refinement

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Receiving (Plan Hop positive)
open IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

open PresentedRoutes

/-- Position of the tip, one word per vertex and, for an explicit
presentation, one list of elementary edits per generator. -/
abbrev Proposal := Nat × List (List Nat) × List (List Edit)

def showWord (w : List Nat) : Atom := .expression (.symbol "word" :: w.map number)

def showEdit (e : Edit) : Atom :=
  .expression [.symbol "use",number e.1,showWord e.2.1,showWord e.2.2]

def showEdits (es : List Edit) : Atom := .expression (.symbol "edits" :: es.map showEdit)

def attach (p : Proposal) (shape : Atom) : Decode Atom := do
  let [objects,arrows] ← fields "diagram" shape | throw "expected a diagram without a cone"
  let vertices ← fields "stages" objects
  let some tip := vertices[p.1]? | throw "the proposed tip is outside the diagram"
  let routes := Atom.expression (.symbol "routes" :: p.2.1.map showWord)
  let choices := match arrows with
    | .expression [.symbol "presented",_,_] =>
      Atom.expression [.symbol "proved",routes,.expression (.symbol "proofs" :: p.2.2.map showEdits)]
    | _ => routes
  return .expression [.symbol "diagram",objects,arrows,.expression [.symbol "cone",tip,choices]]

/-- For a sampled supply an edge is present only at the specified
index. An absent row never becomes a self-loop. -/
def diagram : Atom → Decode Atom
  | d@(.expression [.symbol "diagram",_,_]) => return d
  | .expression [.symbol "fragment",vs,.expression [.symbol "offered",k,e],idx] => do
    let [j] ← fields "indices" idx | throw "expected one index for this sample"
    unless k == j do throw "the sample does not supply the selected index"
    return .expression [.symbol "diagram",vs,.expression [.symbol "arrows",e]]
  | .expression [.symbol "fragment",vs,es,idx] => do
    -- A fragment that selects every position in order has exactly
    -- the edges of the original diagram. Keep the written equations.
    let rows ← fields "arrows" (FamilyReading.Form.entries es).1
    let ns ← (← fields "indices" idx).mapM SourceOperands.natural
    unless ns == List.range rows.length do
      throw "a full diagram needs the original order of all generator positions"
    return .expression [.symbol "diagram",vs,es]
  | _ => throw "expected a diagram or sampled fragment"

def offer (p : Proposal) : Atom → Decode Atom
  | .expression [.symbol "along",src,ls,d] => do
    return .expression [.symbol "along",src,ls,← attach p (← diagram d)]
  | d => do attach p (← diagram d)

/-- Keep the question and its name unchanged. -/
def select (q : Inquiry) (p : Proposal) : Decode Inquiry := do
  let .expression [.symbol "refinements",shape] := q.listing | throw "expected a refinement"
  return {q with listing := .expression [.symbol "fixed",← offer p shape]}

theorem question {q b : Inquiry} {p : Proposal} (ok : select q p = .ok b) :
    ∃ shape raw, q.listing = .expression [.symbol "refinements",shape] ∧
      offer p shape = .ok raw ∧ b = {q with listing := .expression [.symbol "fixed",raw]} := by
  unfold select at ok
  split at ok
  · obtain ⟨_,read,seen⟩ := bind_ok ok
    cases Except.ok.inj seen
    exact ⟨_,_,by assumption,read,rfl⟩
  · contradiction

variable (r : ModuleGrammar.Reader) (lookup : String → Option Doc) (q : Inquiry)

/-- Both the cone and the interpretation have their own formation
obligations. A negative result at one rank excludes only that candidate. -/
structure Candidate where
  proposal : Proposal
  fixed : Inquiry
  selected : select q proposal = .ok fixed
  rank : Nat
  problem : Problem r lookup fixed
  installed : Problem.prepare r lookup fixed rank = .ok problem
  agrees : problem.diagram.commutes
  actions : problem.verified rank

def tryAt (p : Proposal) (k : Nat) : Decode (Candidate r lookup q) := do
  match selected : select q p with
  | .error msg => throw msg
  | .ok b =>
    match read : Problem.prepare r lookup b k with
    | .error msg => throw msg
    | .ok d =>
      if agree : d.diagram.commutes then
        if actions : d.verified k then return ⟨p,b,selected,k,d,read,agree,actions⟩
        else throw "an interpretation failed its local obligations"
      else throw "the proposed triangles do not commute"

def atRank (n : Nat) : Option (Candidate r lookup q) := do
  let (p,k) ← Encodable.decode (α := Proposal × Nat) n
  (tryAt r lookup q p k).toOption

theorem fair (c : Candidate r lookup q) :
    ∃ n, atRank r lookup q n = some c := by
  obtain ⟨p,b,seen,k,d,read,agree,images⟩ := c
  refine ⟨Encodable.encode (p,k),?_⟩
  simp only [atRank,Encodable.encodek,Option.bind_some,Option.bind_eq_bind]
  unfold tryAt
  split
  · rename_i _ bad; rw [seen] at bad; contradiction
  · rename_i _ eq
    cases Except.ok.inj (seen.symm.trans eq)
    split
    · rename_i _ bad; rw [read] at bad; contradiction
    · rename_i _ he
      cases Except.ok.inj (read.symm.trans he)
      simp only [dite_eq_left agree,dite_eq_left images]
      rfl

#print axioms question
#print axioms fair

end Mettapedia.GSLT.FamilyInterpretation.Refinement
