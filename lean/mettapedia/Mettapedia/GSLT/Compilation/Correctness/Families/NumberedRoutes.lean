module

public import Mettapedia.GSLT.Compilation.Correctness.Families.AtCommonTip
public import Mettapedia.GSLT.Compilation.Correctness.Families.PresentedListings
public import Mettapedia.GSLT.Compilation.Correctness.Families.MapExpressions

/-!
# Reading the positions of a finite diagram or fragment

Keep a generator's original position when selecting a fragment.
Its routes may visit intermediate stages that have no separate entry
in the support. The same listing types all letters, reads the given
path equations and checks their edits.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Cospan

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Document
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (ActionOf positive)
open LbnfDecode (Decode)
open SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation.Positive (Route followedBy followed_claim agree_iff_claims)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc}
    {L : Vertex → Decode Submission} {tip : Place L}

abbrev language (r : ModuleGrammar.Reader) (lookup : String → Option Doc) (v : Vertex) :=
  submit r lookup v.site

/-- Assign one result per occurrence, requiring exactly as many
expressions as addresses. The caller has already checked distinctness. -/
def assign {α β : Type} [DecidableEq α] {S : α → Type}
    (read : ∀ x, β → Decode (S x)) : (xs : List α) → List β → Decode (∀ x ∈ xs, S x)
  | [],[] => .ok fun _ mem => nomatch mem
  | x :: xs,y :: ys => do
    let a ← read x y
    let more ← assign read xs ys
    return fun p h => if same : p = x then same.symm ▸ a else more p ((List.mem_cons.mp h).resolve_left same)
  | _,_ => .error "expected exactly one route per stage"

namespace Table

variable (T : Listing r lookup)

def route {i j : T.graph.Index} (u : i ⟶ j) : Leg i.name.val j.name.val :=
  @Quiver.Path.rec T.graph.Vertex T.graph.instQuiverVertex i
    (fun k _ => Leg i.name.val k.name.val)
    (.identity _)
    (fun _ e prefixLeg => prefixLeg.thenGo (through e.payload
      (T.generators_iff.mp e.declared).2.1 (T.generators_iff.mp e.declared).2.2)) j u

/-- The factorisation kept for later squares acts just as the path
of the graph of all the offered arrows. -/
theorem route_action {i j : T.graph.Index} (u : i ⟶ j) :
    (route T u).action = T.graphFamily.along u :=
  @Quiver.Path.rec T.graph.Vertex T.graph.instQuiverVertex i
    (fun k p => (route T (i := i) (j := k) p).action = T.graphFamily.along p)
    rfl
    (fun _ e ih => congrArg₂ followedBy ih
      (through_action e.payload (T.generators_iff.mp e.declared).2.1
        (T.generators_iff.mp e.declared).2.2)) j u

/-- Reading a word supplies a checked action at its actual endpoints. -/
def follow (k : Nat) (p z : Place T.language) (word : List Nat) : Decode (Leg p z) := do
  let some i := T.place k p.address | throw "the start of the word is outside the diagram"
  let some j := T.place k z.address | throw "the end of the word is outside the diagram"
  let ws ← word.mapM (T.letter k)
  let some u := TypedDiagram.route T.graph.presentation i j ws
    | throw "the route does not have the declared endpoints"
  if src : i.name.val = p then
    if dst : j.name.val = z then
      let f := route T u
      return src ▸ dst ▸ f
    else throw "different receiving stage"
  else throw "different origin"

def readArrow (k i : Nat) : Decode (Nat × Step r T.language) := do
  let n ← T.letter k i
  let some s := T.found n | throw "the numbered arrow is missing"
  return (i,s)

/-- A declaration at position i is interpreted at that position, even
if the search needed a higher formation rank to find it. -/
theorem readArrow_source {k i : Nat} {s : Nat × Step r T.language}
    (ok : readArrow T k i = .ok s) :
    s.1 = i ∧ (T.row i >>= Ends.read T.language) = .ok s.2.toEnds := by
  obtain ⟨n,here,ok⟩ := bind_ok ok
  unfold Listing.letter at here
  split at here <;> try contradiction
  rename_i pos
  cases Except.ok.inj here
  split at ok <;> try contradiction
  rename_i found
  cases Except.ok.inj ok
  have source := T.check_ends (T.found_check found)
  rw [(T.number_sound pos).1] at source
  exact ⟨rfl,source⟩

def part (k : Nat) (indices : List Nat) : Decode (Part r T.language) := do
  let sites ← T.stages.mapM (Place.read T.language)
  if distinct : sites.Nodup then
    let edges ← indices.mapM (readArrow T k)
    if inside : ∀ a ∈ edges, a.2.source ∈ sites ∧ a.2.target ∈ sites then
      return ⟨sites,distinct,edges,inside⟩
    else throw "a selected arrow has an endpoint outside the support"
  else throw "the support repeats a stage"

#print axioms route_action
#print axioms readArrow_source


/-- Change every generator number in a route proof to the checked
occurrence. The first number of an edit refers to a law, not an arrow. -/
def renameEdit (k : Nat) (e : Edit) : Decode Edit := do
  return (e.1,← e.2.1.mapM (T.letter k),← e.2.2.mapM (T.letter k))

/-- The scripts certify the triangles of the selected arrows. A
fragment can name other generators inside the continuation words. -/
def triangles (laws : T.Laws) (k : Nat) (indices : List Nat) (routes : List (List Nat))
    (scripts : List (List Edit)) : Decode Unit := do
  let vertices ← T.stages.mapM fun v => do
    let some i := T.place k v | throw "no interpretation at the source stage"
    return i
  unless scripts.length == indices.length do throw "expected one list of edits per arrow"
  let ws ← routes.mapM fun row => row.mapM (T.letter k)
  let words := fun i => ((vertices.zip ws).lookup i).getD []
  for (i,script) in indices.zip scripts do
    let e ← T.letter k i
    let edits ← script.mapM (renameEdit T k)
    unless (T.presentation laws).checkEdge vertices words e edits do
      throw "the edits do not prove the triangle of this arrow"

end Table

/-- A fragment can use a listing without claiming that the selected
positions exhaust it. The finite form declares the entire list. -/
structure Shape where
  sites : List Vertex
  positions : List Nat
  row : Nat → Decode Atom
  fragment : Bool
  equations : Option Field

namespace Shape

def specification (k : Nat) (sites : List Vertex) (edges : Field) (chosen : Option (List Nat)) :
    Decode Shape := do
  let (arrows,laws) := match ← edges.view k 0 with
    | ("presented",[es,eqs]) => (es,some eqs)
    | _ => (edges,none)
  let positions ← match chosen with
    | some ns => pure ns
    | none => pure (List.range (← fields "arrows" (← arrows.value)).length)
  return ⟨sites,positions,arrows.rows,chosen.isSome,laws⟩

def read (k : Nat) (tag : String) (args : List Field) : Decode Shape := do
  let (stages,edges,chosen) ← match tag,args with
    | "diagram",[vs,es] => pure (vs,es,none)
    | "fragment",[vs,es,ns] =>
      pure (vs,es,some (← (← fields "indices" (← ns.value)).mapM SourceOperands.natural))
    | _,_ => throw "expected a diagram or fragment"
  let sites ← (← fields "stages" (← stages.value)).mapM vertex
  specification k sites edges chosen

variable (s : Shape) (r : ModuleGrammar.Reader) (lookup : String → Option Doc)

def table : Listing r lookup := Listing.tested s.sites s.row

def readLaws (k : Nat) : Decode (s.table r lookup).Laws := do
  let some eqs := s.equations | return fun _ => none
  match ← eqs.view k 0 with
  | ("listed",[entries]) =>
    unless s.fragment do throw "a full diagram must have a finite presentation"
    let ("offered",[_,_]) ← entries.view k 0 | throw "expected an indexed supply of equations"
    return fun i => (entries.offered i >>= (s.table r lookup).lawAt k).toOption
  | _ => (s.table r lookup).lawsAt k (← fields "equations" (← eqs.value))

def part (k : Nat) : Decode (Part r (language r lookup)) :=
  Table.part (s.table r lookup) k s.positions

abbrev Routes := List (List Nat) × List (List Edit)

def receive (k : Nat) (tip : Place (language r lookup)) (paths : Routes) :
    Decode (Transfer r (language r lookup)) := do
  let b ← s.part r lookup k
  unless !b.sites.isEmpty && (s.fragment || decide (tip ∈ b.sites)) do
    throw "a finite diagram needs a common stage among its objects"
  if s.equations.isSome then
    let laws ← s.readLaws r lookup k
    Table.triangles (s.table r lookup) laws k s.positions paths.1 paths.2
  else
    unless paths.2.isEmpty do throw "unexpected diagram edits"
  let legs ← assign (S := fun p => Leg p tip)
    (fun p w => Table.follow (s.table r lookup) k p tip w) b.sites paths.1
  let c ← b.checked legs
  return ⟨b,b,tip,c,c⟩

def cone (k : Nat) (goal : Atom) : Decode (Transfer r (language r lookup)) := do
  let [atSite,record] ← fields "cone" goal | throw "a cone needs a tip and its routes"
  let tip ← Place.read (language r lookup) (← vertex atSite)
  let (routes,scripts) ← if s.equations.isSome then do
    let [routes,edits] ← fields "proved" record | throw "a presented cone needs its path proofs"
    let scripts ← (← fields "proofs" edits).mapM fun p => do (← fields "edits" p).mapM edit
    pure (routes,scripts)
  else pure (record,[])
  s.receive r lookup k tip (← (← fields "routes" routes).mapM word,scripts)

/-- The first word determines the proposed receiver, even when it is
outside the support. All words still have to reach it, and every
square still has to commute there. -/
def propose (k : Nat) (paths : Routes) : Decode (Transfer r (language r lookup)) := do
  let p :: _ := s.sites | throw "an empty support has no first route"
  let w :: _ := paths.1 | throw "no proposed route"
  let t := s.table r lookup
  let some i := t.place k p | throw "the initial stage could not be installed"
  let letters ← w.mapM (t.letter k)
  let some dest := t.graph.presentation.read i letters | throw "the first route is not composable"
  s.receive r lookup k dest.1.name.val paths

end Shape

end Mettapedia.GSLT.FamilyInterpretation.Cospan
