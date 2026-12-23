module

public import Mettapedia.GSLT.Compilation.Correctness.Families.Declarations
public import Mettapedia.GSLT.Compilation.Correctness.NamedDiagram

/-!
# Index certificates from family declarations

Keep stage indices and generator positions. For a presented shape, check
the submitted equality script for each triangle. For an ordinary commuting
diagram, the triangles themselves are the equations of the presentation.
Their images must still agree under the chosen interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler.Contextual
open LbnfDecode (Decode)
open _root_.CategoryTheory

structure Vertex where
  indices : List Nat
  site : Site
  deriving BEq

def vertex : Atom → Decode Vertex
  | .expression [.symbol "stage-at",i,s] => do
    let a ← vertex s
    return {a with indices := (← SourceOperands.natural i) :: a.indices}
  | .expression [.symbol "stage",.grounded (.string file),.grounded (.string name)] =>
    return ⟨[],⟨file,name,.symbol "relations"⟩⟩
  | .expression [.symbol "stage",.grounded (.string file),.grounded (.string name),p] =>
    return ⟨[],⟨file,name,p⟩⟩
  | _ => throw "expected a stage or indexed stage"

def fields (tag : String) : Atom → Decode (List Atom)
  | .expression (.symbol t :: xs) => if tag == t then return xs else throw s!"expected {tag}"
  | _ => throw s!"expected {tag}"

def word (x : Atom) : Decode (List Nat) := do
  (← fields "word" x).mapM SourceOperands.natural

def edit (x : Atom) : Decode Edit := do
  let [n,l,r] ← fields "use" x | throw "expected an equation number and two contexts"
  return (← SourceOperands.natural n,← word l,← word r)

/-- The order and multiplicity of the generator occurrences in a
diagram equation are independent of how the stages are addressed. -/
def readEquation {J : Type} (locate : Atom → Decode J) (x : Atom) : Decode (Equation J) := do
  let [s,t,l,r] ← fields "parallel" x | throw "expected two endpoints and two words"
  return ⟨← locate s,← locate t,← word l,← word r⟩

structure Signature (n : Nat) where
  first : Vertex
  rest : Vector Vertex n

namespace Signature

variable {n : Nat} (v : Signature n)

def entries : Vector Vertex (n+1) := Vector.ofFn (Fin.cases v.first (fun i : Fin n => v.rest[i]))

def index (x : Atom) : Decode (Fin (n+1)) := do
  let a ← vertex x
  let some i := (List.finRange (n+1)).find? fun i => v.entries[i] == a
    | throw "stage outside the written diagram"
  return i

def generator (x : Atom) : Decode (Generator (Fin (n+1)) Atom) := do
  let [s,h] ← fields "arrow" x | throw "expected an origin and a stage map"
  let [t,f] ← fields "to" h | throw "expected a target and an interpretation"
  let rows ← fields "interpret" f
  let sorts :: ops :: modes :: _ := rows | throw "missing interpretation sections"
  let _ ← fields "sorts" sorts
  let _ ← fields "operators" ops
  let _ ← fields "judgments" modes
  return ⟨← v.index s,← v.index t,f⟩

def equation (x : Atom) : Decode (Equation (Fin (n+1))) := readEquation v.index x

end Signature

structure Square (n : Nat) where
  vertices : Signature n
  shape : Scheme n Atom
  tip : Fin (n+1)
  route : Fin (n+1) → List Nat
  edits : Nat → List Edit

namespace Square

variable {n : Nat} (d : Square n)

abbrev words (i : d.shape.graph.Index) := d.route (d.shape.graph.name i)

/-- The check uses the written words and edit positions directly. -/
def check : Bool :=
  let D := d.shape
  (D.index.routes D.objects d.words == some (D.graph.point d.tip)) &&
  D.edges.all (fun e => D.index.checkEdge D.objects d.words e (d.edits e)) &&
  D.equations.all fun law =>
    let i := D.graph.point law.source
    let j := D.graph.point law.target
    (D.index.read i law.left).map Sigma.fst == some j &&
    (D.index.read i law.right).map Sigma.fst == some j

theorem certified (ok : d.check) :
    ∃ r, d.shape.index.Certified d.shape.objects.toFinset d.shape.edges
      (d.shape.graph.point d.tip) d.words r := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  have reached := (d.shape.index.routes_iff _ d.shape.nonempty _ _).mp ok.1.1
  refine ⟨fun i hi => d.shape.index.leg i _ (d.words i) (reached i (List.mem_toFinset.mp hi)),
          fun i hi => d.shape.index.leg_read _, ?_⟩
  intro e he a ha
  have step := ok.1.2 e he
  simp only [Presentation.checkEdge,ha,decide_eq_true_eq] at step
  exact ⟨Encodable.encode (d.edits e),by simp [Presentation.tryRank,step.2.2]⟩

theorem supported (ok : d.check) : d.shape.index.Supported := by
  obtain ⟨r,h⟩ := d.certified ok
  obtain ⟨k,seen⟩ := d.shape.index.visit_complete d.shape.nonempty d.shape.inside h
  exact d.shape.supported (rank := k) (Option.isSome_iff_exists.mpr ⟨_,seen⟩)

theorem filtered (ok : d.check) : IsFiltered (Quotient d.shape.index.relation) :=
  d.shape.index.filtered d.shape.graph.free (d.supported ok)

end Square

def vector {α : Type} (n : Nat) (xs : List α) : Decode (Fin n → α) := do
  if ok : xs.length = n then return fun i => xs.get (i.cast ok.symm)
  else throw "wrong number of legs or equation scripts"

def coneData {n : Nat} (v : Signature n) (edges goal : Atom) : Decode (Square n) := do
  let [tip,proof] ← fields "cone" goal | throw "expected a cone tip and routes"
  let k ← v.index tip
  if let .expression [.symbol "presented",arrows,laws] := edges then
    let gs ← (← fields "arrows" arrows).mapM v.generator
    let eqs ← (← fields "equations" laws).mapM v.equation
    let [paths,scripts] ← fields "proved" proof | throw "expected route proofs"
    let ws ← vector (n+1) (← (← fields "routes" paths).mapM word)
    let es ← (← fields "proofs" scripts).mapM fun row => do (← fields "edits" row).mapM edit
    unless es.length == gs.length do throw "expected one proof per arrow"
    return ⟨v,⟨gs,eqs⟩,k,ws,fun i => es[i]?.getD []⟩
  else
    let gs ← (← fields "arrows" edges).mapM v.generator
    let ws ← vector (n+1) (← (← fields "routes" proof).mapM word)
    let triangles := gs.zipIdx.map fun (e,i) =>
      Equation.mk e.source k (i :: ws e.target) (ws e.source)
    return ⟨v,⟨gs,triangles⟩,k,ws,fun i => [(i,[],[])]⟩

def readSquare (input : Atom) : Decode (Σ n, Square n) := do
  let [stages,edges,goal] ← fields "diagram" input | throw "expected a diagram with a cone"
  let vs ← (← fields "stages" stages).mapM vertex
  let a :: more := vs | throw "empty diagram"
  unless vs.eraseDups.length == vs.length do throw "repeated stage"
  let s ← coneData ⟨a,more.toArray.toVector⟩ edges goal
  unless s.check do throw "the routes or equation proofs do not give a cone"
  return ⟨_,s⟩

#print axioms submit_agrees
#print axioms Square.filtered

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
