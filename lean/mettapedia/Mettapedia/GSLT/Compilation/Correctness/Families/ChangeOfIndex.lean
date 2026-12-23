module

public import Mettapedia.GSLT.Compilation.Correctness.Families.PositiveTransport
public import Mettapedia.GSLT.Compilation.Correctness.Families.CheckedInterpretations

/-!
# Reading a change of index from two authored diagrams

An empty word identifies two occurrences of the same installed stage.
Each nonempty word is checked at its intermediate stages. A square is
checked at the tip of the receiving cone, which may be strictly later
than either of the first representatives.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (Plan Hop ActionOf checkedRoots Permissions PremiseDomains)
open DependentJudgments (OpenAction)
open _root_.Mettapedia.GSLT.FamilyInterpretation.Positive (Route)

local instance : DecidableEq Site := by
  intro a b
  cases a; cases b
  simp only [Site.mk.injEq]
  infer_instance

local instance : DecidableEq Vertex := by
  intro a b
  cases a; cases b
  simp only [Vertex.mk.injEq]
  infer_instance

namespace Reindexing

structure Link where
  src : Submission
  dst : Submission
  action : ActionOf src.program dst.program
  written : Hop
  read : Receiving.action written src.program dst.program = some action.val

def Link.Laws (l : Link) : Prop :=
  Nonempty (Receiving.RuleActions l.action l.written) ∨ ∃ k, Receiving.admits l.action l.written k

theorem Link.images {l : Link} (h : l.Laws) :
    Receiving.PositiveImages l.action (.any l.dst.program) := by
  unfold Laws at h
  rcases h with first | ⟨_,admitted⟩
  · obtain ⟨proof⟩ := first
    exact proof.images l.dst.stage.formed
  · exact Receiving.admitted_images l.read l.src.stage.formed l.dst.stage.formed admitted

theorem Link.of_roots (l : Link) {k : Nat} (yes : checkedRoots l.action l.written k)
    (permissions : Permissions l.action) (domains : ∀ i, PremiseDomains l.action i) : l.Laws := by
  obtain ⟨rows,selected,all⟩ := (Option.any_eq_true _ _).mp yes
  cases seen : Receiving.rewritePairs l.src.program l.written with
  | error msg => simp [seen,Except.toOption] at selected
  | ok rs =>
    have same : rs = rows := by simpa [seen,Except.toOption] using selected
    subst rs
    refine .inl ⟨⟨rows,seen,fun i => .inl ⟨⟨k,?_⟩,domains i⟩,permissions⟩⟩
    exact List.all_eq_true.mp all i (List.mem_finRange _)

structure Passage (x y : Submission) where
  action : ActionOf x.program y.program
  links : List Link
  justified : (∀ q ∈ links, q.Laws) → Route action

def stay (x : Submission) : Passage x x where
  action := ⟨_,TypedDiagram.identity_typed x⟩
  links := []
  justified _ := .stay _ rfl

def precede {x y z : Submission} (a : ActionOf x.program y.program)
    (tail : Passage y z) (h : Hop)
    (read : Receiving.action h x.program y.program = some a.val) : Passage x z where
  action := ⟨_,a.property.compose tail.action.property⟩
  links := ⟨x,y,a,h,read⟩ :: tail.links
  justified := by
    intro laws
    exact .join (.one (Link.images (laws _ List.mem_cons_self))) (tail.justified fun _ mem =>
      laws _ (List.mem_cons_of_mem _ mem)) _ rfl

variable (r : ModuleGrammar.Reader) (lookup : String → Option Doc) (k : Nat)

def follow (w : Vertex) (y : Submission) (last : submit r lookup w.site = .ok y) :
    (v : Vertex) → (x : Submission) → submit r lookup v.site = .ok x →
      List Hop → Option (Passage x y)
  | v,x,hx,[] =>
      if same : v = w then
        have eq : x = y := Except.ok.inj (hx.symm.trans (by rw [same,last]))
        some (eq ▸ stay x)
      else none
  | v,x,_,h :: rest => do
      guard (h.before = v)
      match chosen : submit r lookup h.after.site with
      | .error _ => none
      | .ok mid =>
        let hop ← (Receiving.readHop r v h.after x.program mid.program h.label).toOption
        match chk : Receiving.atRank hop x.program mid.program k with
        | none => none
        | some a =>
          let more ← follow w y last h.after mid chosen rest
          return precede a more hop (Receiving.atRank_iff.mp chk).1

end Reindexing

namespace TypedDiagram

open Reindexing (Passage)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n m : Nat}
    {first : Plan n} {second : Plan m}
    (D : TypedDiagram r lookup first) (E : TypedDiagram r lookup second)

/-- The leg at each occurrence in the source list. Two occurrences
of one theory can have different images and provider environments. -/
def legAt (i : Fin (n+1)) :
    Option (Σ j, Passage (D.source.readings.input i) (E.source.readings.input j)) := do
  let (v,j,hops) ← second.origins[i.val]?
  guard (v = first.square.vertices.entries[i])
  let path ← Reindexing.follow r lookup E.rank
    second.square.vertices.entries[j] _ (E.source.readings.selected j)
    first.square.vertices.entries[i] _ (D.source.readings.selected i) hops
  return ⟨j,path⟩

structure Legs where
  data : ∀ i, Σ j, Passage (D.source.readings.input i) (E.source.readings.input j)
  read : ∀ i, D.legAt E i = some (data i)

def readLegs : Option (D.Legs E) :=
  let all := fun i => D.legAt E i
  if ready : ∀ i, (all i).isSome then
    some ⟨fun i => (all i).get (ready i),fun _ => (Option.some_get _).symm⟩
  else none

namespace Legs

variable {D E} (ls : D.Legs E)

def dest (i : Fin (n+1)) := (ls.data i).1

def leg (i : Fin (n+1)) :
    Passage (D.source.readings.input i) (E.source.readings.input (ls.dest i)) :=
  (ls.data i).2

abbrev image (i : first.square.shape.graph.Index) :=
  second.square.shape.graph.point (ls.dest i.name)

abbrev far := second.square.shape.graph.point second.square.tip

def continuation (i : first.square.shape.graph.Index) : Option (ls.image i ⟶ far (second := second)) :=
  route second.square.shape.index (ls.image i) far (second.square.route (ls.dest i.name))

def squareAt (site : Nat) (i j : Fin (n+1)) : Bool :=
  (D.source.edge D.rank site i j).any fun a =>
    (ls.continuation (first.square.shape.graph.point j)).any fun l =>
      (ls.continuation (first.square.shape.graph.point i)).any fun r =>
        OpenAction.agree (D.source.readings.input i).program.root.entry
          ((a.val.thenMap (ls.leg j).action.val).thenMap (E.along l))
          ((ls.leg i).action.val.thenMap (E.along r))

def coherent : Bool :=
  (List.finRange first.square.shape.arrows.length).all fun p =>
    let e := first.square.shape.arrows.get p
    ls.squareAt p.val e.source e.target

theorem at_generator (ok : ls.coherent) {i j : first.square.shape.graph.Index}
    (u : first.square.shape.graph.Link i j) :
    ∃ (l : ls.image j ⟶ far (second := second)) (r : ls.image i ⟶ far (second := second)),
      OpenAction.agree (D.stage i).root.entry
        (((D.atLink u).val.thenMap (ls.leg j.name).action.val).thenMap (E.along l))
        ((ls.leg i.name).action.val.thenMap (E.along r)) := by
  obtain ⟨index,same⟩ := List.getElem?_eq_some_iff.mp
    (show first.square.shape.arrows[u.site]? = some ⟨i.name,j.name,u.payload⟩ from u.declared)
  have read := List.all_eq_true.mp ok ⟨u.site,index⟩ (List.mem_finRange _)
  change ls.squareAt u.site first.square.shape.arrows[u.site].source
    first.square.shape.arrows[u.site].target at read
  rw [same] at read
  have own : D.source.edge D.rank u.site i.name j.name = some (D.atLink u) :=
    (Option.some_get _).symm
  simp only [squareAt,own,Option.any_some] at read
  obtain ⟨l,_,seen⟩ := (Option.any_eq_true ..).mp read
  obtain ⟨r,_,done⟩ := (Option.any_eq_true ..).mp seen
  exact ⟨l,r,done⟩

def change (ok : ls.coherent) (laws : ∀ i, ∀ q ∈ (ls.leg i).links, q.Laws)
    (one : D.commutes) (src : D.PathsAllowed)
    (two : E.commutes) (dst : E.PathsAllowed) :
    (D.positiveFamily one src).Change (E.positiveFamily two dst) where
  landing := ls.image
  leg i := (ls.leg i.name).action
  justified i := (ls.leg i.name).justified (laws i.name)
  square := by
    intro i j u given
    obtain ⟨k,hk⟩ := given
    change (Encodable.decode₂ (PresentedRoutes.Edge (NamedGraph.Vertex first.square.shape.graph)) k).map
      PresentedRoutes.Edge.lift = some ⟨i,j,u⟩ at hk
    obtain ⟨⟨a,b,e⟩,_,eq⟩ := Option.map_eq_some_iff.mp hk
    cases eq
    obtain ⟨l,r,agree⟩ := ls.at_generator ok e
    refine ⟨far,l,r,?_⟩
    change OpenAction.agree _
      (((D.along ((Paths.of _).map e)).thenMap _).thenMap _) _
    erw [D.generator e]
    exact agree

#print axioms change

end Legs
end TypedDiagram
end Mettapedia.GSLT.FamilyInterpretation
