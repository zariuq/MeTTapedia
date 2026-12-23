module

public import Mettapedia.GSLT.Compilation.Correctness.Families.RouteReading
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadAction
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Agreement

/-!
# Reading the action of a diagram

The occurrences of the arrows index the
table of interpretations. A rank bounds formation work at every edge.
Each equation is then checked by composing the indicated words and
comparing the resulting operations on the entire source presentation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler.Contextual DependentJudgments
open FamilyReading.Receiving (Plan ActionOf MapOf)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n}

namespace DiagramWitness

variable (w : DiagramWitness r lookup n plan)

abbrev stage (i : plan.square.shape.graph.Index) := (w.readings.input i.name).program

def edge (rank : Nat) (k : Nat) (i j : Fin (n+1)) :
    Option (ActionOf (w.readings.input i).program (w.readings.input j).program) := do
  let h ← plan.maps[k]?
  Receiving.atRank h (w.readings.input i).program (w.readings.input j).program rank

def formed (rank : Nat) : Bool :=
  (List.finRange plan.square.shape.arrows.length).all fun k =>
    let e := plan.square.shape.arrows.get k
    (w.edge rank k.val e.source e.target).isSome

theorem at_link {rank : Nat} (ok : w.formed rank)
    {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j) :
    (w.edge rank u.site i.name j.name).isSome := by
  have declared : plan.square.shape.arrows[u.site]? = some ⟨i.name,j.name,u.payload⟩ :=
    u.declared
  obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp declared
  have found := List.all_eq_true.mp ok ⟨u.site,inside⟩ (List.mem_finRange _)
  change (w.edge rank u.site plan.square.shape.arrows[u.site].source
    plan.square.shape.arrows[u.site].target).isSome at found
  rw [same] at found
  exact found

end DiagramWitness

/-- All the local actions are computed, including those for parallel arrows. -/
structure TypedDiagram (r : ModuleGrammar.Reader) (lookup : String → Option Doc)
    {n : Nat} (plan : Plan n) where
  source : DiagramWitness r lookup n plan
  rank : Nat
  valid : source.formed rank

namespace TypedDiagram

variable (D : TypedDiagram r lookup plan)

abbrev stage := D.source.stage

def atLink {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j) :
    ActionOf (D.stage i) (D.stage j) :=
  (D.source.edge D.rank u.site i.name j.name).get (D.source.at_link D.valid u)

theorem atLink_source {i j : plan.square.shape.graph.Index}
    (u : plan.square.shape.graph.Link i j) :
    ∃ h, plan.maps[u.site]? = some h ∧
      Receiving.readHop r plan.square.vertices.entries[i.name] plan.square.vertices.entries[j.name]
        (D.stage i) (D.stage j) u.payload = .ok h ∧
      Receiving.atRank h (D.stage i) (D.stage j) D.rank = some (D.atLink u) := by
  obtain ⟨h,found,before,after,_,read⟩ := D.source.maps_parsed u
  rw [before,after] at read
  have root : D.source.edge D.rank u.site i.name j.name = some (D.atLink u) :=
    (Option.some_get _).symm
  simp only [DiagramWitness.edge,found,bind,Option.bind] at root
  exact ⟨_,found,read,root⟩

theorem written (base : Vertex) {i j : plan.square.shape.graph.Index}
    (u : plan.square.shape.graph.Link i j) (q : (D.stage i).Claim) :
    Receiving.interpret r base D.rank (D.source.readings.input i.name)
      (D.source.readings.input j.name) u.payload q = .ok ((D.atLink u).claim q) := by
  obtain ⟨_,_,read,typed⟩ := D.atLink_source u
  exact Receiving.written read typed base q

def along {i j : plan.square.shape.graph.Index} (u : i ⟶ j) : MapOf (D.stage i) (D.stage j) :=
  @Quiver.Path.rec plan.square.shape.graph.Vertex plan.square.shape.graph.instQuiverVertex i
    (fun k _ => MapOf (D.stage i) (D.stage k))
    (OpenAction.identity _) (fun _ e ih => ih.thenMap (D.atLink e).val) j u

theorem generator {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j) :
    D.along ((Paths.of _).map u) = (D.atLink u).val :=
  OpenAction.identity_left _

theorem join {i j k : plan.square.shape.graph.Index} (u : i ⟶ j) (v : j ⟶ k) :
    D.along (u ≫ v) = (D.along u).thenMap (D.along v) := by
  exact @Quiver.Path.rec plan.square.shape.graph.Vertex plan.square.shape.graph.instQuiverVertex j
    (fun t (p : j ⟶ t) => D.along (u ≫ p) = (D.along u).thenMap (D.along p))
    (OpenAction.identity_right _).symm
    (fun p e ih => by
      change (D.along (u ≫ p)).thenMap (D.atLink e).val =
        (D.along u).thenMap ((D.along p).thenMap (D.atLink e).val)
      rw [ih,OpenAction.associative]) k v

theorem unit (i : plan.square.shape.graph.Index) (q : Motion.Query (D.stage i).root) :
    (D.along (𝟙 i)).sequent q = q := OpenAction.identity_sequent q

theorem composite {i j k : plan.square.shape.graph.Index} (u : i ⟶ j) (v : j ⟶ k)
    (q : Motion.Query (D.stage i).root) :
    (D.along (u ≫ v)).sequent q = (D.along v).sequent ((D.along u).sequent q) := by
  rw [D.join,OpenAction.composite_sequent]

section Words

variable {J : Type} [SmallCategory J] [DecidableEq J]

def route (P : Presentation J) (i j : J) (word : List Nat) : Option (i ⟶ j) := do
  let ⟨t,p⟩ ← P.read i word
  if e : t = j then return e ▸ p else none

theorem route_iff {P : Presentation J} {i j : J} {word : List Nat} {u : i ⟶ j} :
    route P i j word = some u ↔ P.read i word = some ⟨j,u⟩ := by
  constructor
  · intro ok
    obtain ⟨⟨t,p⟩,seen,eq⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at eq
    split at eq
    · rename_i same
      subst same
      cases Option.some.inj eq
      exact seen
    · contradiction
  · intro seen
    simp [route,seen]

/-- Compare two words at their declared endpoints. The same test applies
to a finite signature and to the stages of a generated diagram. -/
def compareWords (P : Presentation J) (i j : J) (x y : List Nat)
    (test : (i ⟶ j) → (i ⟶ j) → Bool) : Bool :=
  match route P i j x,route P i j y with
  | some l,some r => test l r
  | _,_ => false

theorem compared {P : Presentation J} {i j : J} {x y : List Nat}
    {test : (i ⟶ j) → (i ⟶ j) → Bool} (ok : compareWords P i j x y test) :
    ∃ l r : i ⟶ j, P.read i x = some ⟨j,l⟩ ∧ P.read i y = some ⟨j,r⟩ ∧ test l r := by
  unfold compareWords at ok
  split at ok
  · rename_i l r first second
    exact ⟨l,r,route_iff.mp first,route_iff.mp second,ok⟩
  · contradiction

end Words

def parallel (e : Equation (Fin (n+1))) : Bool :=
  let i := plan.square.shape.graph.point e.source
  let j := plan.square.shape.graph.point e.target
  compareWords plan.square.shape.index i j e.left e.right fun l r =>
    OpenAction.agree (D.stage i).root.entry (D.along l) (D.along r)

def commutes : Bool := plan.square.shape.equations.all D.parallel

theorem commutes_at (checked : D.commutes) {k : Nat}
    {e : Equation (Fin (n+1))} (listed : plan.square.shape.graph.laws k = some e) :
    let i := plan.square.shape.graph.point e.source
    let j := plan.square.shape.graph.point e.target
    ∃ l r : i ⟶ j,
      plan.square.shape.index.read i e.left = some ⟨j,l⟩ ∧
      plan.square.shape.index.read i e.right = some ⟨j,r⟩ ∧
      OpenAction.agree (D.stage i).root.entry (D.along l) (D.along r) := by
  have mem := List.mem_of_getElem? (show plan.square.shape.equations[k]? = some e from listed)
  have both := List.all_eq_true.mp checked e mem
  exact compared both

end TypedDiagram

end Mettapedia.GSLT.FamilyInterpretation
