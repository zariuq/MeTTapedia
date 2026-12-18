module

public import Mettapedia.GSLT.Compilation.Correctness.DependentPresentation
public import Mettapedia.GSLT.Compilation.Correctness.DependentEdges

/-!
# From a finite diagram of authored modules to jointly replayed answers

The vertex reader supplies the selected dependent language. The
arrow reader checks the declaration templates and their action on
the selected rules. Every composite obtains finite support from its
generators. Thus the local search for evidence needs no externally
constructed functor, table of composite maps or assumption of
filteredness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.Diagram

open _root_.CategoryTheory
open PresentedRoutes (Scheme)
open ChannelMap (Data equality)
open Mixed (holds position atSource)

variable {m q : Nat} (n : Nat) (D : Scheme m Data) (files : Fin (m+1) → Vertex)

abbrev Accepted := D.Issued (ChannelMap.reader n) files

def direct (rounds fuel tip : Nat) :=
  D.present (ChannelMap.reader n) files (fun _ => Vertex.direct rounds fuel,fun _ => Nat.pair 0 fuel) tip

variable {n D files} (p : Accepted n D files)

theorem vertex (i : Fin (m+1)) :
    let A := p.data.objects i
    (∃ fmt docs, ModuleGrammar.Notation.readFormat (files i).grammar = some fmt ∧
      fmt.parser.Parses (files i).input docs ∧ Provides (files i).theory docs A.L) ∧
      (files i).role.reads A.L A.profile :=
  ((files i).vertex_iff _).mp (p.spelling.1 i)

theorem edge (i : Fin D.arrows.length) :
    let d := D.arrows.get i
    let A := p.data.objects d.source
    let B := p.data.objects d.target
    ∃ r, ChannelMap.prepare A B d.label = some r ∧ r.mapping.ready ∧ r.preserves := by
  obtain ⟨k,read⟩ := p.spelling.2 i
  exact (ChannelMap.interpret_iff _ _ _).mp ⟨k,Option.isSome_iff_exists.mpr ⟨_,read⟩⟩

abbrev source (r : D.Reading (equality n)) := atSource r.interpreted.functor D.objects.toFinset

abbrev Family (r : D.Reading (equality n)) := Fin q → Probe.Question (source r)

def supported : Probe.Supports p.data.interpreted.functor :=
  fun a => p.data.interpreted.named a

def response (questions : Family (q := q) p.data) :=
  Probe.response D.index p.data.interpreted.functor (supported p) D.objects D.nonempty D.edges questions

def supplied (questions : Family (q := q) p.data) :=
  Probe.submit D.index p.data.interpreted.functor (supported p) D.objects D.nonempty D.edges questions

theorem accepts (questions : Family (q := q) p.data) :
    (∃ rank answers, response p questions rank = some answers) ↔
      ∀ i, holds p.diagram (position D.index D.objects.toFinset) (questions i).ask :=
  Probe.complete D.index p.data.interpreted.functor (supported p) D.objects D.nonempty D.edges
    questions D.graph.free (D.supported p.found) (p.data.interpreted.respects
      ((D.agrees_iff _).mp p.coherent)) D.inside

theorem occurs (questions : Family (q := q) p.data) (route depth : Nat) (word : List Nat) :
    ∃ rank, response p questions rank = supplied p questions route depth word :=
  Probe.submit_occurs _ _ _ _ _ _ _ _ _ _

variable (n D files)
  (queries : ∀ r : D.Reading (equality n), Family (q := q) r)

abbrev Answer :=
  Σ r : Accepted n D files, Probe.Response r.data.interpreted.functor D.objects (queries r.data)

def find (rank : Nat) : Option (Answer n D files queries) :=
  ((D.search (ChannelMap.reader n) files) rank.unpair.1).bind fun r =>
    (response r (queries r.data) rank.unpair.2).map (Sigma.mk r)

/-- Each candidate reading keeps its own terms, questions and proof
types. The two independent choices of diagram and proof are interleaved. -/
theorem find_iff (r : D.Reading (equality n)) :
    (∃ k answer, find n D files queries k = some answer ∧ answer.1.data = r) ↔
      ∃ s : Accepted n D files, s.data = r ∧
        ∀ i, holds s.diagram (position D.index D.objects.toFinset) (queries s.data i).ask := by
  constructor
  · rintro ⟨k,answer,reached,same⟩
    obtain ⟨s,_,ok⟩ := Option.bind_eq_some_iff.mp reached
    obtain ⟨a,present,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨s,same,(accepts s _).mp ⟨_,a,present⟩⟩
  · rintro ⟨s,rfl,all⟩
    have can := (D.search_iff (ChannelMap.reader n) files s.data).mpr
      ⟨s.spelling,(D.agrees_iff _).mp s.coherent,D.cone_iff.mp ⟨s.rank,s.found⟩⟩
    obtain ⟨k,u,hu,equal⟩ := can
    obtain ⟨i,a,ha⟩ := (accepts s _).mpr all
    obtain ⟨r,proof,legal,d,seen⟩ := s
    obtain ⟨r',proof',legal',d',seen'⟩ := u
    dsimp only at equal
    subst r'
    refine ⟨Nat.pair k i,⟨⟨r,proof',legal',d',seen'⟩,a⟩,?_,rfl⟩
    rw [find,Nat.unpair_pair]
    dsimp only
    rw [hu]
    exact Option.map_eq_some_iff.mpr ⟨a,ha,rfl⟩

#print axioms vertex
#print axioms edge
#print axioms accepts
#print axioms find_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.Diagram
