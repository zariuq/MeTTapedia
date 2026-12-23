module

public import Mettapedia.GSLT.Compilation.Correctness.Families.RouteQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.ChangeOfIndex

/-!
# From a named family question to a finite batch

The input consists of the grammar reader, source documents, the family
and question names and two natural numbers. The first number selects a
sample of an indexed supply. The second bounds local formation work.
A finite diagram is admitted only after checking its cone, every typed
generator and every equation of the presentation.

Compilation concerns the ordered questions obtained from that reading.
It does not require the author to supply a proof for any of the questions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc}

/-- Resolve a name without choosing between two declarations with the same name. -/
def named (r : ModuleGrammar.Reader) (lookup : String → Option Doc)
    (file family request : String) (index : Nat) : Decode Inquiry := do
  let some doc := lookup file | throw s!"missing source for {file}"
  let some trees := r.fileTrees doc.input doc.parse | throw s!"invalid parse of {file}"
  let all ← FamilyReading.read file family index trees.main
  let [q] := all.filter (·.name == request) | throw s!"expected one question named {request}"
  return q

theorem named_iff_source {file family request : String} {index : Nat} {q : Inquiry} :
    named r lookup file family request index = .ok q ↔
      ∃ doc trees all, lookup file = some doc ∧ r.fileTrees doc.input doc.parse = some trees ∧
        FamilyReading.read file family index trees.main = .ok all ∧
        all.filter (·.name == request) = [q] := by
  constructor
  · intro ok
    unfold named at ok
    split at ok
    · split at ok
      · obtain ⟨all,seen,found⟩ := bind_ok ok
        split at found
        · cases Except.ok.inj found
          exact ⟨_,_,all,by assumption,by assumption,seen,by assumption⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨doc,trees,all,fileRead,parsed,offered,selected⟩
    simp only [named,fileRead,parsed,offered,bind,Except.bind,selected]
    rfl

structure Problem (r : ModuleGrammar.Reader) (lookup : String → Option Doc) (q : Inquiry) where
  size : Nat
  raw : Atom
  fixed : q.listing = .expression [.symbol "fixed",raw]
  plan : Receiving.Plan size
  parsed : Receiving.diagram r lookup raw = .ok ⟨size,plan⟩
  rank : Nat
  typed : (diagramWitness parsed).formed rank

namespace Problem

variable {q : Inquiry}

def prepare (r : ModuleGrammar.Reader) (lookup : String → Option Doc) (q : Inquiry)
    (rank : Nat) : Decode (Problem r lookup q) := do
  match seen : q.listing with
  | .expression [.symbol "fixed",raw] =>
    match parsed : Receiving.diagram r lookup raw with
    | .error msg => throw msg
    | .ok ⟨n,plan⟩ =>
      if ok : (diagramWitness parsed).formed rank then return ⟨n,raw,seen,plan,parsed,rank,ok⟩
      else throw "no typed interpretation at this formation rank"
  | _ => throw "expected a finite receiving diagram"

variable (p : Problem r lookup q)

def diagram : TypedDiagram r lookup p.plan := ⟨diagramWitness p.parsed,p.rank,p.typed⟩

abbrev Batch := List (TypedDiagram.Request p.diagram.receiver)

/-- The source square and the acts on its objects are checked even when
none of a question's terms use the affected declarations. -/
structure Change where
  original : Inquiry
  source : Problem r lookup original
  written : ∃ legs target, p.raw = .expression [.symbol "along",source.raw,legs,target]
  agreements : source.diagram.commutes
  legs : source.diagram.Legs p.diagram
  squares : legs.coherent

def change : Decode (Option p.Change) := do
  match h : p.raw with
  | .expression [.symbol "along",raw,legs,target] =>
    let c : Inquiry := ⟨q.name,.expression [.symbol "fixed",raw],q.question⟩
    let a ← prepare r lookup c p.rank
    if agree : a.diagram.commutes then
      let some words := a.diagram.readLegs p.diagram | throw "ill-typed reindexing"
      if law : words.coherent then
        have same : a.raw = raw := by
          have fixed := a.fixed
          simpa [c,eq_comm] using fixed
        return some ⟨c,a,⟨legs,target,by rw [same,h]⟩,agree,words,law⟩
      else throw "change of index fails on a generating arrow"
    else throw "the source interpretations disagree on an equation"
  | _ => return none

def read : Decode p.Batch := do
  unless p.diagram.commutes do throw "the interpretations disagree on a declared square"
  let _ ← p.change
  p.diagram.batch q.question

theorem accepted {qs : p.Batch} (ok : p.read = .ok qs) :
    p.diagram.commutes ∧ p.diagram.batch q.question = .ok qs ∧
    qs.length = (TypedDiagram.questions q.question).length := by
  unfold read at ok
  split at ok
  · obtain ⟨_,_,batch⟩ := bind_ok ok
    exact ⟨by assumption,batch,(p.diagram.ordered batch).1⟩
  · contradiction

theorem reindexed {qs : p.Batch} (ok : p.read = .ok qs) {s legs t : Atom}
    (written : p.raw = .expression [.symbol "along",s,legs,t]) :
    ∃ c : p.Change, p.change = .ok (some c) := by
  unfold read at ok
  split at ok
  · obtain ⟨result,got,_⟩ := bind_ok ok
    cases result with
    | some c => exact ⟨_,got⟩
    | none =>
      unfold change at got
      split at got
      · obtain ⟨_,_,formed⟩ := bind_ok got
        repeat' first | contradiction | split at formed
        cases formed
      · rename_i absent
        exact (absent _ _ _ written).elim
  · contradiction

#print axioms reindexed

/-- Obligations at every intermediate language in a change of index.
Only component maps have to be checked. The correctness of their
composites and the existence of the ind-morphism follow from the
checked squares. -/
def Change.admitted {p : Problem r lookup q} (c : p.Change) (k : Nat) : Bool :=
  c.source.diagram.allLinks Receiving.admits k &&
  (List.finRange (c.source.size+1)).all fun i =>
    (c.legs.leg i).links.all fun hop => Receiving.admits hop.action hop.written k

def verified (k : Nat) : Bool :=
  p.diagram.allLinks Receiving.admits k &&
    match p.change with
    | .error _ => false
    | .ok none => true
    | .ok (some c) => c.admitted k

theorem images {k : Nat} (yes : p.verified k) : p.diagram.PathsAllowed :=
  p.diagram.checked (Bool.and_eq_true_iff.mp yes).1

theorem Change.confirmed {p : Problem r lookup q} {k : Nat}
    (c : p.Change) (chosen : p.change = .ok (some c)) (yes : p.verified k) : c.admitted k := by
  have checked := (Bool.and_eq_true_iff.mp yes).2
  rw [chosen] at checked
  exact checked

theorem Change.sourceImages {p : Problem r lookup q} {k : Nat}
    (c : p.Change) (ok : c.admitted k) : c.source.diagram.PathsAllowed :=
  c.source.diagram.checked (Bool.and_eq_true_iff.mp ok).1

def Change.interpret {p : Problem r lookup q} {k : Nat} (c : p.Change)
    (chosen : p.change = .ok (some c)) (ok : p.diagram.commutes) (yes : p.verified k) :
    (c.source.diagram.positiveFamily c.agreements (c.sourceImages (c.confirmed chosen yes))).Change
      (p.diagram.positiveFamily ok (p.images yes)) := by
  have checked := c.confirmed chosen yes
  obtain ⟨_,each⟩ := Bool.and_eq_true_iff.mp checked
  refine c.legs.change c.squares ?_ c.agreements (c.sourceImages checked) ok (p.images yes)
  intro i hop member
  exact .inr ⟨k,List.all_eq_true.mp (List.all_eq_true.mp each i (List.mem_finRange _)) hop member⟩

#print axioms Change.interpret

/-- After combining the two ends of each question at the written cone,
a later receiving stage may be chosen for the whole batch. -/
def site : p.plan.square.shape.objects.toFinset :=
  ⟨p.plan.square.shape.graph.point p.plan.square.tip,p.plan.square.shape.member _⟩

theorem compile {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat}
    (yes : p.verified k)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) :
    let d := p.plan.square
    let P := d.shape.index
    let free := d.shape.graph.free
    let s := p.diagram.positiveFamily (p.accepted ok).1 (p.images yes)
    let F := (P.diagram free (d.supported p.diagram.source.cone) (s.stages free) (s.respects free)).F
    let origin := fun _ : Fin qs.length => p.site
    let claim := fun i : Fin qs.length => (qs.get i).val
    let holds := ∀ i, (InferenceTheory.ambient F).Holds
      (InferenceTheory.inject F (P.project.obj p.site.val) (claim i))
    ((∃ rank, s.search free d.shape.objects d.shape.nonempty d.shape.edges origin claim rank) ↔ holds) ∧
    (holds ↔ ∃ z word legs, P.Certified d.shape.objects.toFinset d.shape.edges z word legs ∧
      load r lookup d.vertices.entries[z.name].site = .ok (s.input z).stage ∧
      (s.input z).Witnessed ∧ (p.diagram.stage z).executePlans X a prior
        (fun i => (p.diagram.path (legs _ p.site.property)).claim (claim i))) :=
  p.diagram.correspondence (p.images yes) (p.accepted ok).1 p.diagram.source.cone X a prior
    (fun _ : Fin qs.length => p.site) (fun i => (qs.get i).val) (fun i => (qs.get i).property)

#print axioms named_iff_source
#print axioms accepted
#print axioms compile

end Problem
end Mettapedia.GSLT.FamilyInterpretation
