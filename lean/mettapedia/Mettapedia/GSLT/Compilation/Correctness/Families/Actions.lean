module

public import Mettapedia.GSLT.Compilation.Correctness.Families.Diagrams

/-!
# From a family of selected files to the action of its arrows

Only the generating edges receive interpretations. Every composite uses
the action of the written word. Laws are checked on all typed sequents,
including ones with hypotheses. The finite diagram uses the equations
and cone certificate read from the file. The same construction takes a
listing of generators and equations for an infinite index.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

/-- Translate one typed question at a time using the written interpretation.
The language may supply the meaning of primitive operations. -/
abbrev Interpret := (x y : Submission) → Atom → x.Claim → Decode y.Claim

variable {V : Type} [DecidableEq V] {g : NamedGraph V Atom}
variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
  {sites : V → Vertex} {parseMap : Interpret}

structure Readings (g : NamedGraph V Atom) (sites : V → Vertex)
    (r : ModuleGrammar.Reader) (lookup : String → Option Document) where
  input : V → Submission
  selected : ∀ i, submit r lookup (sites i).site = .ok (input i)

namespace Readings

variable (R : Readings g sites r lookup)

omit [DecidableEq V] in
theorem installed (i : V) :
    load r lookup (sites i).site = .ok (R.input i).stage := by
  rw [← submit_agrees,R.selected]
  rfl

omit [DecidableEq V] in
/-- A reading identifies its exact provider basis. The list preserves
each occurrence, including repetitions of an identical row. -/
theorem providers (i : V) :
    ∃ a : Installed r lookup (sites i).site,
      installSite r lookup (sites i).site = .ok a ∧ a.submission = R.input i ∧
      (sites i).site.facts a.submission.program = .ok a.rows := by
  have selected := R.selected i
  unfold submit at selected
  cases h : installSite r lookup (sites i).site with
  | error msg => simp [h,Except.map] at selected
  | ok a =>
    simp [h,Except.map] at selected
    exact ⟨a,rfl,selected,a.provided⟩

/-- The receiving proof for a rule may be a program of several steps.
The images of the ordered hypotheses are fixed by the same generator. -/
structure GeneratorImages (parseMap : Interpret) where
  send : ∀ {i j}, g.Link i j → (R.input i.name).Claim → (R.input j.name).Claim
  written : ∀ {i j} (u : g.Link i j) x,
    parseMap (R.input i.name) (R.input j.name) u.payload x = .ok (send u x)
  instances : ∀ {i j} (u : g.Link i j) x l ps,
    (R.input i.name).program.read x l = some ps →
      ∃ code, ((R.input j.name).program.code.issue (ps.map (send u),send u x) code).isSome

end Readings

namespace Readings.GeneratorImages

variable {R : Readings g sites r lookup} (A : R.GeneratorImages parseMap)

def onLink {i j} (u : g.Link i j) : (R.input i.name).language ⟶ (R.input j.name).language :=
  Contextual.arrow (A.send u) (by
    apply (images_iff ..).mpr
    apply (Language.interpretation ..).mpr
    intro x l ps seen
    obtain ⟨code,ok⟩ := A.instances u x l ps seen
    exact ⟨code,Option.isSome_iff_exists.mp ok⟩)

abbrev paths := g.paths (fun i => (R.input i).language) (fun u => A.onLink u)

abbrev applyPath {i j : g.Index} (u : i ⟶ j) := (systems.map (A.paths.map u)).map

omit [DecidableEq V] in
theorem at_generator {i j} (u : g.Link i j) (x : (R.input i.name).Claim) :
    parseMap (R.input i.name) (R.input j.name) u.payload x =
      .ok (A.applyPath ((Paths.of _).map u) x) := by
  unfold applyPath paths
  erw [g.at_arrow (fun i => (R.input i).language) (fun u => A.onLink u) u]
  exact A.written u x

/-- For each declared relation there must be two actual parallel paths.
Comparing just the operations used by the current question would be weaker. -/
structure Laws : Prop where
  check : ∀ n e, g.laws n = some e →
    ∃ (l r : g.point e.source ⟶ g.point e.target),
      g.presentation.read (g.point e.source) e.left = some ⟨g.point e.target,l⟩ ∧
      g.presentation.read (g.point e.source) e.right = some ⟨g.point e.target,r⟩ ∧
      ∀ x, A.applyPath l x = A.applyPath r x

def actions (ok : A.Laws) : Actions g.presentation where
  input i := R.input (g.name i)
  act u := A.applyPath u
  unit i x := by unfold applyPath; erw [A.paths.map_id]; rfl
  join u v x := by unfold applyPath; erw [A.paths.map_comp]; rfl
  images u _ := (images_iff ..).mpr ⟨A.paths.map u,rfl⟩
  agree := by
    rintro i j l r ⟨n,w,v,h,hw,hv⟩
    obtain ⟨e,he,eq⟩ := Option.map_eq_some_iff.mp h
    cases e
    cases eq
    obtain ⟨x,y,hx,hy,f⟩ := ok.check _ _ he
    cases eq_of_heq (Sigma.mk.inj (Option.some.inj (hw.symm.trans hx))).2
    cases eq_of_heq (Sigma.mk.inj (Option.some.inj (hv.symm.trans hy))).2
    exact f

end Readings.GeneratorImages

namespace Square

variable {n : Nat} (d : Square n)

abbrev readings (r : ModuleGrammar.Reader) (lookup : String → Option Document) :=
  Readings d.shape.graph (fun i => d.vertices.entries[i]) r lookup

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

theorem compiler (cone : d.check)
    (R : d.readings r lookup) (A : R.GeneratorImages parseMap) (ok : A.Laws)
    {Q : Type} {m : Nat} (src : Q → d.shape.objects.toFinset)
    (claim : ∀ q, (R.input (d.shape.graph.name (src q).val)).Claim)
    (hs : Fin m → List Q) (goals : Fin m → Q) :
    let P := d.shape.index
    let s := A.actions ok
    let F := s.diagram d.shape.graph.free
    let D := (P.diagram d.shape.graph.free (d.supported cone) F (s.respects d.shape.graph.free)).F ⋙ systems
    let atLimit := fun v => InferenceTheory.inject D (P.project.obj (src v).val) (claim v)
    let holds := ∀ i, (InferenceTheory.ambient D).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i))
    ((∃ k answer, issue P F d.shape.objects d.shape.nonempty d.shape.edges src claim hs goals k = some answer) ↔ holds) ∧
    (holds ↔ ∃ k word legs, P.Certified d.shape.objects.toFinset d.shape.edges k word legs ∧
       load r lookup (d.vertices.entries[d.shape.graph.name k]).site = .ok (s.input k).stage ∧
       (s.input k).Witnessed ∧
       Code.execute X a prior (Diagrams.receive (F ⋙ systems) d.shape.objects src claim hs goals k legs)) := by
  have h := (A.actions ok).correspondence X a prior d.shape.graph.free (d.supported cone)
    d.shape.objects d.shape.nonempty d.shape.edges src claim hs goals d.shape.inside
  refine ⟨h.1,h.2.trans ⟨?_,?_⟩⟩
  · rintro ⟨k,w,l,cert,read,done⟩
    exact ⟨k,w,l,cert,R.installed (d.shape.graph.name k),read,done⟩
  · rintro ⟨k,w,l,cert,_,read,done⟩
    exact ⟨k,w,l,cert,read,done⟩

end Square

#print axioms Readings.GeneratorImages.at_generator
#print axioms Square.compiler

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
