module

public import Mettapedia.GSLT.Compilation.Correctness.SourceExecution
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredExpansion
public import Mettapedia.GSLT.Compilation.Correctness.NormalResults
public import Mettapedia.GSLT.LanguageDef.Contexts.Presented

/-!
# Compiling the contexts of an authored language

The comparison uses the scoped source judgments on one side and segments
of the emitted program on the other. A context can contain several holes,
including holes below binders. Its sort and binding stage are part of its
interface. The two sides use the same public syntax of contexts.

A language map includes a context action. A map of terms preserving
unlabelled bisimilarity alone would give no action on a hole. Transport
uses the images of the source probes, even if a receiving language has
additional tests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Contextual

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax DerivedContexts
open Mettapedia.GSLT.LanguageDef.Contexts (Interface Term)
open Mettapedia.GSLT.LanguageDef.WellSorted

variable (A : Stage)

/-- The selected source reader fixes the type of the hole and the
binders available at that position. -/
abbrev Operand (i : Interface) := Term A.definition i

/-- Linear contexts whose fillings respect the given interfaces in
this presentation. Preservation by a map is tested on its images. -/
structure Context {ι : Type} (ports : ι → Interface) (out : Interface) where
  shape : MultiHoleContext ι
  linear : shape.Linear
  typed : ∀ input : ∀ i, Operand A (ports i),
    OpenPatternWellSorted A.definition FreeTypeContext.empty out.stage out.type
      (shape.fill fun i => (input i).val)

variable {A} {ι κ : Type} {ports : ι → Interface} {out : Interface}

/-- Compatible with labels of the structural presentation. Those
labels also have a typing law after each declaration map. Here it
suffices to use that law on the present signature. -/
def ofDeclared (valid : A.definition.validate = [])
    (c : LanguageDef.Contexts.Context ⟨A.definition,valid⟩ ports out) :
    Context A ports out :=
  ⟨c.shape,c.linear,c.sortedHere⟩

def fill (c : Context A ports out) (xs : ∀ i, Operand A (ports i)) : Operand A out :=
  ⟨_, c.typed xs⟩

/-- Filling is simultaneous. Reducing the proof to individual holes
avoids any restriction on the arity or on the order of the holes. -/
theorem fill_respects (c : Context A ports out) {x y : ι → Pattern}
    (h : ∀ i, A.source.Equiv (x i) (y i)) :
    A.source.Equiv (c.shape.fill x) (c.shape.fill y) := by
  classical
  have move (before : ι → Pattern) (i : ι) (eq : A.source.Equiv (before i) (y i)) :
      A.source.Equiv (c.shape.fill before) (c.shape.fill (Function.update before i (y i))) := by
    obtain ⟨focus, atHole⟩ := c.linear.exists_oneHole i before
    have old := atHole (before i)
    rw [Function.update_eq_self] at old
    rw [old, atHole]
    exact Expansion.fill A.provider A.definition focus eq
  have go : ∀ (is : List ι) (before : ι → Pattern),
      (∀ i, A.source.Equiv (before i) (y i)) →
      (∀ i, i ∉ is → before i = y i) → A.source.Equiv (c.shape.fill before) (c.shape.fill y) := by
    intro is
    induction is with
    | nil =>
      intro before _ same
      rw [show before = y from funext (fun i => same i (by simp))]
      exact A.source.equations.iseqv.refl _
    | cons i is ih =>
      intro before eq same
      refine A.source.equations.iseqv.trans (move before i (eq i)) (ih _ ?_ ?_)
      · intro j
        by_cases e : j = i
        · subst j
          rw [Function.update_self]
          exact A.source.equations.iseqv.refl _
        · rw [Function.update_of_ne e]
          exact eq j
      · intro j outside
        by_cases e : j = i
        · subst j
          exact Function.update_self ..
        · rw [Function.update_of_ne e]
          exact same j (by simp [e, outside])
  exact go c.shape.holes x h fun i outside => (outside (c.linear.2 i)).elim

def plug {arity : ι → Type} {inside : (i : ι) → arity i → Interface}
    (c : Context A ports out) (d : ∀ i, Context A (inside i) (ports i)) :
    Context A (fun ij : Σ i, arity i => inside ij.1 ij.2) out where
  shape := c.shape.plug (fun i => (d i).shape)
  linear := c.linear.plug (fun i => (d i).linear)
  typed input := by
    rw [MultiHoleContext.fill_plug]
    exact c.typed (fun i => fill (d i) (fun j => input ⟨i,j⟩))

def relabel {dest : κ → Interface} (f : ι → κ) (bij : Function.Bijective f)
    (c : Context A (fun i => dest (f i)) out) : Context A dest out where
  shape := c.shape.relabel f
  linear := c.linear.relabel bij
  typed xs := by
    rw [MultiHoleContext.fill_relabel]
    exact c.typed fun i => xs (f i)

def constant {empty : Empty → Interface} (x : Operand A out) : Context A empty out where
  shape := .ofPattern x.val
  linear := MultiHoleContext.linear_ofPattern _
  typed xs := by rw [MultiHoleContext.fill_ofPattern]; exact x.property

variable (A)

/-- The equations are the conditional source equations in any
ambient scope. Both endpoints must inhabit the interface. -/
def source : ContextTheory where
  Interface := Interface
  Term := Operand A
  equations i := Setoid.comap Subtype.val A.source.equations
  rewrites x y := A.source.Step x.val y.val
  rewrites_resp_left := by
    intro _ x z y same step
    obtain ⟨_,run,e⟩ := A.source.rewrites_resp_left same step
    exact ⟨y,A.source.rewrites_resp_right run (A.source.equations.iseqv.symm e),
      A.source.equations.iseqv.refl _⟩
  rewrites_resp_right := fun run e => A.source.rewrites_resp_right run e
  Context := Context A
  fill := fill
  fill_resp c x y eq := fill_respects c (x := fun i => (x i).val) (y := fun i => (y i).val) eq
  identity _ := ⟨.hole (),MultiHoleContext.linear_hole,fun xs => (xs ()).property⟩
  fill_identity _ _ := rfl
  plug := plug
  fill_plug c inner _ := Subtype.ext (MultiHoleContext.fill_plug _ c.shape (fun i => (inner i).shape))
  relabel := relabel
  fill_relabel f _ c _ := Subtype.ext (MultiHoleContext.fill_relabel _ f c.shape)
  constant := constant
  fill_constant x _ := Subtype.ext (MultiHoleContext.fill_ofPattern _ x.val)

/-- At the public interface, conversion and reduction are computed by
the conditional layers and by scoped firings of the emitted library. -/
def target : ContextTheory where
  __ := source A
  equations i := Setoid.comap Subtype.val A.execution.equations
  rewrites x y := A.fires A.result x.val y.val
  rewrites_resp_left := by
    intro _ x z y same step
    obtain ⟨_,run,e⟩ := A.execution.rewrites_resp_left same step
    exact ⟨y,A.execution.rewrites_resp_right run (A.execution.equations.iseqv.symm e),
      A.execution.equations.iseqv.refl _⟩
  rewrites_resp_right := fun run e => A.execution.rewrites_resp_right run e
  fill_resp c x y eq := (A.converts _ _).mpr (fill_respects c
    (x := fun i => (x i).val) (y := fun i => (y i).val) fun i => (A.converts _ _).mp (eq i))

/-- The selected syntactic interfaces do not change during compilation.
The witnessing reductions and equations do. -/
def encode : ContextMap (source A) (target A) where
  interface i := i
  term x := x
  context c := c
  term_resp e := (A.converts _ _).mpr e
  equivariant _ _ := A.execution.equations.iseqv.refl _

def decode : ContextMap (target A) (source A) where
  interface i := i
  term x := x
  context c := c
  term_resp e := (A.converts _ _).mp e
  equivariant _ _ := A.source.equations.iseqv.refl _

/-- At every label the target observes the concrete compiled segment
for a chosen redex, including conversion at both ends. -/
theorem transition_iff {i j : Interface} (c : Context A (fun _ : Unit => i) j)
    (x : Operand A i) (y : Operand A j) :
    (source A).Transition x c y ↔
      Nonempty (A.Edge A.result (fill c (fun _ => x)).val y.val) := by
  apply Iff.trans (A.fires_iff _ _).symm
  exact ⟨fun ⟨e,h⟩ => ⟨⟨e,⟨h⟩⟩⟩,fun ⟨e⟩ => ⟨e.1,e.2.down⟩⟩

theorem hosting : (encode A).Hosting := by
  apply (encode A).hosting_iff.mpr
  refine ⟨fun e => (A.converts _ _).mp e, ?_, ?_⟩
  · intro _ _ c x y step
    exact (A.fires_iff _ _).mpr step
  · intro _ _ c x y step
    exact ⟨y,(A.fires_iff _ _).mp step,A.execution.equations.iseqv.refl _⟩

theorem reverse_hosting : (decode A).Hosting := by
  apply (decode A).hosting_iff.mpr
  refine ⟨fun e => (A.converts _ _).mpr e, ?_, ?_⟩
  · intro _ _ c x y step
    exact (A.fires_iff _ _).mp step
  · intro _ _ c x y step
    exact ⟨y,(A.fires_iff _ _).mpr step,A.source.equations.iseqv.refl _⟩

/-- This density statement concerns the public grammar of contexts.
Internal proof tables and scheduling operations are not its labels. -/
theorem exhausting : (encode A).Exhausting :=
  fun c => ⟨c, fun _ => A.execution.equations.iseqv.refl _⟩

theorem observes (probe : (source A).Probe) {i : probe.Index}
    (x y : (source A).Term (probe.interface i)) :
    ((encode A).push probe).Bisimilar (index := i) ((encode A).term x) ((encode A).term y) ↔
      probe.Bisimilar (index := i) x y :=
  (encode A).bisimilar_push_iff_of_transitions (hosting A).preserves (hosting A).reflects probe

def comparison : source A ≅ target A where
  hom := ContextMorphism.ofTransitions (encode A) (hosting A).preserves (hosting A).reflects
  inv := ContextMorphism.ofTransitions (decode A) (reverse_hosting A).preserves (reverse_hosting A).reflects
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A positive path is finite, nonempty and stays within the requested
interface. A single event can therefore expand to several firings. -/
theorem paths_iff {i : Interface} (x y : Operand A i) :
    (source A).nonemptyReduction.rewrites (interface := i) x y ↔
      (target A).nonemptyReduction.rewrites (interface := i) x y :=
  ⟨fun p => (encode A).atNonemptyReduction.preservesRewrites_of_transitions
      ((encode A).atNonemptyReduction_preservesTransitions (hosting A).preserves) p,
   fun p => (decode A).atNonemptyReduction.preservesRewrites_of_transitions
      ((decode A).atNonemptyReduction_preservesTransitions (reverse_hosting A).preserves) p⟩

def paths : (source A).nonemptyReduction ≅ (target A).nonemptyReduction where
  hom := ContextMorphism.ofTransitions (encode A).atNonemptyReduction
    ((encode A).atNonemptyReduction_preservesTransitions (hosting A).preserves) (by
      intro _ j _ _ y p
      exact ⟨y,(paths_iff A (i := j) _ _).mpr p,A.execution.equations.iseqv.refl _⟩)
  inv := ContextMorphism.ofTransitions (decode A).atNonemptyReduction
    ((decode A).atNonemptyReduction_preservesTransitions (reverse_hosting A).preserves) (by
      intro _ j _ _ y p
      exact ⟨y,(paths_iff A (i := j) _ _).mp p,A.source.equations.iseqv.refl _⟩)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The selected observer decides whether it counts individual firings
or admits any nonempty finite implementation of one transition. -/
inductive Observation where
  | step
  | path

namespace Observation

variable (obs : Observation)

def view : ContextTheory → ContextTheory :=
  match obs with
  | .step => id
  | .path => ContextTheory.nonemptyReduction

def agreement (B : Stage) : obs.view (source B) ≅ obs.view (target B) := by
  cases obs
  · exact comparison B
  · exact paths B

abbrev Language := InducedCategory ContextTheory (fun X => obs.view (source X))
abbrev original := inducedFunctor (fun X => obs.view (source X))

/-- The action uses both components of the supplied morphism. -/
def compiled : obs.Language ⥤ ContextTheory where
  obj X := obs.view (target X)
  map {X Y} f := (obs.agreement X).inv ≫ f.hom ≫ (obs.agreement Y).hom
  map_id X := by
    change (obs.agreement X).inv ≫ 𝟙 _ ≫ (obs.agreement X).hom = _
    simp
  map_comp {X Y Z} f g := by
    change (obs.agreement X).inv ≫ (f.hom ≫ g.hom) ≫ (obs.agreement Z).hom = _
    simp

def square : obs.original ≅ obs.compiled :=
  NatIso.ofComponents (fun X => obs.agreement X) (by
    intro X Y f
    change f.hom ≫ (obs.agreement Y).hom =
      (obs.agreement X).hom ≫ (obs.agreement X).inv ≫ f.hom ≫ (obs.agreement Y).hom
    simp)

noncomputable section

def squareInd : IndDiagram.lift obs.original ≅ IndDiagram.lift obs.compiled :=
  IndDiagram.liftFunctor.mapIso obs.square

/-- The two ways of carrying a computation through filtered growth
agree as maps of theories, with arbitrary indexing on each side. -/
theorem natural {X Y : IndDiagram obs.Language} (f : X.value ⟶ Y.value) :
    IndDiagram.mapHom obs.original f ≫ IndDiagram.mapNat obs.square.hom Y =
      IndDiagram.mapNat obs.square.hom X ≫ IndDiagram.mapHom obs.compiled f :=
  IndDiagram.mapNat_naturality obs.square.hom f


/-- On the category of presentations with the selected contextual
observations, compilation preserves and reflects equality of maps.
This concerns context morphisms, without identifying proof addresses. -/
def fullyFaithful : (IndDiagram.lift obs.compiled).FullyFaithful :=
  IndDiagram.liftFullyFaithful
    ((fullyFaithfulInducedFunctor (fun X => obs.view (source X))).ofIso obs.square)

/-- A finite restriction may be taken on either side of the square.
Equality is eventual equality of the entire context morphism, not
just agreement on the terms visited by one run. -/
theorem representatives {X Y : IndDiagram obs.Language} {f : X.value ⟶ Y.value}
    {i : X.I} {j k : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}
    (first : IndDiagram.Represents f i j a) (b : X.F.obj i ⟶ Y.F.obj k) :
    IndDiagram.Represents f i k b ↔
      ∃ (l : Y.I) (p : k ⟶ l) (q : j ⟶ l),
        obs.compiled.map b ≫ obs.compiled.map (Y.F.map p) =
          obs.compiled.map a ≫ obs.compiled.map (Y.F.map q) := by
  let full := (fullyFaithfulInducedFunctor (fun X => obs.view (source X))).ofIso obs.square
  rw [first.iff]
  apply exists_congr
  intro l
  apply exists_congr
  intro p
  apply exists_congr
  intro q
  rw [← obs.compiled.map_comp, ← obs.compiled.map_comp]
  exact ⟨congrArg (fun h => obs.compiled.map h), full.map_injective⟩

end
end Observation

/-- The image of a single source event in a context can have several
emitted firings. Both the label and the occupant use the selected map. -/
theorem carry {A B : Observation.path.Language} (f : A ⟶ B)
    {i j : Interface} (c : Context A (fun _ : Unit => i) j)
    (x : Operand A i) (y : Operand A j)
    (step : (source A).Transition x c y) :
    let a : ContextMorphism (target A).nonemptyReduction (target B).nonemptyReduction :=
      Observation.path.compiled.map f
    (target B).nonemptyReduction.Transition (a.term x) (a.context c) (a.term y) := by
  intro a
  apply a.transitions
  exact (paths_iff A (i := j) _ _).mp (.single step)

namespace FromFiles

open AuthoredCompilation
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ModuleGrammar (Files)

variable (q : Question) (choices : Signatures) (text : String) (files : Files String)
  (pick : ApplicationPolicy) (t : DeclaredImage) (h : q.Has choices text files pick t)

/-- The question keeps its reader, choice of legal positions and
providers. The label supplies its input. -/
def look (q : Question) (p : Pattern) : Question :=
  { q with observation := .contraction, input := p }

local notation "P" => q.stage choices text files pick t h

/-- At every emitted alternative, the actual search over the original
source files finds exactly the steps enabled by filling the hole. -/
theorem labelled {i j : Interface} (c : Context P (fun _ : Unit => i) j)
    (x : Operand P i) (y : Operand P j) :
    (source P).Transition x c y ↔
      ∃ n, ∀ k ≥ n, (look q (fill c (fun _ => x)).val).Seen choices text files pick t y.val k := by
  let a := look q (fill c (fun _ => x)).val
  constructor
  · intro step
    exact a.eventual choices text files pick ⟨h,step⟩
  · rintro ⟨n, yes⟩
    obtain ⟨_, step⟩ := a.sound choices text files pick (yes n le_rfl)
    exact step

/-- A witness to the receipt of a step in one finite search batch.
The interface is maintained at every intermediate term. -/
def inBatch {j : Interface} (k : ℕ) (x y : Operand P j) :=
  (look q x.val).Seen choices text files pick t y.val k

theorem reached {j : Interface} (x y : Operand P j) :
    (target P).nonemptyReduction.rewrites (interface := j) x y ↔
    ∃ n, ∀ k ≥ n, Relation.TransGen (inBatch q choices text files pick t h k) x y := by
  rw [← paths_iff]
  have next (a b : Operand P j) :
      (P).source.Step a.val b.val ↔ ∃ n, ∀ k ≥ n, inBatch q choices text files pick t h k a b := by
    exact ((source P).transition_identity_iff (interface := j) (term := a) (next := b)).symm.trans
      (labelled q choices text files pick t h ((source P).identity j) a b)
  constructor
  · intro path
    change Relation.TransGen (fun a b : Operand P j => (P).source.Step a.val b.val) x y at path
    induction path with
    | single e =>
      obtain ⟨n,one⟩ := (next _ _).mp e
      exact ⟨n,fun k le => .single (one k le)⟩
    | tail _ e ih =>
      obtain ⟨n,one⟩ := (next _ _).mp e
      obtain ⟨m,more⟩ := ih
      exact ⟨max m n,fun k le => (more k (le_trans (le_max_left ..) le)).tail
        (one k (le_trans (le_max_right ..) le))⟩
  · rintro ⟨n,hit⟩
    refine Relation.TransGen.mono (fun a b found => ?_) x y (hit n le_rfl)
    obtain ⟨_,step⟩ := (look q a.val).sound choices text files pick found
    exact step

#print axioms labelled
#print axioms reached
end FromFiles

#print axioms transition_iff
#print axioms hosting
#print axioms exhausting
#print axioms observes
#print axioms Observation.squareInd
#print axioms Observation.natural
#print axioms Observation.representatives
#print axioms Observation.fullyFaithful
#print axioms carry

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Contextual
