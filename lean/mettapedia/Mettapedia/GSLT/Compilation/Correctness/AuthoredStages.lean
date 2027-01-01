module

public import Mettapedia.GSLT.Core.OperationalComparison
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredDeclarationSearch
public import Mettapedia.GSLT.Compilation.Correctness.PresentedDiagrams

/-!
# Filtered diagrams of contextual programs issued from source files

A stage selects an admitted reading of an authored module, its rule
interpretation and its positions. A single contraction retains its
address, the predicate on the occurrence and the inner computation.
The frame decides which positions are available, including below
binders and through collections.

The observation at a common stage uses one emitted library for all
edges. Its parse certificate persists at all larger syntax bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Control (FrameSet)
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ModuleGrammar (Files)
open AuthoredCompilation (Declaration DeclaredImage Admits Proposals Compiled Signatures ReadingOf
  compiled_iff declarations declarations_iff declared_sites proposalsAt atLevel reading_of listed packedAt packed_at)
open ContextualReduction (segment modulo)
open ConditionalExecution (conversion)
open EvaluationScopedValues (scope scope_injective)
open IndexedOperational IndexedOperational.OperationalColimits

/-- A stage records a parse and a checked installation of contextual
declarations. The same parsed entry can have many admissible readings. -/
structure Stage where
  provider : Engine.RelationEnv
  grammar : String
  files : Files String
  pick : ApplicationPolicy
  parse : ModuleGrammar.Reader.Parse
  choices : Signatures
  entry : Declaration
  valid : ∃ fmt, ModuleGrammar.Notation.readFormat grammar = some fmt ∧
    fmt.parser.entry files pick parse = some entry.source
  chosen : entry.submitted.signature ∈ choices entry.source
  reading : ScopedContexts.Reading
  select : Nat → Bool
  places : FrameSet

namespace Stage

variable (A : Stage)

abbrev definition := A.entry.language

def result : DeclaredImage :=
  AuthoredCompilation.present A.provider Declaration.language A.parse A.entry

theorem issued : ReadingOf A.choices A.provider A.grammar A.files A.pick A.result :=
  ⟨A.valid,A.chosen,rfl⟩

theorem sites :
    (∀ i, A.result.program.image.rules.get i =
      ScopedPremiseCorrespondence.RequestInputs.encode .schematic (A.definition.rewrites.get i)) ∧
    A.definition.rewrites.length = A.entry.source.language.rewrites.length ∧
    A.result.program.laws.length = A.entry.source.language.equations.length := by
  obtain ⟨n,here⟩ := AuthoredCompilation.offered A.choices A.entry A.chosen
  exact declared_sites A.provider A.grammar A.files A.pick (proposalsAt A.choices n)
    (t := A.result) ((compiled_iff ..).mpr
      ⟨A.valid,((declarations_iff ..).mp (here n le_rfl)).2,rfl⟩)

/-- Issuing the selected stage after formation checks gives the same
program as compiling the resolved presentation at that parse. -/
theorem unchanged (a : ModuleGrammar.Resolution) (origin : a.source = A.entry.source)
    (same : A.definition = a.language) :
    let plain := AuthoredCompilation.emit A.provider (A.parse,a)
    AuthoredCompilation.Issued A.provider A.grammar A.files A.pick plain ∧
      (⟨A.definition,ResidualQueries.Scoped.issue (OrderedQueries.width A.definition)
        A.result.program⟩ : Σ l : LanguageDef.Source, PathsModulo.Library l.rewrites.length) =
        ⟨plain.entry.language,plain.program⟩ := by
  obtain ⟨n,here⟩ := AuthoredCompilation.offered A.choices A.entry A.chosen
  exact AuthoredCompilation.direct A.provider A.grammar A.files A.pick (proposalsAt A.choices n)
    (t := A.result) ((compiled_iff ..).mpr
      ⟨A.valid,((declarations_iff ..).mp (here n le_rfl)).2,rfl⟩) a origin same

/-- All source alternatives occur. The positions and the order in
which the machine traverses the proof may be chosen afterwards. -/
theorem occurs_iff (env : Engine.RelationEnv) (text : String) (files : Files String)
    (pick : ApplicationPolicy) (choices : Signatures) (e : Declaration)
    (m : ScopedContexts.Reading) (order : Nat → Bool) (places : FrameSet) :
    Admits text files pick e.source ∧ e.submitted.signature ∈ choices e.source ↔
      ∃ A : Stage, A.provider = env ∧ A.grammar = text ∧ A.files = files ∧ A.pick = pick ∧
        A.choices = choices ∧ A.entry = e ∧ A.reading = m ∧ A.select = order ∧ A.places = places := by
  constructor
  · rintro ⟨⟨fmt,read,valid⟩,chosen⟩
    obtain ⟨p,hp⟩ := (fmt.parser.entry_iff _ _ _).mpr valid
    exact ⟨⟨env,text,files,pick,p,choices,e,⟨fmt,read,hp⟩,chosen,m,order,places⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨A,_,rfl,rfl,rfl,rfl,rfl,_⟩
    obtain ⟨fmt,read,parsed⟩ := A.valid
    exact ⟨⟨fmt,read,(fmt.parser.entry_iff ..).mp ⟨_,parsed⟩⟩,A.chosen⟩

/-- The selected environments are independent of any particular
proof. Larger formation bounds may add further readings. -/
def signaturesOf (offers : Proposals) : Signatures :=
  fun e => (offers e).map AuthoredFormation.Submission.signature

def retain (env : Engine.RelationEnv) (text : String) (files : Files String)
    (pick : ApplicationPolicy) (choices : Signatures) (m : ScopedContexts.Reading)
    (order : Nat → Bool) (places : LanguageDef.Source → FrameSet)
    (t : DeclaredImage) (h : ReadingOf choices env text files pick t) : Stage :=
  ⟨env,text,files,pick,t.parse,choices,t.entry,h.1,h.2.1,m,order,places t.entry.language⟩

section Readings

variable (env : Engine.RelationEnv) (text : String) (files : Files String)
    (pick : ApplicationPolicy) (offers : Proposals)
    (m : ScopedContexts.Reading) (order : Nat → Bool) (places : LanguageDef.Source → FrameSet)

theorem extracted {t : DeclaredImage} (h : Compiled env text files pick offers t) :
    ReadingOf (signaturesOf offers) env text files pick t := by
  obtain ⟨parsed,submitted,eq⟩ := (compiled_iff ..).mp h
  exact ⟨parsed,List.mem_map_of_mem submitted,eq⟩

/-- Read all the declarations accepted over the packed parse forest.
The chart bound does not bound the runs of these programs. -/
def packed (rounds : Nat) : Option (List Stage) :=
  match done : packedAt env text files pick Declaration.language (declarations offers) rounds with
  | none => none
  | some batch =>
    some (batch.attach.map fun t =>
      retain env text files pick (signaturesOf offers) m order places t.val
        (extracted env text files pick offers
          ((packed_at _ _ _ _ _ _ done _).mp t.property)))

theorem packed_iff {rounds : Nat} {output : List Stage}
    (done : packed env text files pick offers m order places rounds = some output) (e : Declaration) :
    (∃ A ∈ output, A.entry = e) ↔ ∃ t, Compiled env text files pick offers t ∧ t.entry = e := by
  unfold packed at done
  split at done
  · contradiction
  · rename_i batch finished
    obtain rfl := Option.some.inj done
    have read := packed_at env text files pick Declaration.language (declarations offers) finished
    constructor
    · rintro ⟨A,member,rfl⟩
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp member
      exact ⟨t.val,(read _).mp t.property,rfl⟩
    · rintro ⟨t,valid,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨⟨t,(read _).mpr valid⟩,List.mem_attach _ _,rfl⟩,rfl⟩

variable (choices : Signatures)

/-- Exhaustive finite approximations include every accepted choice
of argument sorts and binder dependencies at the selected signatures. -/
def explore (n : Nat) : Option (List Stage) :=
  match done : atLevel choices env text files pick n with
  | none => none
  | some batch =>
    some (batch.attach.map fun t =>
      retain env text files pick choices m order places t.val
        (reading_of _ _ _ _ _ done t.property))

theorem retained (t : DeclaredImage) (h : ReadingOf choices env text files pick t) :
    (retain env text files pick choices m order places t h).result = t := by
  obtain ⟨p,e,program⟩ := t
  have eq := h.2.2
  dsimp only at eq
  subst program
  rfl

theorem explore_iff (t : DeclaredImage) :
    (∃ n output, explore env text files pick m order places choices n = some output ∧
      ∃ A ∈ output, A.result = t) ↔ ReadingOf choices env text files pick t := by
  constructor
  · rintro ⟨n,output,seen,A,inside,rfl⟩
    unfold explore at seen
    split at seen
    · contradiction
    · rename_i batch done
      obtain rfl := Option.some.inj seen
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp inside
      have known := reading_of choices env text files pick done p.property
      rw [retained env text files pick m order places choices p.val known]
      exact known
  · intro valid
    obtain ⟨n,batch,compiled,here⟩ := (listed _ _ _ _ _ _).mpr valid
    refine ⟨n,?_⟩
    unfold explore
    split
    · rename_i miss;rw [miss] at compiled;contradiction
    · rename_i bs done
      obtain rfl := Option.some.inj (done.symm.trans compiled)
      refine ⟨_,rfl,_,List.mem_map.mpr ⟨⟨t,here⟩,List.mem_attach _ _,rfl⟩,?_⟩
      exact retained env text files pick m order places choices t valid

end Readings

/-- The operational theory before compilation, closed under the chosen
frames and declared conversions at both ends. -/
def source : GSLT where
  Term := Pattern
  equations := (ScopedContexts.source A.provider A.definition A.reading).equations
  rewrites x y := ∃ a, modulo A.provider A.definition A.reading A.places a x y
  rewrites_resp_left := by
    rintro x y z h ⟨a,u,v,p,q,r⟩
    have E := (ScopedContexts.source A.provider A.definition A.reading).equations.iseqv
    exact ⟨z,⟨a,u,v,E.trans (E.symm h) p,q,r⟩,E.refl _⟩
  rewrites_resp_right := by
    rintro x y z ⟨a,u,v,p,q,r⟩ h
    have E := (ScopedContexts.source A.provider A.definition A.reading).equations.iseqv
    exact ⟨a,u,v,p,q,E.trans r h⟩

def fires (t : DeclaredImage) (x y : Pattern) : Prop :=
  ∃ a, segment A.reading A.select A.places t.program a (scope x) (scope y)

theorem fires_iff (x y : Pattern) :
    A.fires A.result x y ↔ A.source.Step x y := by
  apply exists_congr
  intro event
  refine Iff.trans (ContextualReduction.segment_iff A.provider A.definition A.reading
    A.select A.places event x (scope y)) ?_
  constructor
  · rintro ⟨z,step,e⟩
    obtain rfl := scope_injective e
    exact step
  · exact fun step => ⟨y,step,rfl⟩

theorem converts (x y : Pattern) :
    conversion A.result.program x y ↔ A.source.Equiv x y :=
  ConditionalExecution.conversion_iff A.provider A.definition .schematic x y

/-- The actual target action on scoped inputs and outputs. A computation
does not require another parse after every transition. -/
def presentation : OperationalComparison A.source where
  conversion := conversion A.result.program
  reduction := A.fires A.result
  converts := A.converts
  steps := A.fires_iff

def execution : GSLT := A.presentation.target

def comparison : (⟨A.source⟩ : OperationalTheory) ≅ ⟨A.execution⟩ :=
  A.presentation.iso

abbrev Edge (t : DeclaredImage) (x y : Pattern) :=
  Σ event, PLift (segment A.reading A.select A.places t.program event (scope x) (scope y))

abbrev History (t : DeclaredImage) (x y : Pattern) :=
  Σ events, PLift (ContextualReduction.Trace (segment A.reading A.select A.places t.program) events (scope x) (scope y))

abbrev Conversion (t : DeclaredImage) (x y : Pattern) :=
  Σ n, PLift ((ConditionalExecution.layer t.program n).r x y)

def Evidence (t : DeclaredImage) (x y : Pattern) : Test → Type
  | .same => PLift (scope x = scope y)
  | .equivalent => Conversion t x y
  | .contraction => A.Edge t x y
  | .reach => A.History t x y
  | .modulo => Σ z : Pattern, A.History t x z × Conversion t z y

theorem trace_iff (x y : Pattern) :
    A.source.MultiStep x y ↔ Nonempty (A.History A.result x y) := by
  constructor
  · intro run
    refine GSLT.MultiStep.rec (S := A.source)
      (motive := fun s t _ => Nonempty (A.History A.result s t)) ?_ ?_ run
    · exact fun _ => ⟨⟨[],⟨.nil _⟩⟩⟩
    · intro a b c step _ tail
      obtain ⟨event,edge⟩ := (A.fires_iff _ _).mpr step
      obtain ⟨⟨events,proof⟩⟩ := tail
      exact ⟨⟨event :: events,⟨.cons edge proof.down⟩⟩⟩
  · rintro ⟨⟨events,r⟩⟩
    obtain ⟨t,run,eq⟩ := (ContextualReduction.trace_iff A.provider A.definition A.reading A.select
      A.places events x (scope y)).mp r.down
    obtain rfl := scope_injective eq
    clear r eq
    induction run with
    | nil => exact .refl _
    | cons h _ ih => exact .step ⟨_,h⟩ ih

theorem evidence_iff (x y : Pattern) (query : Test) :
    query.holds A.source x y ↔ Nonempty (A.Evidence A.result x y query) := by
  cases query with
  | same => exact ⟨fun h => ⟨⟨congrArg scope h⟩⟩,fun ⟨h⟩ => scope_injective h.down⟩
  | equivalent =>
    refine (A.converts x y).symm.trans ?_
    exact ⟨fun ⟨n,h⟩ => ⟨⟨n,⟨h⟩⟩⟩,fun ⟨⟨n,h⟩⟩ => ⟨n,h.down⟩⟩
  | contraction =>
    refine (A.fires_iff x y).symm.trans ?_
    exact ⟨fun ⟨e,h⟩ => ⟨⟨e,⟨h⟩⟩⟩,fun ⟨⟨e,h⟩⟩ => ⟨e,h.down⟩⟩
  | reach => exact A.trace_iff x y
  | modulo =>
    constructor
    · rintro ⟨z,p,h⟩
      obtain ⟨run⟩ := (A.trace_iff x z).mp p
      obtain ⟨n,q⟩ := (A.converts z y).mpr h
      exact ⟨⟨z,run,n,⟨q⟩⟩⟩
    · rintro ⟨⟨z,p,n,c⟩⟩
      exact ⟨z,(A.trace_iff x z).mpr ⟨p⟩,(A.converts z y).mp ⟨n,c.down⟩⟩

/-- Pin the entry *and* its parse alternative before replay. -/
def Offered (height : Nat) (t : DeclaredImage) : Prop :=
  ∃ batch, atLevel A.choices A.provider A.grammar A.files A.pick height = some batch ∧
    t ∈ batch ∧ t.parse = A.parse ∧ t.entry = A.entry

theorem offered_eq {n : Nat} {t : DeclaredImage} (offered : A.Offered n t) : t = A.result := by
  obtain ⟨batch,run,mem,same,entry⟩ := offered
  have written := (reading_of _ _ _ _ _ run mem).2.2
  obtain ⟨p,e,program⟩ := t
  dsimp only at same entry written
  subst p e program
  rfl

/-- A single emitted alternative supports every observation, including
all the addresses in a history. Syntax and formation are bounded together. -/
theorem one_program {E : Type*} (start finish : E → Pattern) (query : E → Test) :
    (∀ e, (query e).holds A.source (start e) (finish e)) ↔
      ∃ (t : DeclaredImage) (N : Nat), (∀ n ≥ N, A.Offered n t) ∧
        Nonempty (∀ e, A.Evidence t (start e) (finish e) (query e)) := by
  constructor
  · intro yes
    obtain ⟨N,hn⟩ := AuthoredCompilation.cofinal _ _ _ _ _ A.issued
    refine ⟨A.result,N,?_,⟨fun e => Classical.choice ((A.evidence_iff _ _ _).mp (yes e))⟩⟩
    intro n ge
    obtain ⟨batch,hb,hit⟩ := hn n ge
    exact ⟨batch,hb,hit,rfl,rfl⟩
  · rintro ⟨t,N,offered,⟨proof⟩⟩
    obtain rfl := A.offered_eq (offered N le_rfl)
    exact fun e => (A.evidence_iff _ _ _).mpr ⟨proof e⟩

end Stage


/-! Transport arrows by the comparison at their two endpoints.
This construction applies to each of the categories of observations
of the very same contextual program. -/
namespace Comparison

universe u w

variable {C : Type u} [Category.{0} C] {A : Type w} {S T : A → C} (component : ∀ A, S A ≅ T A)

def target : InducedCategory C S ⥤ C where
  obj A := T A
  map {A B} f := (component A).inv ≫ f.hom ≫ (component B).hom
  map_id := by
    intro A
    change (component A).inv ≫ 𝟙 _ ≫ (component A).hom = _
    simp
  map_comp := by
    intro A B D f g
    change (component A).inv ≫ (f.hom ≫ g.hom) ≫ (component D).hom = _
    simp

def natural : inducedFunctor S ≅ target component :=
  NatIso.ofComponents (fun A => component A) (by
    intro A B f
    change f.hom ≫ (component B).hom = (component A).hom ≫ (component A).inv ≫ f.hom ≫ (component B).hom
    simp)

noncomputable def lift : IndDiagram.lift (inducedFunctor S) ≅
    IndDiagram.lift (target component) :=
  IndDiagram.liftFunctor.mapIso (natural component)

noncomputable def fullyFaithful : (IndDiagram.lift (target component)).FullyFaithful :=
  IndDiagram.liftFullyFaithful ((fullyFaithfulInducedFunctor S).ofIso (natural component))

end Comparison


/-- The arrow is a map of the source theories. The machine is required
to respect exactly their equations and primitive contextual transitions. -/
def operational (A : Stage) : OperationalTheory := ⟨A.source⟩
abbrev Language := InducedCategory OperationalTheory operational
abbrev data (A : Language) : Stage := A
abbrev source := inducedFunctor operational

abbrev program : Language ⥤ OperationalTheory :=
  Comparison.target (S := operational) (T := fun A => ⟨A.execution⟩) Stage.comparison

def comparison : source ≅ program :=
  Comparison.natural (S := operational) (T := fun A => ⟨A.execution⟩) Stage.comparison

noncomputable section

open Mettapedia.CategoryTheory.IndDiagram (Represents)

abbrev compileInd := IndDiagram.lift program

def comparisonInd : IndDiagram.lift source ≅ compileInd :=
  IndDiagram.liftFunctor.mapIso comparison

def fullyFaithful : compileInd.FullyFaithful :=
  IndDiagram.liftFullyFaithful ((fullyFaithfulInducedFunctor operational).ofIso comparison)

abbrev system (X : IndDiagram Language) := X.F ⋙ program
abbrev original (X : IndDiagram Language) := X.F ⋙ source
abbrev atStage (X : IndDiagram Language) (i : X.I) (x : Pattern) := inject (system X) i x
abbrev atSource (X : IndDiagram Language) (i : X.I) (x : Pattern) := inject (original X) i x

universe v w

section Graph

variable (X : IndDiagram Language) {V : Type v} {E : Type w} [Finite V] [Finite E]
   (stage : V → X.I) (terms : V → Pattern) (src dst : E → V) (query : E → Test)

def Run (A : Language) (first last : E → Pattern) (types : E → Test) : Prop :=
  ∃ (t : DeclaredImage) (N : Nat), (∀ n ≥ N, (data A).Offered n t) ∧
    Nonempty (∀ e, (data A).Evidence t (first e) (last e) (types e))

omit [Finite E] in
theorem run_iff (A : Language) (first last : E → Pattern) (types : E → Test) :
    Run A first last types ↔ ∀ e, (types e).holds (data A).execution (first e) (last e) := by
  refine ((data A).one_program first last types).symm.trans ?_
  exact forall_congr' fun e => ⟨(types e).carry (data A).comparison.hom,
    (types e).carry (data A).comparison.inv⟩

/-- Interpret the source observations independently at each vertex.
The compiled readings also hold, and conversely. -/
theorem graph_iff :
    (∀ e, (query e).holds (theory (original X))
      (atSource X (stage (src e)) (terms (src e))) (atSource X (stage (dst e)) (terms (dst e)))) ↔
    (∀ e, (query e).holds (theory (system X))
      (atStage X (stage (src e)) (terms (src e))) (atStage X (stage (dst e)) (terms (dst e)))) := by
  refine (simultaneous (original X) stage terms src dst query).trans ?_
  refine Iff.trans ?_ (simultaneous (system X) stage terms src dst query).symm
  refine exists_congr fun j => exists_congr fun legs => forall_congr' fun e => ?_
  exact ⟨(query e).carry (data (X.F.obj j)).comparison.hom,
    (query e).carry (data (X.F.obj j)).comparison.inv⟩

/-- Finitely many true observations of an arbitrary small filtered
diagram have one common stage, one syntax bound and one actual emitted
translation. Each vertex from a given origin uses the same leg. -/
theorem common_stage :
    (∀ e, (query e).holds (theory (original X))
      (atSource X (stage (src e)) (terms (src e))) (atSource X (stage (dst e)) (terms (dst e)))) ↔
      ∃ (j : X.I) (r : ∀ i, i ∈ Set.range stage → (i ⟶ j)), Run (X.F.obj j)
        (fun e => (X.F.map (r _ (Set.mem_range_self (src e)))).hom.mapTerm (terms (src e)))
        (fun e => (X.F.map (r _ (Set.mem_range_self (dst e)))).hom.mapTerm (terms (dst e))) query := by
  refine (simultaneous (original X) stage terms src dst query).trans ?_
  exact exists_congr fun j => exists_congr fun _ =>
    (data (X.F.obj j)).one_program _ _ _

end Graph

section Listed

variable {I : Type} [SmallCategory I] [DecidableEq I] (R : PresentedRoutes.Presentation I)
  (free : R.Free) (certs : R.Supported) (F : I ⥤ Language) (h : R.Respects F)
  {S : Finset I} {gens : List Nat} (good : R.Inside S gens)
  {V : Type v} {E : Type w} [Finite V] [Finite E]
  (origin : V → I) (inside : ∀ a, origin a ∈ S)
  (terms : V → Pattern) (src dst : E → V) (query : E → Test)

include good in
/-- The selected word from each origin certifies both the generator
equations and every endpoint used in the library at the common stage. -/
theorem named_routes :
    let X := R.diagram free certs F h
    (∀ e, (query e).holds (theory (original X))
      (atSource X (R.project.obj (origin (src e))) (terms (src e)))
      (atSource X (R.project.obj (origin (dst e))) (terms (dst e)))) ↔
    ∃ k words r, R.Certified S gens k words r ∧ Run (F.obj k)
      (fun e => (F.map (r _ (inside (src e)))).hom.mapTerm (terms (src e)))
      (fun e => (F.map (r _ (inside (dst e)))).hom.mapTerm (terms (dst e))) query := by
  intro X
  refine Iff.trans (R.network free certs (original X) good origin inside terms src dst query) ?_
  refine exists_congr fun k => exists_congr fun w => exists_congr fun r => and_congr_right (fun _ => ?_)
  exact (data (F.obj k)).one_program _ _ _

include good in
/-- For an arbitrary ind-morphism one may choose the representing
arrow independently at each vertex. The receiving proof still uses
a common stage, one leg from each receiving origin and one compiled
program for the entire network. Its proof sites may differ. -/
theorem carry_network {X : IndDiagram Language} (stage : V → X.I)
    (given : ∀ e, (query e).holds (theory (original X))
      (atSource X (stage (src e)) (terms (src e))) (atSource X (stage (dst e)) (terms (dst e))))
    (map : X.value ⟶ (R.diagram free certs F h).value)
    (leg : ∀ v, X.F.obj (stage v) ⟶ F.obj (origin v))
    (rep : ∀ v, Represents map (stage v) (R.project.obj (origin v)) (leg v)) :
    ∃ k words r, R.Certified S gens k words r ∧ Run (F.obj k)
      (fun e => (F.map (r _ (inside (src e)))).hom.mapTerm ((leg (src e)).hom.mapTerm (terms (src e))))
      (fun e => (F.map (r _ (inside (dst e)))).hom.mapTerm ((leg (dst e)).hom.mapTerm (terms (dst e)))) query := by
  apply (named_routes R free certs F h good origin inside
    (fun v => (leg v).hom.mapTerm (terms v)) src dst query).mp
  intro e
  have yes := (query e).carry (transport source map) (given e)
  unfold atSource original at yes
  erw [transport_inject source (rep (src e)), transport_inject source (rep (dst e))] at yes
  exact yes

end Listed

/-- All five positive observations, including equality and conversion,
are reflected after cofinal reindexing. No inclusion of stages is
required. -/
theorem reindex_iff (D : IndDiagram Language) {I : Type} [SmallCategory I] [IsFiltered I]
    (p : I ⥤ D.I) [p.Final] (i j : I) (x y : Pattern) (q : Test) :
    q.holds (theory (system (D.reindex p))) (atStage (D.reindex p) i x) (atStage (D.reindex p) j y) ↔
      q.holds (theory (system D)) (atStage D (p.obj i) x) (atStage D (p.obj j) y) := by
  let e := D.reindexIso p
  have along (k : I) (t : Pattern) :
      (transport program e.hom).mapTerm (atStage (D.reindex p) k t) =
        atStage D (p.obj k) t := by
    have a := transport_inject program (D.reindex_rep p k) t
    erw [program.map_id] at a
    exact a
  rw [← along i,← along j]
  refine ⟨q.carry (transport program e.hom),fun y => ?_⟩
  have back := q.carry (transport program e.inv) y
  erw [inverse_term program e, inverse_term program e] at back
  exact back


end


end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
