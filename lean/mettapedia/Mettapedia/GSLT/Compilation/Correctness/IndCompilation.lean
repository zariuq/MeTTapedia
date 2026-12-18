module

public import Mettapedia.CategoryTheory.IndFunctoriality
public import Mettapedia.GSLT.Core.InferenceColimits
public import Mettapedia.GSLT.Compilation.Correctness.Presentation

/-!
# Compiling filtered diagrams of contextual presentations

A stage includes the binding signature, judgment forms, inference sites, frame
and labels of the answers. Its two readings arise from the source instances
and from firings of the compiled Transform rules. They agree on the ordered
premises of each inference. A map realizing inferences by derived rules then
induces a map of compiled programs at the same observation.

After passing to arbitrary filtered diagrams and arbitrary ind-morphisms,
the two compilations still agree. In particular a consequence obtained by
mixing proofs across stages has a finite witness on one compiled stage.
Only this witness stage needs a choice of proof trace. A derived-rule
translation can change the number of firings, so it need not transport
a trace unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompilation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom mapNatIso Represents)
open Mettapedia.OSLF.Binding (Signature MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.TypeTheory (IndexedPolynomial)
open Hosting.Premises.CallReturn (OrderedRuleSystem)

universe u

section Reading

variable {Q V Site : Type} (system : OrderedRuleSystem.{0,u} Q V Site)

/-- The ordered dependencies of the given system. The witness of each
local inference is a rule of that system, in particular a real firing
when the system comes from the compiler. -/
def inferenceTheory : InferenceTheory where
  Judgment := Q × V
  rule x ps := ∃ r : system.Rule x, system.premises r = ps

/-- Least closure of ordered dependencies agrees with the answer relation
of the call machine. -/
theorem holds_iff_calls [DecidableEq V] (q : Q) (v : V) :
    (inferenceTheory system).Holds (q, v) ↔ system.calls.leastModel q v := by
  rw [← system.nonempty_derivation_iff_leastModel]
  constructor
  · have go : ∀ x : (inferenceTheory system).Judgment, (inferenceTheory system).Holds x →
        Nonempty (system.signature.Fix () x) := by
      intro x h
      induction h with
      | hyp h => exact False.elim h
      | @infer x ps r _ ih =>
        obtain ⟨r, rfl⟩ := r
        exact ⟨.roll r (fun i : Fin (system.premises r).length => Classical.choice
          (ih (system.premises r)[i] (List.getElem_mem i.isLt)))⟩
    exact go _
  · rintro ⟨d⟩
    refine IndexedPolynomial.Fix.eliminate system.signature
      (fun _ x _ => (inferenceTheory system).Holds x) ?_ () (q, v) d
    intro _ x r _ ih
    refine .infer (ps := system.premises r) ⟨r, rfl⟩ ?_
    intro y mem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    exact ih i

end Reading

/-- A contextual presentation with labels for all judgments at a frame. -/
structure Stage where
  signature : Signature
  Head : Type
  arity : Head → List (MetaArity signature)
  G : Presentation arity
  frame : Frame signature
  Request : Type
  Value : Type
  [decValue : DecidableEq Value]
  label : Request → Value → Judgment arity frame
  covers : ∀ j, ∃ q v, label q v = j

attribute [instance] Stage.decValue

namespace Stage

variable (S : Stage)

abbrev source : InferenceTheory := inferenceTheory (S.G.inferences S.label)
abbrev program : InferenceTheory := inferenceTheory (S.G.firings S.label)

/-- The case in which a request itself is a judgment. -/
def ofPresentation {T : Signature} {Head : Type} {arity : Head → List (MetaArity T)}
    (G : Presentation arity) (B : Frame T) : Stage where
  signature := T
  Head := Head
  arity := arity
  G := G
  frame := B
  Request := Judgment arity B
  Value := Unit
  label j _ := j
  covers j := ⟨j, (), rfl⟩

/-- One step, including the complete list of citations, in both readings. -/
theorem rule_iff (x : S.Request × S.Value) (ps : List (S.Request × S.Value)) :
    S.program.rule x ps ↔ S.source.rule x ps := by
  constructor
  · rintro ⟨call, rfl⟩
    obtain ⟨inst, _, same⟩ := Presentation.instance_of_call call
    exact ⟨inst, same⟩
  · rintro ⟨inst, rfl⟩
    obtain ⟨call, _, same⟩ := Presentation.call_of_instance inst
    exact ⟨call, same⟩

/-- Both directions apply also under arbitrary ambient hypotheses. -/
def comparison : S.source ≅ S.program where
  hom :=
    { map := id
      realize := by
        intro x ps r Γ h
        exact .infer ((S.rule_iff x ps).mpr r) h }
  inv :=
    { map := id
      realize := by
        intro x ps r Γ h
        exact .infer ((S.rule_iff x ps).mp r) h }
  hom_inv_id := InferenceTheory.Translation.ext rfl
  inv_hom_id := InferenceTheory.Translation.ext rfl

theorem source_iff (x : S.Request × S.Value) :
    S.source.Holds x ↔ S.G.Holds (S.label x.1 x.2) :=
  (holds_iff_calls _ _ _).trans (Presentation.inferences_iff_holds S.covers _ _)

theorem program_iff (x : S.Request × S.Value) :
    S.program.Holds x ↔ S.G.Holds (S.label x.1 x.2) :=
  (holds_iff_calls _ _ _).trans (S.G.transform_iff_holds S.label S.covers _ _)

end Stage

/-- The arrows may change all the data of a stage. What must be preserved
is the ability to derive the image of a rule from its mapped premises. -/
instance : Category Stage where
  Hom S T := S.source ⟶ T.source
  id S := 𝟙 S.source
  comp f g := f ≫ g
  id_comp _ := InferenceTheory.Translation.ext rfl
  comp_id _ := InferenceTheory.Translation.ext rfl
  assoc _ _ _ := InferenceTheory.Translation.ext rfl

def source : Stage ⥤ InferenceTheory where
  obj := Stage.source
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def compile : Stage ⥤ InferenceTheory where
  obj := Stage.program
  map {S T} f := S.comparison.inv ≫ source.map f ≫ T.comparison.hom
  map_id _ := InferenceTheory.Translation.ext rfl
  map_comp _ _ := InferenceTheory.Translation.ext rfl

/-- This comparison is natural on translations of presentations. -/
def comparison : source ≅ compile :=
  NatIso.ofComponents Stage.comparison (fun _ => InferenceTheory.Translation.ext rfl)

section Contextual

open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Hosting.Premises (ContextualInference)

variable {S T : Signature} {Head Head' : Type} {arity : Head → List (MetaArity S)}
  {arity' : Head' → List (MetaArity T)} {G : Presentation arity} {H : Presentation arity'}
  {B : Frame S} {E : Frame T}

/-- A derivation at the judgment itself, with hypotheses in the same frame. -/
abbrev Under (G : Presentation arity) {B : Frame S}
    (Γ : Judgment arity B × Unit → Prop) (j : Judgment arity B) :=
  (Stage.ofPresentation G B).source.Derives Γ (j, ())

/-- Each instance of this rule is derivable with its premises as assumptions. -/
def DerivedRule (G : Presentation arity) (r : ContextualInference arity) : Prop :=
  ∀ (B : Frame S) (σ : Assignment r.frame.arity B.arity)
    (Γ : Judgment arity B × Unit → Prop),
    (∀ p ∈ r.premises, Under G Γ (p.instantiate σ)) → Under G Γ (r.conclusion.instantiate σ)

theorem primitive (G : Presentation arity) (i : G.Site) : DerivedRule G (G.rule i) := by
  intro B σ Γ hs
  let ps := (G.rule i).premises.map (fun p => (p.instantiate σ, ()))
  let inst : G.Instance (fun j (_ : Unit) => j) ((G.rule i).conclusion.instantiate σ) () :=
    { site := i
      assignment := σ
      premises := ps
      concludes := rfl
      cites := by
        apply List.forall₂_map_right_iff.mpr
        exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => rfl⟩ }
  refine .infer (ps := ps) ⟨inst, rfl⟩ ?_
  intro p mem
  obtain ⟨q, m, rfl⟩ := List.mem_map.mp mem
  exact hs q m

/-- It suffices to realize each instance of a single source rule under its
own premises. The map then acts on arbitrary open and closed consequences. -/
def byInstances (f : Judgment arity B → Judgment arity' E)
    (derive : ∀ (i : G.Site) (σ : Assignment (G.rule i).frame.arity B.arity)
      (Γ : Judgment arity' E × Unit → Prop),
      (∀ p ∈ (G.rule i).premises, Under H Γ (f (p.instantiate σ))) →
        Under H Γ (f ((G.rule i).conclusion.instantiate σ))) :
    Stage.ofPresentation G B ⟶ Stage.ofPresentation H E where
  map x := (f x.1, ())
  realize := by
    rintro ⟨x, ⟨⟩⟩ ps ⟨inst, rfl⟩ Γ children
    let r : G.Instance (fun j (_ : Unit) => j) x () := inst
    change Under H Γ (f x)
    rw [← r.concludes]
    refine derive r.site r.assignment Γ ?_
    intro p mem
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp mem
    let n : Fin r.premises.length := ⟨k.val, r.cites.length_eq ▸ k.isLt⟩
    rw [r.cites.get k.isLt n.isLt]
    exact children _ (List.get_mem r.premises n)

/-- Keeping the rule at each site gives such a map at every frame. -/
def bySites {G H : Presentation arity} (φ : Presentation.Hom G H) (B : Frame S) :
    Stage.ofPresentation G B ⟶ Stage.ofPresentation H B :=
  byInstances id fun i σ Γ proof =>
    (show DerivedRule H (G.rule i) from φ.rule_map i ▸ primitive H (φ.map i)) B σ Γ proof

end Contextual

noncomputable section

/-- Compilation of presented ind-objects, with no restriction on the maps
to stage inclusions, injective maps or equal diagram shapes. -/
abbrev compileInd : Ind Stage ⥤ Ind InferenceTheory := IndDiagram.lift compile

def comparisonInd : IndDiagram.lift source ≅ compileInd :=
  IndDiagram.liftFunctor.mapIso comparison

/-- At the observation of relative consequence, compilation reflects
translations as well as preserving them. No claim is made here that every
map of consequence relations comes from a syntactic signature morphism. -/
def compileFullyFaithful : compile.FullyFaithful :=
  let faithfulSource : source.FullyFaithful :=
    { preimage := fun f => f
      map_preimage := fun _ => rfl
      preimage_map := fun _ => rfl }
  faithfulSource.ofIso comparison

def compileIndFullyFaithful : compileInd.FullyFaithful :=
  IndDiagram.liftFullyFaithful compileFullyFaithful

/-- An arbitrary map of the compiled ind-objects determines a unique
translation of the original ind-objects at the same observation. -/
theorem reflect_map {A B : Ind Stage} (f : compileInd.obj A ⟶ compileInd.obj B) :
    ∃! g : A ⟶ B, compileInd.map g = f :=
  ⟨compileIndFullyFaithful.preimage f, compileIndFullyFaithful.map_preimage f,
    fun _ h => compileIndFullyFaithful.map_injective
      (h.trans (compileIndFullyFaithful.map_preimage f).symm)⟩

/-- Compiling the stages and forming their generated inference theory
agrees with realizing the compiled ind-object. -/
def realizeCompiled : compileInd ⋙ InferenceTheory.realize ≅
    IndDiagram.extend compile (fun X => InferenceTheory.realization (mapDiagram compile X)) :=
  IndDiagram.liftExtend compile (𝟭 _) InferenceTheory.realization

variable {X Y : IndDiagram Stage}

abbrev inputs (D : IndDiagram Stage) := mapDiagram source D
abbrev outputs (D : IndDiagram Stage) := mapDiagram compile D

def agreement (D : IndDiagram Stage) :
    InferenceTheory.ambient (inputs D).F ≅ InferenceTheory.ambient (outputs D).F where
  hom := InferenceTheory.transport (IndDiagram.mapNat comparison.hom D)
  inv := InferenceTheory.transport (IndDiagram.mapNat comparison.inv D)
  hom_inv_id := by
    rw [← InferenceTheory.transport_comp, ← IndDiagram.mapNat_comp, comparison.hom_inv_id,
      IndDiagram.mapNat_id, InferenceTheory.transport_id]
  inv_hom_id := by
    rw [← InferenceTheory.transport_comp, ← IndDiagram.mapNat_comp, comparison.inv_hom_id,
      IndDiagram.mapNat_id, InferenceTheory.transport_id]

theorem agreement_natural (f : X.value ⟶ Y.value) :
    InferenceTheory.transport (mapHom source f) ≫ (agreement Y).hom =
      (agreement X).hom ≫ InferenceTheory.transport (mapHom compile f) := by
  simp only [agreement]
  rw [← InferenceTheory.transport_comp, ← InferenceTheory.transport_comp,
    IndDiagram.mapNat_naturality]

abbrev Address (D : IndDiagram Stage) (i : D.I) :=
  (D.F.obj i).Request × (D.F.obj i).Value

/-- All inferences are available after identifying judgments along the diagram. -/
def Derivable (D : IndDiagram Stage) (i : D.I) (x : Address D i) : Prop :=
  (InferenceTheory.ambient (inputs D).F).Holds (InferenceTheory.inject (inputs D).F i x)

/-- Close under all compiled firings after the same identifications. -/
def Answer (D : IndDiagram Stage) (i : D.I) (x : Address D i) : Prop :=
  (InferenceTheory.ambient (outputs D).F).Holds (InferenceTheory.inject (outputs D).F i x)

theorem agreement_inject (D : IndDiagram Stage) (i : D.I) (x : Address D i) :
    (agreement D).hom.map (InferenceTheory.inject (inputs D).F i x) =
      InferenceTheory.inject (outputs D).F i x :=
  InferenceTheory.transport_inject (IndDiagram.mapNat_rep comparison.hom D i) x

theorem answer_iff_derivable (D : IndDiagram Stage) (i : D.I) (x : Address D i) :
    Answer D i x ↔ Derivable D i x := by
  unfold Answer
  rw [← agreement_inject]
  exact InferenceTheory.transport_iff (mapNatIso comparison D) (fun _ => False) _

/-- A stage answer on the actual compiled call machine. -/
abbrev Runs (S : Stage) (x : S.Request × S.Value) :=
  (S.G.firings S.label).calls.leastModel x.1 x.2

/-- A proof obtained by mixing stages runs at one stage after one arrow. -/
theorem runs_iff (D : IndDiagram Stage) (i : D.I) (x : Address D i) :
    Answer D i x ↔ ∃ (j : D.I) (f : i ⟶ j), Runs (D.F.obj j) ((D.F.map f).map x) := by
  refine (InferenceTheory.holds_iff (outputs D).F (i := i) x).trans ?_
  refine exists_congr fun j => exists_congr fun f => ?_
  exact holds_iff_calls ((D.F.obj j).G.firings (D.F.obj j).label) _ _

/-- A compiled observation contains neither fewer nor more answers than
the contextual judgments at finite stages. -/
theorem answer_iff (D : IndDiagram Stage) (i : D.I) (x : Address D i) :
    Answer D i x ↔ ∃ (j : D.I) (f : i ⟶ j),
      let y := (D.F.map f).map x
      (D.F.obj j).G.Holds ((D.F.obj j).label y.1 y.2) := by
  rw [runs_iff]
  exact exists_congr fun j => exists_congr fun _ =>
    (D.F.obj j).G.transform_iff_holds _ (D.F.obj j).covers _ _

/-- At the witness stage, the compiled call trace and the source
derivation have the same sites and the same ordered replies. -/
def Witness (S : Stage) (x : S.Request × S.Value) : Prop :=
  ∃ (p : (S.G.firings S.label).Derivation x.1 x.2)
    (q : (S.G.inferences S.label).Derivation x.1 x.2),
    OrderedRuleSystem.Derivation.trace _ p = OrderedRuleSystem.Derivation.trace _ q

theorem witness_iff (S : Stage) (x : S.Request × S.Value) : Witness S x ↔ Runs S x := by
  unfold Runs
  rw [← OrderedRuleSystem.nonempty_derivation_iff_leastModel]
  constructor
  · rintro ⟨p, _, _⟩
    exact ⟨p⟩
  · rintro ⟨p⟩
    obtain ⟨q, h⟩ := (S.G.derivation_trace_iff S.label x.1 x.2 _).mp ⟨p, rfl⟩
    exact ⟨p, q, h.symm⟩

theorem derivable_iff_witness (D : IndDiagram Stage) (i : D.I) (x : Address D i) :
    Derivable D i x ↔ ∃ (j : D.I) (f : i ⟶ j),
      Witness (D.F.obj j) ((D.F.map f).map x) := by
  rw [← answer_iff_derivable, runs_iff]
  exact exists_congr fun _ => exists_congr fun _ => (witness_iff _ _).symm

/-- Any representative of any ind-morphism carries answers. -/
theorem map_answer {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a)
    {x : Address X i} (hx : Answer X i x) : Answer Y j (a.map x) := by
  have p := (InferenceTheory.transport (mapHom compile f)).holds hx
  erw [InferenceTheory.transport_inject (h.map compile) x] at p
  exact p

theorem iso_answer_iff {e : X.value ≅ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents e.hom i j a)
    (x : Address X i) : Answer Y j (a.map x) ↔ Answer X i x := by
  have p := InferenceTheory.transport_iff (IndDiagram.mapHomIso compile e)
    (fun _ => False) (InferenceTheory.inject (outputs X).F i x)
  change (InferenceTheory.ambient (outputs Y).F).Holds
    ((InferenceTheory.transport (mapHom compile e.hom)).map
      (InferenceTheory.inject (outputs X).F i x)) ↔ _ at p
  erw [InferenceTheory.transport_inject (h.map compile) x] at p
  exact p

/-- Cofinal reindexing keeps and reflects answers at every represented stage. -/
theorem reindex_iff (D : IndDiagram Stage) {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ D.I) [p.Final] (j : J) (x : Address D (p.obj j)) :
    Answer (D.reindex p) j x ↔ Answer D (p.obj j) x :=
  (iso_answer_iff (e := D.reindexIso p) (D.reindex_rep p j) x).symm

end

end Mettapedia.GSLT.Compilation.Correctness.IndCompilation
