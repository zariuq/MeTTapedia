module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations
public import Mettapedia.GSLT.Compilation.Correctness.InterpretedPaths

/-!
# Executable interpretations and their typed endpoints

A checked operation transports a particular selected firing. The image
comes from the given specification's proof table and address computation.
Copying can require several firings, so its observation is a nonempty
path. Both constructions use the check that builds the stage translation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Term MetaArity ContextualAssignment DerivedSigMor mapArities)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (occurrenceAt? occurrenceDepthAt?)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
open Mettapedia.GSLT.Control.OperatorTemplates (address retain)
open IndexedOperational (OperationalTranslation PathTranslation)
open IndexedOperational.NonemptyPaths (positive)
open AuthoredStages
open AuthoredStages.HeadRule (Specification Checked Copies)
open AuthoredStages.Structural (Event)
open CompilationMorphisms (RealizesAction StepPreserving PathPreserving)

variable {A B : Stage} {a b : List (String × Nat)}
  {I : SourceInterpretation A.definition.terms B.definition.terms a b}
  {spec : Specification}

abbrev Firing (A : Stage) := Interpretations.Evidence Event.program ⟨A⟩

/-- The proof table and address computation are part of this arrow. -/
def operation (checked : Checked A B spec) :
    Interpretations.Object.mk A ⟶ Interpretations.Object.mk B :=
  ⟨.interpreted B spec, .operation checked⟩

theorem operation_maps (real : RealizesAction I.erased spec.images) (checked : Checked A B spec) :
    let f := StepPreserving.ofLinearChecked I spec real checked
    Interpretations.source.map (operation checked) = f.sourceHom ∧
      Interpretations.emitted.map (operation checked) = f.compiledHom :=
  ⟨OperationalTranslation.ext rfl, OperationalTranslation.ext rfl⟩

abbrev sent (checked : Checked A B spec) (e : Firing A) : Firing B :=
  Interpretations.send Interpretations.replayed (operation checked) e

/-- The unique computed image keeps the binder openings and both conversion
levels. Its proof is the actual replay at the selected target rule. -/
theorem operation_event (checked : Checked A B spec) (e : Firing A) :
    let u := e.val
    let v := (sent checked e).val
    spec.event B.definition u = some v ∧ Event.program B v ∧
      (v.start, v.finish) = (spec.image u.start, spec.image u.finish) ∧
      ∃ proof, spec.proof B.definition u.focus.first u.focus.proof = some proof ∧
        v = ⟨spec.image u.start, spec.image u.before, address spec.images u.before u.place,
          retain spec.images u.focus proof, spec.image u.after, spec.image u.finish,
          u.enter, u.leave⟩ := by
  intro u v
  have hit : spec.event B.definition u = some v :=
    Interpretations.sent Interpretations.replayed (operation checked) e
  refine ⟨hit, (sent checked e).property,
    Interpretations.boundaries Interpretations.replayed (operation checked) e, ?_⟩
  obtain ⟨proof, found, result⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨proof, found, (Option.some.inj result).symm⟩

variable {p : Declares A.definition.terms a} {q : Declares B.definition.terms b}
  {v : String → ValueSort} {Γ Δ : List ValueSort} {s z : ValueSort}
  {x : Term (Scoped A.definition.terms v) Γ s}
  {y : Term (Scoped A.definition.terms v) Δ z}

/-- No target search or independent choice of endpoints. Each endpoint
is obtained by the intrinsically typed action on the corresponding input. -/
theorem operation_readback (coh : OnGenerators p q I.typed I.erased)
    (real : RealizesAction I.erased spec.images) (checked : Checked A B spec)
    (e : Firing A) (first : e.val.start = pattern x) (last : e.val.finish = pattern y) :
    let out := (sent checked e).val
    spec.event B.definition e.val = some out ∧ Event.program B out ∧
      (out.start, out.finish) =
        (pattern (v := I.typed.sortMap ∘ v) (act I.typed x),
         pattern (v := I.typed.sortMap ∘ v) (act I.typed y)) ∧
      I.applyPattern e.val.start = .ok out.start ∧ I.applyPattern e.val.finish = .ok out.finish := by
  intro out
  obtain ⟨hit, valid, eq, _⟩ := operation_event checked e
  rw [first, last] at eq
  have typed : (out.start, out.finish) =
      (pattern (v := I.typed.sortMap ∘ v) (act I.typed x),
       pattern (v := I.typed.sortMap ∘ v) (act I.typed y)) :=
    eq.trans (Prod.ext (coh.readback real.toRealizesPattern x).symm
      (coh.readback real.toRealizesPattern y).symm)
  refine ⟨hit, valid, typed, ?_, ?_⟩
  · rw [first, (Prod.mk.inj typed).1]
    exact coh.applyErased_eq real.toRealizesPattern x
  · rw [last, (Prod.mk.inj typed).2]
    exact coh.applyErased_eq real.toRealizesPattern y

/-- A copy is interpreted at the observation of nonempty paths. -/
def copies (checked : Copies A B spec) :
    AuthoredStages.PositivePaths.Object.mk A ⟶ AuthoredStages.PositivePaths.Object.mk B :=
  ⟨spec.image, .repeatArg checked⟩

/-- Forget the stronger guarantee that a source step takes the target
forward by at least one move. -/
def toPath {S T : GSLT} (f : OperationalTranslation (positive S) (positive T)) :
    PathTranslation S T :=
  ⟨f.mapTerm, f.mapEquiv, fun h => Copies.toClosure (f.mapStep (.single h))⟩

theorem copies_maps (real : RealizesAction I.erased spec.images) (checked : Copies A B spec) :
    let f := PathPreserving.ofCopies I spec real checked
    toPath (S := A.source) (T := B.source)
      (PositivePaths.source.map (copies checked)) = f.sourceHom ∧
      toPath (S := A.execution) (T := B.execution)
        (PositivePaths.emitted.map (copies checked)) = f.compiledHom :=
  ⟨PathTranslation.ext rfl, PathTranslation.ext rfl⟩

/-- Even after identifying the endpoints through typed readback the path
has a first emitted move and an ordered remaining history. -/
theorem copies_readback (coh : OnGenerators p q I.typed I.erased)
    (real : RealizesAction I.erased spec.images) (checked : Copies A B spec)
    (step : A.execution.Step (pattern x) (pattern y)) :
    let left := pattern (v := I.typed.sortMap ∘ v) (act I.typed x)
    let right := pattern (v := I.typed.sortMap ∘ v) (act I.typed y)
    Relation.TransGen B.execution.Step left right ∧ Nonempty (PositivePaths.Record B left right) := by
  dsimp only
  rw [coh.readback real.toRealizesPattern x, coh.readback real.toRealizesPattern y]
  have run := (PositivePaths.emitted.map (copies checked)).mapStep (Relation.TransGen.single step)
  refine ⟨run, ((PositivePaths.records B).erases_iff _ _).mpr ?_⟩
  exact Relation.TransGen.mono (fun _ _ => (B.fires_iff _ _).mp) _ _ run

/-- In the linear check a visible cut keeps the same unit. An independent
unit name supplied by an editor is accurate exactly when it agrees there. -/
theorem unit_iff (real : RealizesAction I.erased spec.images) (checked : Checked A B spec)
    {k : CollType} {xs : List Pattern} {tail : Option String} {u : String}
    (cut : A.places.group () k xs tail = some (some u, ()))
    (wf : ArityWellFormed a (.apply u [])) :
    I.applyPattern (.apply u []) = .ok (.apply (I.unitRename u) []) ↔ I.unitRename u = u := by
  have fixes := Control.OperatorTemplates.nullary (checked.positions.group cut).2 u
  simp only [↓reduceIte] at fixes
  rw [SourceInterpretation.applyPattern, real.toRealizesPattern.applyErased_of_wf wf, fixes]
  simp [eq_comm]

section Slots

open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substituteList_eq_map)
open Mettapedia.GSLT.Control.OperatorTemplates (Action Linear Visit locatedAt lookup position build slots)

variable {r t u : List GrammarRule} {c : List (String × Nat)}
  {J : SourceInterpretation r t a b} {images : Action}

private def probes {M : List (MetaArity (aritySignature b))} (name : Nat → String) :
    ContextualAssignment (signature (aritySignature b) (fvarDecl b)) M [] :=
  fun i => .op (.inr (.mk (name i.val))) .nil

private theorem read_probes :
    ∀ (M : List (MetaArity (aritySignature b))) (name : Nat → String),
      readbackArgs (DerivedSigMor.tuple (probes (b := b) (M := M) name)) =
        List.ofFn fun i : Fin M.length => Pattern.fvar (name i.val)
  | [], _ => rfl
  | _ :: ms, name => by
    rw [List.ofFn_succ]
    exact congrArg (List.cons _) (read_probes ms fun i => name (i+1))

/-- Reading a template on named slots gives the actual expression built
by the executable operation, for every choice of slot names. -/
theorem probe_action (real : RealizesAction J.erased images) (op : String) (n : Nat)
    (ok : ∀ k, (op,k) ∈ a → n = k) (name : Nat → String) :
    templatePattern name (J.erased.template (sort := ()) (.apply op n ok)) =
      build images op (List.ofFn fun i : Fin n => .fvar (name i.val)) := by
  let M := mapArities J.erased.sortMap ((aritySignature a).arity (s := ()) (.apply op n ok))
  have eq := real.on_apply (label := op) (n := n) (ok := ok)
    (DerivedSigMor.tuple (probes (b := b) (M := M) name))
  erw [DerivedSigMor.slots_tuple (probes (b := b) (M := M) name)] at eq
  have len : M.length = n := by simp [M, mapArities, aritySignature, arityOpArity]
  exact eq.trans <| congrArg (build images op) <| (read_probes M name).trans <|
    congrArg (fun m => List.ofFn fun i : Fin m => Pattern.fvar (name i.val)) len

private theorem visit {i : Nat} {x : Pattern} {path : List Nat} (h : Visit i x path)
    {σ : Nat → Pattern} {name : String} (atSlot : σ i = .fvar name) (depth : Nat) :
    occurrenceAt? (substitute σ x) path = some name ∧
      occurrenceDepthAt? (substitute σ x) path depth = some depth := by
  induction h with
  | here => simp [substitute, atSlot, occurrenceAt?, occurrenceDepthAt?]
  | @through _ _ left _ _ _ _ _ ih =>
    have len : left.length = (left.map (substitute σ)).length := by simp
    simp only [substitute, substituteList_eq_map, List.map_append, List.map_cons,
      occurrenceAt?, occurrenceDepthAt?]
    rw [len, List.getElem?_append_right le_rfl, Nat.sub_self]
    exact ih

/-- Check the editor's slot route against the one used by the executable
address action. Images mention declared arities, while symbols outside
the table pass through. -/
structure OnSlots (J : SourceInterpretation r t a b) (images : Action) : Prop where
  declared : ∀ row ∈ images, (row.symbol, row.arity) ∈ a
  route : ∀ op n, (∀ k, (op,k) ∈ a → n = k) → ∀ i < n,
    J.childPath op i = some (position images op n i)

theorem OnSlots.reaches (h : OnSlots J images) (real : RealizesAction J.erased images)
    (linear : Linear images) (op : String) (n : Nat)
    (ok : ∀ k, (op,k) ∈ a → n = k) (i : Nat) (lt : i < n) (path : List Nat)
    (mapped : J.childPath op i = some path) (name : Nat → String) (depth : Nat) :
    let result := templatePattern name (J.erased.template (sort := ()) (.apply op n ok))
    occurrenceAt? result path = some (name i) ∧ occurrenceDepthAt? result path depth = some depth := by
  have eq := Option.some.inj (mapped.symm.trans (h.route op n ok i lt))
  subst path
  rw [probe_action real, build, List.length_ofFn]
  cases found : lookup images op n with
  | none => simp [position, found, occurrenceAt?, occurrenceDepthAt?, lt]
  | some row =>
    apply visit (locatedAt linear lt found).1
    simp [slots, lt]

theorem OnSlots.accurate (h : OnSlots J images) (real : RealizesAction J.erased images)
    (linear : Linear images) : J.ChildPathOnTemplate := by
  have reaches := fun op n ok i lt path mapped name =>
    (h.reaches real linear op n ok i lt path mapped name 0).1
  refine ⟨reaches, ?_⟩
  intro next op n ok i lt path mapped
  by_cases present : (a.lookup op).isSome
  · exact compChildPath_eq_of_declared J next op n ok i path mapped present
      (reaches op n ok i lt path mapped)
  have miss (m : Nat) : lookup images op m = none := by
    cases found : lookup images op m with
    | none => rfl
    | some row =>
      unfold lookup at found
      have selected := List.find?_some found
      have symbol := beq_iff_eq.mp (Bool.and_eq_true_iff.mp selected).1
      have mem := h.declared row (List.mem_of_find?_eq_some found)
      rw [symbol] at mem
      exact False.elim (present (List.lookup_isSome_iff.mpr ⟨_,mem,beq_self_eq_true _⟩))
  apply compChildPath_eq_of_strict J next op n ok i lt path mapped
  · rw [h.route op n ok i lt, position, miss]
  · intro name m valid
    rw [probe_action real, build, List.length_ofFn, miss]

theorem OnSlots.compose (h : OnSlots J images) (real : RealizesAction J.erased images)
    (linear : Linear images) {P : Declares r a} {Q : Declares t b}
    (test : OnGenerators P Q J.typed J.erased) (K : SourceInterpretation t u b c)
    (x : Term (Scoped r v) Γ s) (path : List Nat) :
    (J.comp K).movePath (pattern x) path = (J.movePath (pattern x) path).bind
      (K.movePath (pattern (v := J.typed.sortMap ∘ v) (act J.typed x))) :=
  SourceInterpretation.comp_movePath J K (h.accurate real linear) real.toPreservesCoreForms
    (test.applyErased_eq real.toRealizesPattern x) path

end Slots

#print axioms operation_maps
#print axioms operation_event
#print axioms operation_readback
#print axioms copies_maps
#print axioms copies_readback
#print axioms unit_iff
#print axioms OnSlots.reaches
#print axioms OnSlots.compose

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations
