module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.CheckedSolution
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.SolverRecord
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.Firings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PrincipalAnswers

/-!
# A firing of the specification is a step of the calculus (T3, sound, ground stores)

Take a firing that the reference specification admits (`hoStepDecideFuel … = .admitted`), on a
store of ground atoms: the state declares no unknown and keeps no disequation, and the firing makes
no name, adds no disequation, asks only equality guards and asks for a most general solution; the
atoms it makes get the identifiers the specification gives them. Let its terms be the erasures of
the terms of a rule
of the calculus (`ruleOf`) and its atoms' labels those of a ground state (`groundState`)
(`GroundFiring`). The guards and made atoms may mention unknowns that no equation does: the check
keeps them apart (`hoApartOutside`), and the principal answer leaves them free.

Then (`ground_firing_sound`):
* **the canonical firing of the rule is admitted** by the contextual step
  (`RuleSyntax.step` at `Frames.contextual`, with declarations as extensions);
* **the specification's next store is the step's result written out along the principal
  answer**: there is a principal answer `σc` of the firing's information and a key map under which
  each atom of the next store is the erasure of the result's atom at its identifier, instantiated
  along `σc`; the identifiers are the result's, the made identifiers are the firing's, and the
  erasure is one to one on the written-out store.

The proof reads the solver's record as the firing's own data (`hoStepSolveFuel_record`), the
information of the canonical firing as the specification's equations (`eraseStore_firingStore`),
and the check's solution as the principal answer (`checked_reading`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder
open Interface (Frames)
open Interface.Frames (Frame)
open RuleSyntax (Contextual.extend Contextual.weakenNames Contextual.canonicalOpening)

/-! ## Ground states and rules from closed terms -/

/-- The frame that declares no name. -/
abbrev groundFrame : Frame tcalcSignature := ⟨Empty, Empty.elim⟩

/-- The key map of the frame that declares no name. -/
abbrev groundKey : groundFrame.Names → TCalcSpec.VarKey := Empty.elim

/-- A rule of the calculus built from closed terms of its frame: take and read patterns, told
equations, equality guards and made atoms. It has no collect pattern. -/
def ruleOf (N : Frame tcalcSignature) (takes reads : List (Closed N))
    (tells guards : List (Closed N × Closed N)) (produce : List (Closed N)) :
    RuleSyntax.Rule (RuleSyntax.Contextual.Terms tcalcSignature) where
  locals := N
  body := ⟨takes.map observe, reads.map observe, tells.map fun e => (observe e.1, observe e.2),
    guards.map fun g => .equal (observe g.1) (observe g.2), produce.map observe⟩
  collect := []

/-- A state of the calculus that declares no name and knows nothing: its labels are closed. -/
def groundState (present : Finset TCalcSpec.OccId) (label : TCalcSpec.OccId → Closed groundFrame) :
    RuleSyntax.State (RuleSyntax.Contextual.Terms tcalcSignature) TCalcSpec.OccId :=
  ⟨groundFrame, [], present, fun o => observe (label o)⟩

/-- The erasure of an observation: the erasure of its term. -/
def eraseObservation {V : Type} {decl : V → MetaArity tcalcSignature} (key : V → TCalcSpec.VarKey) :
    Observation tcalcSignature decl → Raw
  | ⟨_, _, t⟩ => erase key t

theorem eraseObservation_observe {V : Type} {decl : V → MetaArity tcalcSignature}
    (key : V → TCalcSpec.VarKey) {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature decl) Γ s) : eraseObservation key (observe t) = erase key t :=
  rfl

section Canonical

variable {N : Frame tcalcSignature} {takes reads produce : List (Closed N)}
  {tells guards : List (Closed N × Closed N)}
  {P : RuleSyntax.Program (RuleSyntax.Contextual.Terms tcalcSignature)}

/-- The canonical firing of a rule built from closed terms, at the frame with no name. -/
abbrev groundFiring (occurrence : P.Occurrences (ruleOf N takes reads tells guards produce))
    (taken readIds made : List TCalcSpec.OccId) :
    RuleSyntax.Firing TCalcSpec.OccId (RuleSyntax.Contextual.declarations tcalcSignature) P
      groundFrame :=
  RuleSyntax.Contextual.canonical (F := groundFrame) (ruleOf N takes reads tells guards produce)
    occurrence ⟨taken, readIds, made⟩ []

/-- **The information of the canonical firing at a ground state** is the store of the firing
(`firingStore`), as equations of the calculus. -/
theorem information_groundFiring (occurrence : P.Occurrences (ruleOf N takes reads tells guards produce))
    (present : Finset TCalcSpec.OccId) (label : TCalcSpec.OccId → Closed groundFrame)
    (taken readIds made : List TCalcSpec.OccId) :
    (groundFiring occurrence taken readIds made).information (Frames.contextual tcalcSignature)
        (groundState present label) =
      observeStore (firingStore takes reads tells label taken readIds) := by
  simp only [RuleSyntax.Firing.information, RuleSyntax.Firing.matching, RuleSyntax.Firing.opened,
    RuleSyntax.Firing.row, groundFiring, RuleSyntax.Contextual.canonical, ruleOf, groundState,
    RuleInstance.map, Frames.applyStore, List.map_nil, observeStore, firingStore,
    List.map_append, List.map_zipWith, List.zipWith_map_left, List.map_map, Function.comp_def]
  rfl

end Canonical

/-! ## List facts -/

theorem exists_mem_zip_of_mem {α β : Type} {a : α} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length → a ∈ l → ∃ b, (a, b) ∈ l.zip l'
  | [], _, _, inside => by simp at inside
  | _ :: _, [], counted, _ => by simp at counted
  | x :: xs, y :: ys, counted, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨y, by simp⟩
      · obtain ⟨b, found⟩ := exists_mem_zip_of_mem (by simpa using counted) later
        exact ⟨b, List.mem_cons_of_mem _ found⟩

theorem exists_mem_zip_of_mem_right {α β : Type} {b : β} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length → b ∈ l' → ∃ a, (a, b) ∈ l.zip l'
  | _, [], _, inside => by simp at inside
  | [], _ :: _, counted, _ => by simp at counted
  | x :: xs, y :: ys, counted, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨x, by simp⟩
      · obtain ⟨a, found⟩ := exists_mem_zip_of_mem_right (by simpa using counted) later
        exact ⟨a, List.mem_cons_of_mem _ found⟩

/-- Pairing erased patterns with identifiers, then each identifier with a term, is pairing the
erased patterns with those terms. -/
theorem map_zip_erase {V : Type} {decl : V → MetaArity tcalcSignature}
    (key : V → TCalcSpec.VarKey) (g : TCalcSpec.OccId → Raw) :
    ∀ (ps : List (Term (signature tcalcSignature decl) [] ())) (os : List TCalcSpec.OccId),
      ((ps.map (erase key)).zip os).map (fun q => (q.1, g q.2)) =
        ps.zipWith (fun p o => (erase key p, g o)) os
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, o :: os => by
      simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons]
      rw [map_zip_erase key g ps os]

/-! ## A ground firing of the specification -/

/-- **A ground firing of the specification, read as the canonical firing of a rule of the
calculus.** The profile is the default one with no scope level. The state declares no unknown,
binds none and keeps no disequation; its atoms have distinct identifiers, all born, keep no schema,
and are labelled by the erasures of a ground state's labels. The firing makes no name, adds no
disequation, asks guards of the base kinds only, and asks for a most general solution; the
canonical firing's made identifiers are those the specification gives its made atoms, named or
automatic. Its takes, reads, told equations, equality guards and made atoms are the erasures of a
rule's terms under an injective key map, and every term is within the solver's steps. -/
structure GroundFiring (hst : HOState) (hf : HOFiring) (evalFuel : Nat)
    (N : Frame tcalcSignature) (keyN : N.Names → TCalcSpec.VarKey)
    (takes reads : List (Closed N)) (tells guards : List (Closed N × Closed N))
    (produce : List (Closed N)) (present : Finset TCalcSpec.OccId)
    (label : TCalcSpec.OccId → Closed groundFrame)
    (taken readIds made : List TCalcSpec.OccId) : Prop where
  noEta : hst.etaEnabled = false
  noPairEta : hst.pairEtaEnabled = false
  finite : hst.rationalEnabled = false
  noBubbles : hst.eqBubbles = []
  noNameLevels : hst.nameLevels = []
  noVars : hst.base.nvars = 0
  noBinds : hst.base.binds = []
  noApart : hst.base.apart = []
  distinct : (hst.base.occs.map (·.id)).Nodup
  presentIds : present = (hst.base.occs.map (·.id)).toFinset
  labels : ∀ o ∈ hst.base.occs, o.label = erase groundKey (label o.id)
  noSchema : ∀ o ∈ hst.base.occs, o.schemaLocals = 0
  born : ∀ o ∈ hst.base.occs, o.id ∈ hst.base.born
  labelSteps : ∀ o ∈ hst.base.occs, hoSize o.label ≤ evalFuel
  noFresh : hf.base.fresh = 0
  noFiringApart : hf.base.apart = []
  baseGuards : hf.hoChecks = []
  general : hf.general = true
  injective : Function.Injective keyN
  takes_eq : hf.base.takes = (takes.map (erase keyN)).zip taken
  takes_length : takes.length = taken.length
  reads_eq : hf.base.reads = (reads.map (erase keyN)).zip readIds
  reads_length : reads.length = readIds.length
  tells_eq : hf.base.tells = tells.map fun e => (erase keyN e.1, erase keyN e.2)
  checks_eq : hf.base.checks = guards.map fun g => .cEqual (erase keyN g.1) (erase keyN g.2)
  makes_labels : hf.base.makes.map (·.label) = produce.map (erase keyN)
  made_eq : made = (hoMakeOccs (hf.base.makes.filterMap (·.id)) hst.base hf.base.makes).2.1.reverse
  makes_schema : ∀ m ∈ hf.base.makes, m.schemaLocals = 0
  steps : ∀ t ∈ takes ++ reads ++ tells.map Prod.fst ++ tells.map Prod.snd ++ produce ++
    guards.map Prod.fst ++ guards.map Prod.snd, hoSize (erase keyN t) ≤ evalFuel

namespace GroundFiring

variable {hst : HOState} {hf : HOFiring} {evalFuel : Nat} {N : Frame tcalcSignature}
  {keyN : N.Names → TCalcSpec.VarKey} {takes reads produce : List (Closed N)}
  {tells guards : List (Closed N × Closed N)} {present : Finset TCalcSpec.OccId}
  {label : TCalcSpec.OccId → Closed groundFrame} {taken readIds made : List TCalcSpec.OccId}

/-- The key map of the extended frame of a ground firing. -/
abbrev keyOf (keyN : N.Names → TCalcSpec.VarKey) :
    (Contextual.extend tcalcSignature groundFrame N).Names → TCalcSpec.VarKey :=
  extendKey groundFrame N groundKey keyN

theorem keyOf_injective (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards
    produce present label taken readIds made) : Function.Injective (keyOf keyN) :=
  extendKey_injective (fun a => a.elim) ground.injective (fun a => a.elim)

/-- The atom an identifier names, where the state has one: its label is the erasure. -/
theorem find_label (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards produce
    present label taken readIds made) {id : TCalcSpec.OccId} {o : TCalcSpec.OccEntry}
    (found : hst.base.occs.find? (·.id == id) = some o) :
    o ∈ hst.base.occs ∧ o.id = id ∧ o.label = erase groundKey (label id) := by
  have inside := List.mem_of_find?_eq_some found
  have same : o.id = id := by simpa using List.find?_some found
  exact ⟨inside, same, by rw [ground.labels o inside, same]⟩

/-- Pairing patterns with the labels of the atoms the solver finds, where each is found. -/
theorem filterMap_find (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards
    produce present label taken readIds made) :
    ∀ (xs : List (Raw × TCalcSpec.OccId)),
      (∀ q ∈ xs, (hst.base.occs.find? (·.id == q.2)).isSome) →
      xs.filterMap (fun q => (hst.base.occs.find? (·.id == q.2)).map fun o => (q.1, o.label)) =
        xs.map fun q => (q.1, erase groundKey (label q.2))
  | [], _ => rfl
  | q :: xs, found => by
      obtain ⟨o, findO⟩ := Option.isSome_iff_exists.mp (found q List.mem_cons_self)
      have rest := filterMap_find ground xs (fun q' inside => found q' (List.mem_cons_of_mem _ inside))
      rw [List.filterMap_cons, findO, Option.map_some, List.map_cons, rest,
        (find_label ground findO).2.2]

/-- **The specification's equations of a ground firing are the erased information of its
canonical firing**: each take and read with the label of the atom it uses, then the tells. -/
theorem store_eq (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards produce
    present label taken readIds made) {s : HOSolved} (record : SolvedRecord hst hf s) :
    s.usePairs ++ s.otells =
      eraseStore (keyOf keyN) (firingStore takes reads tells label taken readIds) := by
  rw [eraseStore_firingStore, record.uses, record.tells, ground.tells_eq,
    filterMap_find ground _ record.found, List.map_append, ground.takes_eq, ground.reads_eq,
    map_zip_erase keyN (fun o => erase groundKey (label o)),
    map_zip_erase keyN (fun o => erase groundKey (label o))]

/-- Writing out an erasure under no value leaves it as it is. -/
theorem hoWrite_none_erase {V : Type} {decl : V → MetaArity tcalcSignature}
    (key : V → TCalcSpec.VarKey) {s : Unit} (t : Term (signature tcalcSignature decl) [] s)
    {n : Nat} (size : hoSize (erase key t) ≤ n) :
    hoWrite false n (fun _ => none) (erase key t) = erase key t := by
  rw [hoWrite_sw_on_keys (fun _ _ _ none => by cases none) size (erase_normal key t)
    (erase_noText key t) (fun p _ => Or.inr ⟨p.1, rfl⟩)]
  exact hoSW_empty_erase key t

/-- **The firing's equations, with the state's bindings written in, are the firing's own**: the
state binds nothing. -/
theorem equations_eq (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards produce
    present label taken readIds made) {s : HOSolved} (record : SolvedRecord hst hf s)
    (sizes : ∀ e ∈ firingStore takes reads tells label taken readIds,
      hoSize (erase (keyOf keyN) e.1) ≤ evalFuel ∧ hoSize (erase (keyOf keyN) e.2) ≤ evalFuel) :
    hoFiringEquations evalFuel hst s =
      eraseStore (keyOf keyN) (firingStore takes reads tells label taken readIds) := by
  unfold hoFiringEquations
  rw [ground.noBinds, List.map_nil, hoSolutionOfBinds_nil, store_eq ground record]
  unfold eraseStore
  rw [List.map_map]
  apply List.map_congr_left
  intro e inside
  simp only [Function.comp_apply]
  rw [hoWrite_none_erase _ e.1 (sizes e inside).1, hoWrite_none_erase _ e.2 (sizes e inside).2]

/-- **Each identifier a ground firing selects names an atom of the store**, whose label is the
erasure of the state's label. -/
theorem selected_found (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards
    produce present label taken readIds made) {s : HOSolved} (record : SolvedRecord hst hf s)
    {o : TCalcSpec.OccId} (selected : o ∈ taken ∨ o ∈ readIds) :
    ∃ entry ∈ hst.base.occs, entry.id = o ∧ entry.label = erase groundKey (label o) := by
  have use : ∃ q ∈ hf.base.takes ++ hf.base.reads, q.2 = o := by
    rcases selected with inTaken | inRead
    · obtain ⟨p, zipped⟩ := exists_mem_zip_of_mem_right ground.takes_length inTaken
      refine ⟨(erase keyN p, o), List.mem_append_left _ ?_, rfl⟩
      rw [ground.takes_eq, List.zip_map_left]
      exact List.mem_map.mpr ⟨(p, o), zipped, rfl⟩
    · obtain ⟨p, zipped⟩ := exists_mem_zip_of_mem_right ground.reads_length inRead
      refine ⟨(erase keyN p, o), List.mem_append_right _ ?_, rfl⟩
      rw [ground.reads_eq, List.zip_map_left]
      exact List.mem_map.mpr ⟨(p, o), zipped, rfl⟩
  obtain ⟨q, qIn, rfl⟩ := use
  obtain ⟨entry, findEntry⟩ := Option.isSome_iff_exists.mp (record.found q qIn)
  obtain ⟨inside, same, labelled⟩ := find_label ground findEntry
  exact ⟨entry, inside, same, labelled⟩

/-- **The terms of a ground firing's store are within the solver's steps.** -/
theorem store_steps (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards produce
    present label taken readIds made) {s : HOSolved} (record : SolvedRecord hst hf s) :
    ∀ e ∈ firingStore takes reads tells label taken readIds,
      hoSize (erase (keyOf keyN) e.1) ≤ evalFuel ∧ hoSize (erase (keyOf keyN) e.2) ≤ evalFuel := by
  have opened : ∀ p, p ∈ takes ++ reads ++ tells.map Prod.fst ++ tells.map Prod.snd →
      hoSize (erase (keyOf keyN)
        (instantiate (Contextual.canonicalOpening tcalcSignature groundFrame N) p)) ≤ evalFuel := by
    intro p inside
    rw [erase_canonicalOpening]
    exact ground.steps p (by simp only [List.mem_append] at inside ⊢; tauto)
  have weakened : ∀ o, o ∈ taken ∨ o ∈ readIds →
      hoSize (erase (keyOf keyN)
        (instantiate (Contextual.weakenNames tcalcSignature groundFrame N) (label o))) ≤ evalFuel := by
    intro o selected
    rw [erase_weakenNames]
    obtain ⟨entry, inside, -, labelled⟩ := selected_found ground record selected
    rw [← labelled]
    exact ground.labelSteps entry inside
  intro e inside
  unfold firingStore at inside
  rcases List.mem_append.mp inside with front | told
  · rcases List.mem_append.mp front with taking | reading
    · rw [← List.map_uncurry_zip_eq_zipWith] at taking
      obtain ⟨⟨p, o⟩, zipped, rfl⟩ := List.mem_map.mp taking
      exact ⟨opened p (by simp [(List.of_mem_zip zipped).1]),
        weakened o (Or.inl (List.of_mem_zip zipped).2)⟩
    · rw [← List.map_uncurry_zip_eq_zipWith] at reading
      obtain ⟨⟨p, o⟩, zipped, rfl⟩ := List.mem_map.mp reading
      exact ⟨opened p (by simp [(List.of_mem_zip zipped).1]),
        weakened o (Or.inr (List.of_mem_zip zipped).2)⟩
  · obtain ⟨e₀, e₀In, rfl⟩ := List.mem_map.mp told
    exact ⟨opened e₀.1 (by simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨e₀, e₀In, rfl⟩)),
      opened e₀.2 (by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨e₀, e₀In, rfl⟩)⟩

/-- **The unknowns of a made atom or a guard, opened, are unknowns the firing mentions outside its
equations** (`hoFiringOtherKeys`). -/
theorem otherKeys_of_opened (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards
    produce present label taken readIds made) {s : HOSolved} (record : SolvedRecord hst hf s)
    {t : Closed N} (inside : t ∈ produce ++ guards.map Prod.fst ++ guards.map Prod.snd) :
    ∀ v ∈ support (instantiate (Contextual.canonicalOpening tcalcSignature groundFrame N) t),
      keyOf keyN v ∈ hoFiringOtherKeys s := by
  intro v occurs
  have keyed : keyOf keyN v ∈ hoKeys (erase keyN t) [] := by
    rw [← erase_canonicalOpening (F := groundFrame) (keyF := groundKey)]
    exact (mem_hoKeys_erase (keyOf keyN) _ _).mpr ⟨v, occurs, rfl⟩
  unfold hoFiringOtherKeys
  rw [mem_hoKeysList]
  refine Or.inl ⟨erase keyN t, ?_, keyed⟩
  rw [record.makes, record.apart, record.checks, ground.noFiringApart, ground.makes_labels,
    ground.checks_eq]
  have guardTerm : ∀ g ∈ guards, ∀ x ∈ [g.1, g.2],
      erase keyN x ∈ ((guards.map fun g => TCalcSpec.Check.cEqual (erase keyN g.1) (erase keyN g.2)).map
        TCalcSpec.HigherOrder.HOCheck.base).flatMap hoCheckTerms := by
    intro g gIn x xIn
    refine List.mem_flatMap.mpr ⟨.base (.cEqual (erase keyN g.1) (erase keyN g.2)),
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨g, gIn, rfl⟩, rfl⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at xIn
    rcases xIn with rfl | rfl <;> simp [hoCheckTerms]
  rcases List.mem_append.mp inside with front | second
  · rcases List.mem_append.mp front with produced | first
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem produced)))
    · obtain ⟨g, gIn, rfl⟩ := List.mem_map.mp first
      exact List.mem_append_right _ (guardTerm g gIn _ (by simp))
  · obtain ⟨g, gIn, rfl⟩ := List.mem_map.mp second
    exact List.mem_append_right _ (guardTerm g gIn _ (by simp))

/-- A firing that makes no name gives no name a level. -/
theorem initNameLevelsOf_noFresh (b : Nat) (flv : List Nat) (base : List (Nat × Nat)) :
    initNameLevelsOf b 0 flv base = base := by
  unfold initNameLevelsOf
  generalize flv.zipIdx = l
  induction l generalizing base with
  | nil => rfl
  | cons x l ih =>
      obtain ⟨level, j⟩ := x
      simp only [List.foldl_cons, Nat.not_lt_zero, ↓reduceIte]
      exact ih base

/-- No generative name of a firing that makes no name, at a state with no name levels, has a
scope level. -/
theorem unleveled (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards produce
    present label taken readIds made) {s : HOSolved} (record : SolvedRecord hst hf s) (m : Nat) :
    (hoFiringScope hst s).name m = 0 := by
  show assocLevel m s.initNameLvls = 0
  rw [record.initNameLvls, ground.noFresh, initNameLevelsOf_noFresh, ground.noNameLevels]
  rfl

end GroundFiring

/-- **A ground label, instantiated along any assignment, erases as it is**: it mentions no
metavariable. -/
theorem erase_instantiate_ground {W : Type} {target : W → MetaArity tcalcSignature}
    (keyTarget : W → TCalcSpec.VarKey) (σ : Assignment groundFrame.arity target)
    (g : Closed groundFrame) :
    erase keyTarget (instantiate σ g) = erase groundKey g ∧ ∀ v ∈ support (instantiate σ g), False :=
  ⟨erase_instantiate_generators groundKey keyTarget σ (fun v => v.elim) g,
    bounded_instantiate (fun _ => False) σ g (fun v => v.elim)⟩

theorem hoBuildResult_madeIds (hst : HOState) (hf : HOFiring) (s : HOSolved) (w : HOWritten) :
    (hoBuildResult hst hf s w).madeIds = (hoMakeOccs s.explicitIds0 hst.base w.makes).2.1.reverse := by
  unfold hoBuildResult
  rfl

theorem hoBuildResult_occs (hst : HOState) (hf : HOFiring) (s : HOSolved) (w : HOWritten) :
    (hoBuildResult hst hf s w).nextState.base.occs =
      hst.base.occs.filter (fun o => !s.takeIds.contains o.id) ++
        (hoMakeOccs s.explicitIds0 hst.base w.makes).1.reverse := by
  unfold hoBuildResult
  rfl

/-- **T3, sound, on ground stores.** Let the reference specification admit a ground firing
(`GroundFiring`). Then the canonical firing of its rule is admitted by the contextual step, and the
specification's next store is the step's result written out along a principal answer `σc` of the
firing's information: the made identifiers are the firing's, the identifiers of the next store are
those the result keeps present, each atom of the next store is the erasure, under a key map
`keyAns`, of the result's atom at its identifier instantiated along `σc`, and that erasure is one to
one on the written-out atoms. -/
theorem ground_firing_sound {hst : HOState} {hf : HOFiring} {evalFuel : Nat}
    {N : Frame tcalcSignature} {keyN : N.Names → TCalcSpec.VarKey}
    {takes reads produce : List (Closed N)} {tells guards : List (Closed N × Closed N)}
    {present : Finset TCalcSpec.OccId} {label : TCalcSpec.OccId → Closed groundFrame}
    {taken readIds made : List TCalcSpec.OccId}
    {P : RuleSyntax.Program (RuleSyntax.Contextual.Terms tcalcSignature)}
    (occurrence : P.Occurrences (ruleOf N takes reads tells guards produce))
    (ground : GroundFiring hst hf evalFuel N keyN takes reads tells guards produce present label
      taken readIds made)
    {wantLocals : Bool} {res : HOStepResult}
    (admitted : hoStepDecideFuel evalFuel true wantLocals hst hf = .admitted res) :
    (RuleSyntax.step (Frames.contextual tcalcSignature) TCalcSpec.OccId
        (RuleSyntax.Contextual.declarations tcalcSignature) P).Admits
        (s := groundState present label) (groundFiring occurrence taken readIds made) ∧
      ∃ (σc : Assignment (Contextual.extend tcalcSignature groundFrame N).arity
          (Contextual.extend tcalcSignature groundFrame N).arity)
        (keyAns : (Contextual.extend tcalcSignature groundFrame N).Names → TCalcSpec.VarKey),
        (Frames.contextual tcalcSignature).Principal
          ((groundFiring occurrence taken readIds made).information
            (Frames.contextual tcalcSignature) (groundState present label)) σc ∧
        res.madeIds = made ∧
        (res.nextState.base.occs.map (·.id)).toFinset =
          ((groundFiring occurrence taken readIds made).result (Frames.contextual tcalcSignature)
            (groundState present label)).present ∧
        (∀ e ∈ res.nextState.base.occs, e.label = eraseObservation keyAns
          (instantiateObservation σc (((groundFiring occurrence taken readIds made).result
            (Frames.contextual tcalcSignature) (groundState present label)).label e.id))) ∧
        ∀ o ∈ ((groundFiring occurrence taken readIds made).result
            (Frames.contextual tcalcSignature) (groundState present label)).present,
          ∀ o' ∈ ((groundFiring occurrence taken readIds made).result
            (Frames.contextual tcalcSignature) (groundState present label)).present,
          eraseObservation keyAns (instantiateObservation σc
              (((groundFiring occurrence taken readIds made).result
                (Frames.contextual tcalcSignature) (groundState present label)).label o)) =
            eraseObservation keyAns (instantiateObservation σc
              (((groundFiring occurrence taken readIds made).result
                (Frames.contextual tcalcSignature) (groundState present label)).label o')) →
          instantiateObservation σc (((groundFiring occurrence taken readIds made).result
              (Frames.contextual tcalcSignature) (groundState present label)).label o) =
            instantiateObservation σc (((groundFiring occurrence taken readIds made).result
              (Frames.contextual tcalcSignature) (groundState present label)).label o') := by
  classical
  -- the specification's run: solved, checked, most general, and its record
  obtain ⟨sol, solved, committed⟩ := TCalcSpec.Theory.hoFire_solved admitted
  obtain ⟨checked, generalOf, built⟩ :=
    TCalcSpec.Theory.hoStepCommit_checked ground.finite ground.noBubbles committed
  have laws := TCalcSpec.Theory.hoChecked_laws checked
  have record := hoStepSolveFuel_record ground.noFresh ground.baseGuards ground.noSchema solved
  set w := hoWriteFinite evalFuel wantLocals hst hf sol with wDef
  set σ := hoSolutionOf evalFuel hst sol w with σDef
  set store := firingStore takes reads tells label taken readIds with storeDef
  set opening := Contextual.canonicalOpening tcalcSignature groundFrame N
  have injective := ground.keyOf_injective
  have sizes := ground.store_steps record
  -- the check's general verdict, on the firing's store: most general on the equations' unknowns,
  -- and renaming apart outside them
  have verdict := generalOf ground.general
  unfold hoGeneralChecked at verdict
  simp only [Bool.and_eq_true] at verdict
  have generalOK : hoGeneralOK (hoFiringScope hst sol) hoNoSolutionFuel
      (eraseStore (GroundFiring.keyOf keyN) store)
      (hoEquationKeys (eraseStore (GroundFiring.keyOf keyN) store)) σ = true := by
    have genOK := verdict.2.2
    rwa [ground.equations_eq record sizes] at genOK
  have eqKeys : hoFiringEqKeys hst sol = hoEquationKeys (eraseStore (GroundFiring.keyOf keyN) store) := by
    unfold hoFiringEqKeys
    rw [ground.noBinds, List.map_nil, List.append_nil, ground.store_eq record]
  have apartFacts := apartOutside_facts verdict.1.1.1.1.1.2
  rw [eqKeys] at apartFacts
  obtain ⟨stuckApart, apartInjective⟩ := apartFacts
  -- the firing's unknowns outside its equations
  let outside : (Contextual.extend tcalcSignature groundFrame N).Names → Prop := fun v =>
    ¬ Equational (GroundFiring.keyOf keyN) store v ∧
      GroundFiring.keyOf keyN v ∈ hoFiringOtherKeys sol
  have outsideStuck : ∀ u, outside u → ¬ Equational (GroundFiring.keyOf keyN) store u ∧
      hoValue σ (GroundFiring.keyOf keyN u) =
        hoTermOfKey (answerKey σ (GroundFiring.keyOf keyN) u) := by
    intro u isOutside
    obtain ⟨j, stuck, -⟩ := stuckApart _ isOutside.2 isOutside.1
    exact ⟨isOutside.1, by rw [answerKey_of_stuck stuck]; exact stuck⟩
  have outsideApart : ∀ u, outside u → ∀ v, Equational (GroundFiring.keyOf keyN) store v →
      answerKey σ (GroundFiring.keyOf keyN) u ∉ hoKeys (hoValue σ (GroundFiring.keyOf keyN v)) [] := by
    intro u isOutside v isEquational
    obtain ⟨j, stuck, unused⟩ := stuckApart _ isOutside.2 isOutside.1
    rw [answerKey_of_stuck stuck]
    exact unused _ isEquational
  have outsideInjective : ∀ u u', outside u → outside u' →
      answerKey σ (GroundFiring.keyOf keyN) u = answerKey σ (GroundFiring.keyOf keyN) u' → u = u' := by
    intro u u' isOutside isOutside' keys
    obtain ⟨j, stuck, -⟩ := stuckApart _ isOutside.2 isOutside.1
    obtain ⟨j', stuck', -⟩ := stuckApart _ isOutside'.2 isOutside'.1
    rw [answerKey_of_stuck stuck, answerKey_of_stuck stuck'] at keys
    subst keys
    apply injective
    exact apartInjective _ isOutside.2 _ isOutside'.2 isOutside.1 isOutside'.1
      (by rw [stuck, stuck']) (by rw [stuck, keyOf_termOfKey]; rfl)
  -- the store's equations hold as the check writes them out
  have solves : ∀ e ∈ store, hoWrite false evalFuel σ (erase (GroundFiring.keyOf keyN) e.1) =
      hoWrite false evalFuel σ (erase (GroundFiring.keyOf keyN) e.2) := by
    intro e inside
    have pairIn : (erase (GroundFiring.keyOf keyN) e.1, erase (GroundFiring.keyOf keyN) e.2) ∈
        sol.usePairs ++ sol.otells := by
      rw [ground.store_eq record]
      exact List.mem_map.mpr ⟨e, inside, rfl⟩
    rcases List.mem_append.mp pairIn with use | tell
    · have same := TCalcSpec.Theory.hoEqv_eq ground.noEta ground.noPairEta (laws.uses_hold _ use)
      rwa [ground.noPairEta] at same
    · have same := TCalcSpec.Theory.hoEqv_eq ground.noEta ground.noPairEta (laws.tells_hold _ tell)
      rwa [ground.noPairEta] at same
  -- the check's solution, read as the principal answer
  obtain ⟨σc, free, principal, -, writes, freeInjective⟩ :=
    checked_reading injective store generalOK (ground.unleveled record) sizes solves outside
      outsideStuck outsideApart outsideInjective
  set keyAns := answerKey σ (GroundFiring.keyOf keyN)
  have principal' : (Frames.contextual tcalcSignature).Principal
      ((groundFiring occurrence taken readIds made).information
        (Frames.contextual tcalcSignature) (groundState present label)) σc := by
    rw [information_groundFiring]
    exact principal
  -- a made atom and a guard term, opened, are written out as their instances along `σc`
  have writesOpened : ∀ t ∈ produce ++ guards.map Prod.fst ++ guards.map Prod.snd,
      hoWrite false evalFuel σ (erase keyN t) = erase keyAns (instantiate σc (instantiate opening t)) ∧
        Bounded free (instantiate σc (instantiate opening t)) := by
    intro t inside
    rw [← erase_canonicalOpening (F := groundFrame) (keyF := groundKey) (keyN := keyN) t]
    refine writes _ (fun v occurs => ?_) ?_
    · by_cases isEquational : Equational (GroundFiring.keyOf keyN) store v
      · exact Or.inl isEquational
      · exact Or.inr ⟨isEquational, ground.otherKeys_of_opened record inside v occurs⟩
    · rw [erase_canonicalOpening]
      exact ground.steps t (by simp only [List.mem_append] at inside ⊢; tauto)
  -- identifiers
  have takenIds : hf.base.takes.map Prod.snd = taken := by
    rw [ground.takes_eq]
    exact List.map_snd_zip (by rw [List.length_map, ground.takes_length])
  have readIdsOf : hf.base.reads.map Prod.snd = readIds := by
    rw [ground.reads_eq]
    exact List.map_snd_zip (by rw [List.length_map, ground.reads_length])
  have presentOf : ∀ o, o ∈ taken ∨ o ∈ readIds → o ∈ present := by
    intro o selected
    obtain ⟨entry, inside, same, -⟩ := ground.selected_found record selected
    rw [ground.presentIds, List.mem_toFinset]
    exact List.mem_map.mpr ⟨entry, inside, same⟩
  -- the identifiers the specification gives the made atoms: distinct, never born
  have madeFresh := hoMakeOccs_ids_fresh (hf.base.makes.filterMap (·.id)) hst.base hf.base.makes
    ([], [], hst.base.nextId, hst.base.born) (hf.base.makes.filterMap (·.id)) rfl
    (nodup_of_hasDupNat record.explicitDistinct) (fun _ inside => inside)
    (nodup_of_hasDupNat record.explicitDistinct) record.explicitUnborn (fun _ inside => inside)
    List.nodup_nil (fun _ inside => absurd inside List.not_mem_nil)
  have madeUnborn : ∀ o ∈ made, o ∉ present := by
    intro o inMade inPresent
    rw [ground.presentIds, List.mem_toFinset] at inPresent
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp inPresent
    rw [ground.made_eq, List.mem_reverse] at inMade
    exact madeFresh.2 entry.id inMade (ground.born entry inside)
  have madeCount := (hoMakeOccs_entries (hf.base.makes.filterMap (·.id)) hf.base.makes
    ([], [], hst.base.nextId, hst.base.born) rfl).2
  have lengthMade : produce.length = made.length := by
    have labels := congrArg List.length ground.makes_labels
    simp only [List.length_map] at labels
    rw [ground.made_eq, List.length_reverse, hoMakeOccs, madeCount]
    simp only [List.length_nil, Nat.zero_add]
    exact labels.symm
  have shapes : (groundFiring occurrence taken readIds made).Shapes
      (Frames.contextual tcalcSignature) (groundState present label) := by
    refine ⟨RuleSyntax.Contextual.canonical_fresh _ _ occurrence _ _, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · have distinct := nodup_of_hasDupNat record.takesDistinct
      rwa [takenIds] at distinct
    · rw [ground.made_eq]
      exact List.nodup_reverse.mpr madeFresh.1
    · show (takes.map observe).length = taken.length
      rw [List.length_map, ground.takes_length]
    · show (reads.map observe).length = readIds.length
      rw [List.length_map, ground.reads_length]
    · show (produce.map observe).length = made.length
      rw [List.length_map, lengthMade]
  -- the made atoms of the specification's next store
  have sameIds : (hoMakeOccs sol.explicitIds0 hst.base w.makes).2 =
      (hoMakeOccs (hf.base.makes.filterMap (·.id)) hst.base hf.base.makes).2 := by
    rw [record.explicitIds]
    exact hoMakeOccs_ids_congr _ w.makes hf.base.makes _
      (by rw [hoWriteFinite_makes_ids, record.makes])
  have reported : (hoMakeOccs sol.explicitIds0 hst.base w.makes).2.1.reverse = made := by
    rw [sameIds, ground.made_eq]
  have madeOccIds : (hoMakeOccs sol.explicitIds0 hst.base w.makes).1.reverse.map (·.id) = made := by
    rw [List.map_reverse, ← reported, hoMakeOccs,
      (hoMakeOccs_entries _ w.makes ([], [], hst.base.nextId, hst.base.born) rfl).1]
  have madeOccLabels : (hoMakeOccs sol.explicitIds0 hst.base w.makes).1.reverse.map (·.label) =
      produce.map fun p => hoWrite false evalFuel σ (erase keyN p) := by
    rw [TCalcSpec.Theory.hoMakeOccs_labels, laws.made, record.makes]
    have instances : hf.base.makes.map (hoMakeInstance evalFuel hst σ) =
        (hf.base.makes.map (·.label)).map (hoWrite false evalFuel σ) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro m inside
      simp only [hoMakeInstance, Function.comp_apply, ground.makes_schema m inside,
        Nat.lt_irrefl, ↓reduceIte, ground.noPairEta]
    rw [instances, ground.makes_labels, List.map_map]
    rfl
  -- the result's atoms, written out along `σc`
  set result := (groundFiring occurrence taken readIds made).result
    (Frames.contextual tcalcSignature) (groundState present label) with resultDef
  have madeLabel : ∀ o p, (o, p) ∈ made.zip produce →
      result.label o = observe (instantiate opening p) := by
    intro o p zipped
    apply RuleSyntax.Firing.result_label_made (s := groundState present label) _ shapes
    show (o, _) ∈ made.zip ((produce.map observe).map (instantiateObservation opening))
    rw [List.map_map, List.zip_map_right]
    exact List.mem_map.mpr ⟨(o, p), zipped, rfl⟩
  have keptLabel : ∀ o, o ∉ made →
      result.label o = observe (instantiate (Contextual.weakenNames tcalcSignature groundFrame N)
        (label o)) := fun o absent =>
    RuleSyntax.Firing.result_label_other (s := groundState present label) _ absent
  have settledKept : ∀ o, instantiate σc (instantiate (Contextual.weakenNames tcalcSignature
        groundFrame N) (label o)) =
      instantiate (fun v => instantiate σc (Contextual.weakenNames tcalcSignature groundFrame N v))
        (label o) := fun o => instantiate_comp _ _ _
  have settledForm : ∀ o ∈ result.present, ∃ t : Closed (Contextual.extend tcalcSignature groundFrame N),
      instantiateObservation σc (result.label o) = observe t ∧ ∀ v ∈ support t, free v := by
    intro o _
    by_cases inMade : o ∈ made
    · obtain ⟨p, zipped⟩ := exists_mem_zip_of_mem lengthMade.symm inMade
      refine ⟨instantiate σc (instantiate opening p), by rw [madeLabel o p zipped]; rfl, ?_⟩
      exact (writesOpened p (List.mem_append_left _ (List.mem_append_left _
        (List.of_mem_zip zipped).2))).2
    · refine ⟨instantiate σc (instantiate (Contextual.weakenNames tcalcSignature groundFrame N)
        (label o)), by rw [keptLabel o inMade]; rfl, ?_⟩
      intro v occurs
      rw [settledKept] at occurs
      exact ((erase_instantiate_ground keyAns _ (label o)).2 v occurs).elim
  refine ⟨(RuleSyntax.admits_iff _).mpr ⟨shapes.1, shapes.2, ?_, principal'.solvable, ?_, ?_⟩,
    σc, keyAns, principal', ?_, ?_, ?_, ?_⟩
  · -- the occurrences: takes and reads present, takes not read, made identifiers fresh
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro o inside
      exact presentOf o (Or.inl (List.mem_toFinset.mp inside))
    · intro o inside
      exact presentOf o (Or.inr (List.mem_toFinset.mp inside))
    · refine Finset.disjoint_left.mpr fun o inTaken inRead => ?_
      obtain ⟨q, qIn, rfl⟩ : ∃ q ∈ hf.base.reads, q.2 = o := by
        rw [← readIdsOf] at inRead
        obtain ⟨q, qIn, same⟩ := List.mem_map.mp (List.mem_toFinset.mp inRead)
        exact ⟨q, qIn, same⟩
      exact record.readsApart q qIn (by rw [takenIds]; exact List.mem_toFinset.mp inTaken)
    · exact Finset.disjoint_left.mpr fun o inMade inPresent =>
        madeUnborn o (List.mem_toFinset.mp inMade) inPresent
    · intro read inside
      simp [Selection.commit] at inside
  · -- the guards, at every solution of the information
    intro c inside
    obtain ⟨c₀, c₀In, rfl⟩ := List.mem_map.mp inside
    obtain ⟨g, gIn, rfl⟩ := List.mem_map.mp c₀In
    have asked : TCalcSpec.HigherOrder.HOCheck.base
        (.cEqual (erase keyN g.1) (erase keyN g.2)) ∈ sol.ochecks := by
      rw [record.checks, ground.checks_eq, List.map_map]
      exact List.mem_map.mpr ⟨g, gIn, rfl⟩
    have holds := laws.guards_hold _ asked
    simp only [hoGuardHolds] at holds
    have same := TCalcSpec.Theory.hoEqv_eq ground.noEta ground.noPairEta holds
    rw [ground.noPairEta] at same
    obtain ⟨writtenA, boundedA⟩ :=
      writesOpened g.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem gIn)))
    obtain ⟨writtenB, boundedB⟩ :=
      writesOpened g.2 (List.mem_append_right _ (List.mem_map_of_mem gIn))
    rw [writtenA, writtenB] at same
    have atAnswer : instantiate σc (instantiate opening g.1) =
        instantiate σc (instantiate opening g.2) :=
      erase_injective_on keyAns _ _
        (fun m inM m' inM' keys => freeInjective m m' (boundedA m inM) (boundedB m' inM') keys) same
    have models : (Frames.contextual tcalcSignature).Models σc
        [(observe (instantiate opening g.1), observe (instantiate opening g.2))] := by
      intro e member
      rw [List.mem_singleton] at member
      subst member
      show observe (instantiate σc (instantiate opening g.1)) =
        observe (instantiate σc (instantiate opening g.2))
      rw [atAnswer]
    exact ((principal'.entails_models_iff _).mpr models).mono
      (fun b f' solved' => solved' _ (List.mem_singleton_self _))
  · -- no collect pattern
    intro q inside
    exact absurd inside List.not_mem_nil
  · -- the made identifiers
    rw [built, hoBuildResult_madeIds]
    exact reported
  · -- the identifiers of the next store are those the result keeps present
    rw [built, hoBuildResult_occs, List.map_append, madeOccIds, record.takeIds, takenIds]
    ext o
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map,
      List.mem_filter, Bool.not_eq_true', RuleSyntax.Firing.result,
      MeTTaCalculus.OccurrenceCommits.mem_fire, groundState, ground.presentIds, Selection.commit]
    have containsFalse : ∀ x, taken.contains x = false ↔ x ∉ taken := fun x => by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
    show _ ↔ (∃ a ∈ hst.base.occs, a.id = o) ∧ o ∉ taken ∨ o ∈ made
    constructor
    · rintro (⟨a, ⟨inside, notTaken⟩, rfl⟩ | inMade)
      · exact Or.inl ⟨⟨a, inside, rfl⟩, (containsFalse a.id).mp notTaken⟩
      · exact Or.inr inMade
    · rintro (⟨⟨a, inside, rfl⟩, notTaken⟩ | inMade)
      · exact Or.inl ⟨a, ⟨inside, (containsFalse a.id).mpr notTaken⟩, rfl⟩
      · exact Or.inr inMade
  · -- each atom of the next store is the erasure of the result's atom written out along `σc`
    intro e inside
    rw [built, hoBuildResult_occs] at inside
    rcases List.mem_append.mp inside with kept | madeOcc
    · obtain ⟨inOccs, -⟩ := List.mem_filter.mp kept
      have notMade : e.id ∉ made := fun inMade => madeUnborn e.id inMade
        (by rw [ground.presentIds, List.mem_toFinset]; exact List.mem_map_of_mem inOccs)
      rw [keptLabel e.id notMade]
      show e.label = erase keyAns (instantiate σc (instantiate
        (Contextual.weakenNames tcalcSignature groundFrame N) (label e.id)))
      rw [settledKept, (erase_instantiate_ground keyAns _ (label e.id)).1]
      exact ground.labels e inOccs
    · have pair : (e.id, e.label) ∈ made.zip
          (produce.map fun p => hoWrite false evalFuel σ (erase keyN p)) := by
        rw [← madeOccIds, ← madeOccLabels, List.zip_map']
        exact List.mem_map.mpr ⟨e, madeOcc, rfl⟩
      rw [List.zip_map_right] at pair
      obtain ⟨⟨o, p⟩, zipped, same⟩ := List.mem_map.mp pair
      simp only [Prod.map, id, Prod.mk.injEq] at same
      obtain ⟨rfl, written⟩ := same
      rw [madeLabel _ p zipped, ← written]
      exact (writesOpened p (List.mem_append_left _ (List.mem_append_left _
        (List.of_mem_zip zipped).2))).1
  · -- the erasure is one to one on the written-out atoms
    intro o oIn o' o'In same
    obtain ⟨t, settled, bounded⟩ := settledForm o oIn
    obtain ⟨t', settled', bounded'⟩ := settledForm o' o'In
    rw [settled, settled'] at same ⊢
    rw [eraseObservation_observe, eraseObservation_observe] at same
    rw [erase_injective_on keyAns t t'
      (fun m inM m' inM' keys => freeInjective m m' (bounded m inM) (bounded' m' inM') keys) same]

#print axioms information_groundFiring
#print axioms GroundFiring.store_eq
#print axioms GroundFiring.equations_eq
#print axioms GroundFiring.otherKeys_of_opened
#print axioms ground_firing_sound

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
