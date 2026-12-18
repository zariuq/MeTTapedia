module

public import Mettapedia.Machines.TIsa.Derivation.ContextualLowering
public import Mettapedia.Machines.TIsa.Derivation.StepAdequacy
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual

/-!
# The step at declaration frames on ground stores, and the derived machine

A rule at declaration frames (`NamedRule`) declares its metavariables, named in a type `Name`, with
their arities; its terms are observations at that frame. A ground store holds ground observations,
and a store is a state of the step at declaration frames (`declState`): at a frame, no knowledge, its
identities present, each labelled by its ground observation. A step of the program at declaration
frames (`DeclStep`) is a firing of `RuleSyntax.step (Frames.contextual S) ℕ (Contextual.declarations S)`,
with any extension and any fresh opening, that is admitted and whose result reads as the next ground
store through every solution of its knowledge, into every frame (`DeclReadsAs`).

The derived machine runs the translated program (`NamedRule.translate`: every term as a term of the
checked fragment of `ContextualSemantics`) on the lowered store (`lowerStore`).

**Scope.** The rules covered are those of the checked fragment (`NamedRule.Checked`, decided by
`checkedB`): every term, premise or not, lowers to a pattern passing the input check, so every
metavariable is applied to distinct bound variables, as many as its parameters. They are range
restricted at declaration frames (`NamedRule.Ranged`): every metavariable of a term that is not a
premise occurs in a premise.

* **Soundness** (`admits_of_firing`): every firing the evaluator finds is admitted at declaration
  frames with the canonical opening (each metavariable opened as its own new declaration of the
  extended frame); its result reads as the ground store whose lowering the evaluator publishes; and
  every solution of its information sends each new declaration of a premise's metavariable to the
  ground body whose tree the match binds.
* **Completeness** (`firing_of_admits`): every admitted firing at declaration frames, with any
  extension and any fresh opening, is a firing of the evaluator with the same rule, taken and read
  occurrences and seen sets; its result reads as the ground store whose lowering is published.
* **The exact correspondence** (`declStep_iff`): `DeclStep P F s s'` holds exactly when the step
  theory of the derived machine steps from the lowered store to the lowered store, for the
  translated program; range restriction transfers (`ranged_translate`).

The proofs run through the information of a firing at a ground state (`models_information`), the
checks and collect patterns at ground values (`checkHolds_iff`, `matchesAt_eq`), readback and
uniqueness of solutions (`ContextualLowering`), and the reading of results (`declReadsAs_result`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.DeclarationFrames

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax (Program Firing)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings (TreePat TreePatFields)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
  (Pattern occurrences mem_occurrences)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources (Subst)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Interface (Frames)
open Interface.Frames (Frame)
open ContextualLowering
open ContextualSemantics (Fragment Closed action matcher semantics)

variable {S : Signature} {Name : Type}

/-! ## Rules at declaration frames -/

/-- **A rule at declaration frames whose metavariables are named in `Name`**: their arities, and the
rule's terms, observations at that frame. -/
structure NamedRule (S : Signature) (Name : Type) where
  arity : Name → MetaArity S
  body : RuleInstance (Observation S arity)
  collect : List (Observation S arity)

namespace NamedRule

/-- The frame a rule declares. -/
abbrev locals (d : NamedRule S Name) : Frame S := ⟨Name, d.arity⟩

/-- The rule of the step at declaration frames. -/
def rule (d : NamedRule S Name) : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S) := ⟨d.locals, d.body, d.collect⟩

/-- The premises of a rule: its take and read patterns. -/
def premises (d : NamedRule S Name) : List (Observation S d.arity) := d.body.take ++ d.body.read

/-- The terms a rule's premises must determine: tells, check terms, collect patterns and produced
terms. -/
def grounded (d : NamedRule S Name) : List (Observation S d.arity) :=
  d.body.tell.map Prod.fst ++ d.body.tell.map Prod.snd ++ d.body.checks.flatMap RuleSyntax.checkTerms ++
    d.collect ++ d.body.produce

/-- **The checked fragment**: every term of the rule has a pattern passing the input check. -/
def Checked [DecidableEq Name] (d : NamedRule S Name) : Prop :=
  ∀ t : Observation S d.arity, t ∈ d.rule.terms →
    ∃ p : Pattern (RawHead S) Name, lowerObs t = some p ∧ p.inputCheck = true

/-- The executable check of the checked fragment. -/
def checkedB [DecidableEq Name] (d : NamedRule S Name) : Bool :=
  d.rule.terms.all fun t => ((lowerObs (arity := d.arity) t).map Pattern.inputCheck).getD false

theorem checked_of_checkedB [DecidableEq Name] {d : NamedRule S Name} (checked : d.checkedB = true) : d.Checked := by
  intro t member
  have here := List.all_eq_true.mp checked t member
  cases lowered : lowerObs (arity := d.arity) t with
  | none => simp [lowered] at here
  | some p => exact ⟨p, rfl, by simpa [lowered] using here⟩

/-- **Range restriction at declaration frames**: every metavariable of a term that is not a premise
occurs in a premise. -/
def Ranged (d : NamedRule S Name) : Prop :=
  ∀ t ∈ d.grounded, ∀ n ∈ support t.2.2, ∃ q ∈ d.premises, n ∈ support q.2.2

/-- **The rule of the derived machine**: every term as a term of the checked fragment. -/
def translate [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] (d : NamedRule S Name) :
    Derivation.Rule (Fragment (RawHead S) Name) :=
  ⟨PUnit.unit, d.body.map translateTerm, d.collect.map translateTerm⟩

end NamedRule

/-- **The program of a list of rules at declaration frames**: one site per rule. -/
def declProgram (P : List (NamedRule S Name)) : Program (RuleSyntax.Contextual.Terms S) :=
  Program.ofList (P.map NamedRule.rule)

/-! ## Ground stores -/

/-- **A ground store as a store of the derived machine.** -/
def lowerStore (s : Store (Ground S)) : Store (Closed (RawHead S)) :=
  ⟨s.occurrences.map fun x => (x.1, lowerGround x.2), s.fresh⟩

theorem lowerStore_ids (s : Store (Ground S)) : (lowerStore s).ids = s.ids := by
  simp [lowerStore, Store.ids]

theorem mem_lowerStore {s : Store (Ground S)} {o : ℕ} {a : Closed (RawHead S)} :
    (o, a) ∈ (lowerStore s).occurrences ↔ ∃ v, (o, v) ∈ s.occurrences ∧ a = lowerGround v := by
  simp only [lowerStore, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨o', v⟩, inside, rfl, rfl⟩
    exact ⟨v, inside, rfl⟩
  · rintro ⟨v, inside, rfl⟩
    exact ⟨(o, v), inside, rfl, rfl⟩

theorem lowerStore_distinct (s : Store (Ground S)) : (lowerStore s).Distinct ↔ s.Distinct := by
  simp only [Store.Distinct, lowerStore, List.map_map]
  rfl

theorem lowerStore_wellFormed (s : Store (Ground S)) : (lowerStore s).WellFormed ↔ s.WellFormed := by
  simp only [Store.WellFormed, lowerStore, List.map_map, List.mem_map]
  constructor
  · rintro ⟨distinct, below⟩
    exact ⟨distinct, fun x inside => below _ ⟨x, inside, rfl⟩⟩
  · rintro ⟨distinct, below⟩
    exact ⟨distinct, by rintro _ ⟨x, inside, rfl⟩; exact below x inside⟩

theorem lowerStore_valueOf (s : Store (Ground S)) (o : ℕ) :
    (lowerStore s).valueOf o = (s.valueOf o).map lowerGround := by
  simp only [Store.valueOf, lowerStore, List.find?_map, Option.map_map]
  rfl

theorem lowerStore_carrying [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] (s : Store (Ground S)) (v : Ground S) :
    (lowerStore s).carrying (lowerGround v) = s.carrying v := by
  simp only [Store.carrying, lowerStore, List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply, decide_eq_decide]
  exact lowerGround_injective.eq_iff

theorem lowerStore_countP [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] (s : Store (Ground S)) (v : Ground S) :
    (lowerStore s).occurrences.countP (fun x => decide (x.2 = lowerGround v)) =
      s.occurrences.countP (fun x => decide (x.2 = v)) := by
  simp only [lowerStore, List.countP_map]
  congr 1
  funext x
  simp only [Function.comp_apply, decide_eq_decide]
  exact lowerGround_injective.eq_iff

theorem lowerStore_any [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] (s : Store (Ground S)) (v : Ground S) :
    (lowerStore s).occurrences.any (fun x => decide (x.2 = lowerGround v)) =
      s.occurrences.any (fun x => decide (x.2 = v)) := by
  simp only [lowerStore, List.any_map]
  congr 1
  funext x
  simp only [Function.comp_apply, decide_eq_decide]
  exact lowerGround_injective.eq_iff

theorem lowerStore_injective : Function.Injective (lowerStore (S := S)) := by
  rintro ⟨occurrences, fresh⟩ ⟨occurrences', fresh'⟩ same
  simp only [lowerStore, Store.mk.injEq] at same
  obtain ⟨values, rfl⟩ := same
  have injective : Function.Injective (fun x : ℕ × Ground S => (x.1, lowerGround x.2)) := by
    rintro ⟨o, v⟩ ⟨o', v'⟩ equal
    simp only [Prod.mk.injEq] at equal
    rw [equal.1, lowerGround_injective equal.2]
  rw [List.map_injective_iff.mpr injective values]

/-- Publication with made identities, on ground stores: the taken occurrences removed, the made
values added under the given identities. -/
def publishGround (s : Store (Ground S)) (taken : List ℕ) (made : List (Ground S)) (ids : List ℕ) :
    Store (Ground S) :=
  publishWith s (⟨(), taken, [], [], made⟩ : Match (Ground S) Unit) ids

/-- **Publication commutes with lowering.** -/
theorem lowerStore_publish {B : Type} (s : Store (Ground S)) (m : Match (Closed (RawHead S)) B)
    (made : List (Ground S)) (values : m.made = made.map lowerGround) (ids : List ℕ) :
    publishWith (lowerStore s) m ids = lowerStore (publishGround s m.taken made ids) := by
  simp only [publishWith, publishGround, lowerStore, values, List.length_map, List.map_append,
    List.filter_map, List.zip_map_right, Store.mk.injEq, and_true]
  congr 1

/-! ## Ground values -/

section Values

variable {arity : Name → MetaArity S}

/-- **The ground value of an observation** under a ground assignment. -/
def groundValue (g : GroundAssignment arity) (t : Observation S arity) : Option (Ground S) :=
  (ginst g t.2.2).map fun w => ⟨t.1, t.2.1, w⟩

theorem groundValue_eq_some {g : GroundAssignment arity} {t : Observation S arity} {v : Ground S} :
    groundValue g t = some v ↔ ∃ w, ginst g t.2.2 = some w ∧ v = ⟨t.1, t.2.1, w⟩ := by
  simp only [groundValue, Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, found, rfl⟩
    exact ⟨w, found, rfl⟩
  · rintro ⟨w, found, rfl⟩
    exact ⟨w, found, rfl⟩

theorem patch_value {W : Type} {target : W → MetaArity S} (h : Assignment arity target) (g : GroundAssignment arity)
    {t : Observation S arity} {v : Ground S} (valued : groundValue g t = some v) :
    instantiateObservation (patch h g) t = includeObs target v := by
  obtain ⟨w, found, rfl⟩ := groundValue_eq_some.mp valued
  exact patch_obs h g found

theorem lowerObs_value (g : GroundAssignment arity) {t : Observation S arity} {p : Pattern (RawHead S) Name}
    (lowered : lowerObs t = some p) {v : Ground S} (valued : groundValue g t = some v) :
    p.inst (lowerAssign g) = some (groundTree v) := by
  obtain ⟨w, found, rfl⟩ := groundValue_eq_some.mp valued
  exact lowerObs_inst g lowered found

theorem readback_value [DecidableEq S.Srt] [DecidableEq Name] (σ : Subst Name (Raw S)) {t : Observation S arity}
    {p : Pattern (RawHead S) Name} (lowered : lowerObs t = some p) (checked : p.inputCheck = true) {v : Ground S}
    (solved : p.inst σ = some (groundTree v)) : groundValue (readAssign σ) t = some v := by
  obtain ⟨w, found, rfl⟩ := lowerObs_readback σ lowered checked solved
  exact groundValue_eq_some.mpr ⟨w, found, rfl⟩

theorem readback_value_intrinsic {W : Type} {target : W → MetaArity S} (h : Assignment arity target)
    {t : Observation S arity} {p : Pattern (RawHead S) Name} (lowered : lowerObs t = some p) {v : Ground S}
    (solved : instantiateObservation h t = includeObs target v) :
    groundValue (fun n => strip (h n)) t = some v := by
  obtain ⟨w, found, rfl⟩ := readback_obs_intrinsic h lowered solved
  exact groundValue_eq_some.mpr ⟨w, found, rfl⟩

theorem groundValue_support (g : GroundAssignment arity) {t : Observation S arity} {v : Ground S}
    (valued : groundValue g t = some v) : ∀ n ∈ support t.2.2, (g n).isSome := by
  obtain ⟨w, found, _⟩ := groundValue_eq_some.mp valued
  exact ginst_support g t.2.2 w found

theorem groundValue_isSome (g : GroundAssignment arity) {t : Observation S arity}
    (defined : ∀ n ∈ support t.2.2, (g n).isSome) : (groundValue g t).isSome := by
  simp only [groundValue, Option.isSome_map]
  exact ginst_isSome g t.2.2 defined

end Values

/-! ## Checks and collect patterns at ground values -/

section Checks

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] {arity : Name → MetaArity S}

/-- **The occurrences a pattern matches at a solution** are the occurrences carrying its ground value. -/
theorem matchesAt_eq {E B : Frame S} (u : Assignment E.arity B.arity) (row : ℕ → Observation S E.arity)
    {s : Store (Ground S)} (distinct : s.Distinct)
    (rows : ∀ o v, (o, v) ∈ s.occurrences → instantiateObservation u (row o) = includeObs B.arity v)
    {pattern : Observation S E.arity} {v : Ground S} (valued : instantiateObservation u pattern = includeObs B.arity v) :
    RuleSyntax.matchesAt (Frames.contextual S) (a := E) (b := B) u row s.ids.toFinset pattern =
      (s.carrying v).toFinset := by
  ext o
  simp only [RuleSyntax.mem_matchesAt, List.mem_toFinset, Store.mem_carrying]
  constructor
  · rintro ⟨present, equal⟩
    obtain ⟨a, _, inside⟩ := Store.valueOf_isSome distinct present
    change instantiateObservation u pattern = instantiateObservation u (row o) at equal
    rw [valued, rows o a inside] at equal
    rw [includeObs_injective _ equal]
    exact inside
  · intro inside
    refine ⟨Store.mem_ids.mpr ⟨v, inside⟩, ?_⟩
    change instantiateObservation u pattern = instantiateObservation u (row o)
    rw [valued, rows o v inside]

/-- **A check at declaration frames holds exactly when the evaluator's check passes**, at a solution
whose check terms take ground values and bindings that instantiate them to their trees. -/
theorem checkHolds_iff {E B : Frame S} (u : Assignment E.arity B.arity) (row : ℕ → Observation S E.arity)
    {s : Store (Ground S)} (distinct : s.Distinct)
    (rows : ∀ o v, (o, v) ∈ s.occurrences → instantiateObservation u (row o) = includeObs B.arity v)
    (opening : Observation S arity → Observation S E.arity) (θ : Subst Name (Raw S)) (c : Check (Observation S arity))
    (values : ∀ t ∈ RuleSyntax.checkTerms c, ∃ v, instantiateObservation u (opening t) = includeObs B.arity v ∧
      matcher.instantiate θ (translateTerm t) = some (lowerGround v)) :
    RuleSyntax.checkHolds (Frames.contextual S) (a := E) (b := B) u row s.ids.toFinset (c.map opening) ↔
      passes matcher (lowerStore s) θ (c.map translateTerm) = true := by
  cases c with
  | equal l r =>
      obtain ⟨vl, ul, ml⟩ := values l (by simp [RuleSyntax.checkTerms])
      obtain ⟨vr, ur, mr⟩ := values r (by simp [RuleSyntax.checkTerms])
      change instantiateObservation u (opening l) = instantiateObservation u (opening r) ↔
        agree matcher θ (translateTerm l) (translateTerm r) = true
      rw [ul, ur]
      simp only [agree, ml, mr, decide_eq_true_eq]
      exact ⟨fun same => congrArg lowerGround (includeObs_injective _ same),
        fun same => by rw [lowerGround_injective same]⟩
  | predicate q p =>
      obtain ⟨vp, up, mp⟩ := values p (by simp [RuleSyntax.checkTerms])
      have matched : ∀ o, o ∈ s.ids.toFinset →
          ((Frames.contextual S).E (instantiateObservation u (opening p)) (instantiateObservation u (row o)) ↔
            (o, vp) ∈ s.occurrences) := by
        intro o present
        have member := RuleSyntax.mem_matchesAt (Frames.contextual S) (a := E) (b := B) u row s.ids.toFinset
          (opening p) o
        rw [matchesAt_eq u row distinct rows up, List.mem_toFinset, Store.mem_carrying] at member
        exact ⟨fun equal => member.mpr ⟨present, equal⟩, fun inside => (member.mp inside).2⟩
      cases q with
      | any =>
          change (∃ o ∈ s.ids.toFinset, (Frames.contextual S).E (instantiateObservation u (opening p))
              (instantiateObservation u (row o))) ↔ _
          simp only [Check.map, passes, mp, lowerStore_any, Store.any_iff]
          constructor
          · rintro ⟨o, present, equal⟩
            exact ⟨o, (matched o present).mp equal⟩
          · rintro ⟨o, inside⟩
            have present : o ∈ s.ids.toFinset := List.mem_toFinset.mpr (Store.mem_ids.mpr ⟨vp, inside⟩)
            exact ⟨o, present, (matched o present).mpr inside⟩
      | none =>
          change (∀ o ∈ s.ids.toFinset, ¬ (Frames.contextual S).E (instantiateObservation u (opening p))
              (instantiateObservation u (row o))) ↔ _
          simp only [Check.map, passes, mp, lowerStore_any, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            Store.any_iff, not_exists]
          constructor
          · intro none o inside
            have present : o ∈ s.ids.toFinset := List.mem_toFinset.mpr (Store.mem_ids.mpr ⟨vp, inside⟩)
            exact none o present ((matched o present).mpr inside)
          · intro none o present equal
            exact none o ((matched o present).mp equal)
  | count p n =>
      obtain ⟨vp, up, mp⟩ := values p (by simp [RuleSyntax.checkTerms])
      change (RuleSyntax.matchesAt (Frames.contextual S) (a := E) (b := B) u row s.ids.toFinset (opening p)).card = n ↔ _
      rw [matchesAt_eq u row distinct rows up, Store.card_carrying distinct]
      simp only [Check.map, passes, mp, lowerStore_countP, decide_eq_true_eq]

end Checks

/-! ## Solutions at declaration frames take ground values -/

section Solutions

variable {arity : Name → MetaArity S}

theorem instantiateObservation_congr {W : Type} {target : W → MetaArity S} (first second : Assignment arity target)
    (t : Observation S arity) (agree : ∀ n ∈ support t.2.2, first n = second n) :
    instantiateObservation first t = instantiateObservation second t := by
  obtain ⟨Γ, s, term⟩ := t
  simp only [instantiateObservation, instantiate_congr first second term agree]

/-- **A solution of a checked premise agrees with the ground bodies** on the premise's metavariables. -/
theorem agrees_on_premise {W : Type} {target : W → MetaArity S} (h : Assignment arity target)
    (g : GroundAssignment arity) {p : Observation S arity} {q : Pattern (RawHead S) Name}
    (lowered : lowerObs p = some q) (checked : q.inputCheck = true) {v : Ground S}
    (valued : groundValue g p = some v) (solved : instantiateObservation h p = includeObs target v) :
    ∀ n ∈ support p.2.2, h n = patch h g n :=
  unique_obs h (patch h g) lowered checked (solved.trans (patch_value h g valued).symm)

/-- **A term whose metavariables the solution shares with the ground bodies** takes its ground
value. -/
theorem solved_value {W : Type} {target : W → MetaArity S} (h : Assignment arity target)
    (g : GroundAssignment arity) {t : Observation S arity} (agree : ∀ n ∈ support t.2.2, h n = patch h g n)
    {v : Ground S} (valued : groundValue g t = some v) :
    instantiateObservation h t = includeObs target v :=
  (instantiateObservation_congr h (patch h g) t agree).trans (patch_value h g valued)

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name]

/-- A solved term of the checked fragment instantiates its pattern to the value. -/
theorem fragment_solved {σ : Subst Name (Raw S)} {t : Fragment (RawHead S) Name} {a : Closed (RawHead S)}
    (solved : action.E (action.apply σ t) (semantics.embed a)) {q : Pattern (RawHead S) Name}
    (located : t.val = some q) : q.inst σ = some a.val := by
  have values := solved (fun _ => none)
  change ContextualSemantics.instOf (fun _ => none) (ContextualSemantics.applyFragment σ t).val =
    ContextualSemantics.instOf (fun _ => none) (ContextualSemantics.embed a).val at values
  rw [ContextualSemantics.applyFragment_inst, ContextualSemantics.embed_inst, ContextualSemantics.after_empty,
    located] at values
  exact values

/-- A pattern instantiated to a value solves its term. -/
theorem fragment_solves {σ : Subst Name (Raw S)} {t : Fragment (RawHead S) Name} {a : Closed (RawHead S)}
    {q : Pattern (RawHead S) Name} (located : t.val = some q) (applied : q.inst σ = some a.val) :
    action.E (action.apply σ t) (semantics.embed a) := by
  intro τ
  change ContextualSemantics.instOf τ (ContextualSemantics.applyFragment σ t).val =
    ContextualSemantics.instOf τ (ContextualSemantics.embed a).val
  rw [ContextualSemantics.applyFragment_inst, ContextualSemantics.embed_inst, located]
  exact ContextualSemantics.inst_after_iff.mpr applied τ

omit [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
/-- Bindings that read back a body agree with its tree. -/
theorem readAssign_agrees {σ : Subst Name (Raw S)} {n : Name}
    (defined : ((readAssign (arity := arity) σ) n).isSome) : σ n = lowerAssign (readAssign (arity := arity) σ) n := by
  obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp defined
  simp only [readAssign] at found
  obtain ⟨x, located, read⟩ := Option.bind_eq_some_iff.mp found
  simp only [lowerAssign, readAssign, located, Option.bind_some, read, Option.map_some, readTerm_sound read]

/-- **The machine instantiates a term to the tree of its ground value**, under bindings that agree with
the trees of the ground bodies on its metavariables. -/
theorem matcher_value {θ : Subst Name (Raw S)} {t : Observation S arity} {q : Pattern (RawHead S) Name}
    (lowered : lowerObs t = some q) (checked : q.inputCheck = true) {g : GroundAssignment arity}
    (agree : ∀ n ∈ support t.2.2, θ n = lowerAssign g n) {v : Ground S} (valued : groundValue g t = some v) :
    matcher.instantiate θ (translateTerm t) = some (lowerGround v) := by
  have applied : q.inst θ = some (groundTree v) := by
    rw [Pattern.inst_local θ (lowerAssign g) q (fun n member => agree n ((lowerObs_vars lowered n).mp member))]
    exact lowerObs_value g lowered valued
  simp only [matcher, translateTerm_val lowered checked, ContextualSemantics.instOf, Option.bind_some, applied,
    groundTree_closed, ↓reduceDIte]
  rfl

/-- **Accepted premises are ground occurrences whose values the read-back bodies give.** -/
theorem premises_valued (σ : Subst Name (Raw S)) {s : Store (Ground S)} :
    ∀ (patterns : List (Observation S arity)) (xs : List (ℕ × Closed (RawHead S))),
      (∀ t ∈ patterns, ∃ q, lowerObs t = some q ∧ q.inputCheck = true) →
      (∀ x ∈ xs, x ∈ (lowerStore s).occurrences) →
      List.Forall₂ (fun p x => action.E (action.apply σ p) (semantics.embed x.2)) (patterns.map translateTerm) xs →
      ∃ xsG : List (ℕ × Ground S), xs = xsG.map (fun x => (x.1, lowerGround x.2)) ∧
        (∀ x ∈ xsG, x ∈ s.occurrences) ∧
        List.Forall₂ (fun p x => groundValue (readAssign σ) p = some x.2) patterns xsG
  | [], [], _, _, _ => ⟨[], rfl, by simp, .nil⟩
  | [], _ :: _, _, _, related => by simp at related
  | _ :: _, [], _, _, related => by simp at related
  | t :: ts, (o, a) :: xs, checked, inside, related => by
      obtain ⟨head, tail⟩ := List.forall₂_cons.mp related
      obtain ⟨rest, restEq, restIn, restValued⟩ := premises_valued σ ts xs
        (fun t' member => checked t' (List.mem_cons_of_mem _ member))
        (fun y member => inside y (List.mem_cons_of_mem _ member)) tail
      obtain ⟨q, lowered, qChecked⟩ := checked t List.mem_cons_self
      have applied := fragment_solved head (translateTerm_val lowered qChecked)
      obtain ⟨v, occurs, rfl⟩ := mem_lowerStore.mp (inside (o, a) List.mem_cons_self)
      refine ⟨(o, v) :: rest, by simp [restEq], ?_, .cons (readback_value σ lowered qChecked applied) restValued⟩
      intro y member
      rcases List.mem_cons.mp member with rfl | later
      · exact occurs
      · exact restIn y later

end Solutions

/-! ## Ground stores as states at declaration frames -/

variable [Inhabited S.Srt]

instance : Inhabited (Ground S) := ⟨⟨[default], default, .var .zero⟩⟩

/-- The label of an identity at a frame: its ground observation. -/
def declLabel (F : Frame S) (s : Store (Ground S)) (o : ℕ) : Observation S F.arity :=
  includeObs F.arity ((s.valueOf o).getD default)

/-- **A ground store as a state of the step at declaration frames**: at a frame, no knowledge, its
identities present, each labelled by its ground observation. -/
def declState (F : Frame S) (s : Store (Ground S)) : RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ :=
  ⟨F, [], s.ids.toFinset, declLabel F s⟩

theorem declLabel_of_mem {F : Frame S} {s : Store (Ground S)} (distinct : s.Distinct) {o : ℕ} {v : Ground S}
    (inside : (o, v) ∈ s.occurrences) : declLabel F s o = includeObs F.arity v := by
  simp [declLabel, (Store.valueOf_eq_some distinct).mpr inside]

/-- **The store a state at declaration frames reads as**: distinct identities, the state's present
ones, and every solution of its knowledge, into every frame, sends each label to the store's
value. -/
def DeclReadsAs (st : RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ) (s' : Store (Ground S)) : Prop :=
  s'.Distinct ∧ st.present = s'.ids.toFinset ∧
    ∀ (B : Frame S) (u : Assignment st.frame.arity B.arity),
      (Frames.contextual S).Models (a := st.frame) (b := B) u st.knowledge →
        ∀ o ∈ st.present, ∃ a, s'.valueOf o = some a ∧ instantiateObservation u (st.label o) = includeObs B.arity a

/-- The firings of the step at declaration frames of a program. -/
abbrev DeclFiring (P : List (NamedRule S Name)) (F : Frame S) :=
  Firing ℕ (RuleSyntax.Contextual.declarations S) (declProgram P) F

/-- **One step at declaration frames on ground stores**: an admitted firing, with any extension and
any opening, whose result reads as the next store. -/
def DeclStep (P : List (NamedRule S Name)) (F : Frame S) (s s' : Store (Ground S)) : Prop :=
  ∃ f : DeclFiring P F, f.Admits (Frames.contextual S) (declState F s) ∧
    DeclReadsAs (f.result (Frames.contextual S) (declState F s)) s'

/-! ## The information of a firing at a ground state -/

section Information

variable {Q : Program (RuleSyntax.Contextual.Terms S)} {F : Frame S}

/-- **A row read at the extended frame** is its ground observation, under every assignment. -/
theorem row_value (f : Firing ℕ (RuleSyntax.Contextual.declarations S) Q F) {s : Store (Ground S)}
    (distinct : s.Distinct) {B : Frame S} (u : Assignment ((RuleSyntax.Contextual.declarations S).target f.ext).arity B.arity)
    {o : ℕ} {v : Ground S} (inside : (o, v) ∈ s.occurrences) :
    instantiateObservation u (f.row (Frames.contextual S) (declState F s) o) = includeObs B.arity v := by
  change instantiateObservation u (instantiateObservation ((RuleSyntax.Contextual.declarations S).weaken f.ext)
    (declLabel F s o)) = _
  rw [declLabel_of_mem distinct inside, instantiate_includeObs, instantiate_includeObs]

theorem models_matching (f : Firing ℕ (RuleSyntax.Contextual.declarations S) Q F) {s : Store (Ground S)}
    (distinct : s.Distinct) {B : Frame S} (u : Assignment ((RuleSyntax.Contextual.declarations S).target f.ext).arity B.arity) :
    ∀ (patterns : List (Observation S f.rule.locals.arity)) (xs : List (ℕ × Ground S)),
      (∀ x ∈ xs, x ∈ s.occurrences) → patterns.length = xs.length →
      ((Frames.contextual S).Models u (f.matching (Frames.contextual S) (declState F s)
          (patterns.map (instantiateObservation f.opening)) (xs.map Prod.fst)) ↔
        List.Forall₂ (fun p x => instantiateObservation u (instantiateObservation f.opening p) = includeObs B.arity x.2)
          patterns xs)
  | [], [], _, _ => by
      constructor
      · intro _
        exact .nil
      · intro _ e member
        exact absurd member List.not_mem_nil
  | [], _ :: _, _, lengths => by simp at lengths
  | _ :: _, [], _, lengths => by simp at lengths
  | p :: ps, x :: xs, inside, lengths => by
      have rest := models_matching f distinct u ps xs (fun y member => inside y (List.mem_cons_of_mem _ member))
        (Nat.succ.inj lengths)
      have head : (Frames.contextual S).Solves u
          (instantiateObservation f.opening p, f.row (Frames.contextual S) (declState F s) x.1) ↔
          instantiateObservation u (instantiateObservation f.opening p) = includeObs B.arity x.2 := by
        change instantiateObservation u (instantiateObservation f.opening p) =
          instantiateObservation u (f.row (Frames.contextual S) (declState F s) x.1) ↔ _
        rw [row_value f distinct u (inside x List.mem_cons_self)]
      rw [List.forall₂_cons]
      exact List.forall_mem_cons.trans (and_congr head rest)

/-- **The information of a firing at a ground state**, solved by an assignment of the extended frame:
the premise equations and the tells, solved by the assignment read through the opening. -/
theorem models_information (f : Firing ℕ (RuleSyntax.Contextual.declarations S) Q F) {s : Store (Ground S)}
    (distinct : s.Distinct) (xs ys : List (ℕ × Ground S)) (xsIds : xs.map Prod.fst = f.selection.taken)
    (ysIds : ys.map Prod.fst = f.selection.read) (xsIn : ∀ x ∈ xs, x ∈ s.occurrences)
    (ysIn : ∀ y ∈ ys, y ∈ s.occurrences) (takeLength : f.rule.body.take.length = xs.length)
    (readLength : f.rule.body.read.length = ys.length) {B : Frame S}
    (u : Assignment ((RuleSyntax.Contextual.declarations S).target f.ext).arity B.arity) :
    (Frames.contextual S).Models u (f.information (Frames.contextual S) (declState F s)) ↔
      List.Forall₂ (fun p x => instantiateObservation u (instantiateObservation f.opening p) = includeObs B.arity x.2)
          f.rule.body.take xs ∧
        List.Forall₂ (fun p x => instantiateObservation u (instantiateObservation f.opening p) = includeObs B.arity x.2)
          f.rule.body.read ys ∧
        ∀ e ∈ f.rule.body.tell, instantiateObservation u (instantiateObservation f.opening e.1) =
          instantiateObservation u (instantiateObservation f.opening e.2) := by
  have take := models_matching f distinct u f.rule.body.take xs xsIn takeLength
  have read := models_matching f distinct u f.rule.body.read ys ysIn readLength
  rw [xsIds] at take
  rw [ysIds] at read
  have tells : (Frames.contextual S).Models u (f.opened (Frames.contextual S)).tell ↔
      ∀ e ∈ f.rule.body.tell, instantiateObservation u (instantiateObservation f.opening e.1) =
        instantiateObservation u (instantiateObservation f.opening e.2) := by
    constructor
    · intro solved e member
      exact solved _ (by
        simp only [RuleSyntax.Firing.opened, RuleInstance.map]
        exact List.mem_map.mpr ⟨e, member, rfl⟩)
    · intro solved e member
      simp only [RuleSyntax.Firing.opened, RuleInstance.map] at member
      obtain ⟨e', member', rfl⟩ := List.mem_map.mp member
      exact solved e' member'
  constructor
  · intro solved
    refine ⟨take.mp (Frames.models_of_subset (fun e member => ?_) solved),
      read.mp (Frames.models_of_subset (fun e member => ?_) solved),
      tells.mp (Frames.models_of_subset (fun e member => ?_) solved)⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member))
    · exact List.mem_append_left _ (List.mem_append_right _ member)
    · exact List.mem_append_right _ member
  · rintro ⟨t, r, l⟩ e member
    unfold RuleSyntax.Firing.information at member
    rcases List.mem_append.mp member with front | told
    · rcases List.mem_append.mp front with front' | readMember
      · rcases List.mem_append.mp front' with known | takeMember
        · simp [declState, Frames.applyStore] at known
        · exact take.mpr t e takeMember
      · exact read.mpr r e readMember
    · exact tells.mpr l e told

end Information



/-! ## Reading the result of a firing at a ground state -/

section Reading

variable {Q : Program (RuleSyntax.Contextual.Terms S)} {F : Frame S}

/-- **Reading the result of a firing at declaration frames**: its present identities are the
survivors and the made identities, survivors read as their values and made identities as the ground
values of their produced terms. -/
theorem declReadsAs_result (f : Firing ℕ (RuleSyntax.Contextual.declarations S) Q F) {s : Store (Ground S)}
    (wf : s.Distinct) (shapes : f.Shapes (Frames.contextual S) (declState F s)) (fresh : ∀ o ∈ f.selection.made, o ∉ s.ids)
    (made : List (Ground S)) (madeLength : f.selection.made.length = made.length)
    (produced : ∀ (B : Frame S) (u : Assignment ((RuleSyntax.Contextual.declarations S).target f.ext).arity B.arity),
      (Frames.contextual S).Models u (f.information (Frames.contextual S) (declState F s)) →
      List.Forall₂ (fun t v => instantiateObservation u (instantiateObservation f.opening t) = includeObs B.arity v)
        f.rule.body.produce made) :
    DeclReadsAs (f.result (Frames.contextual S) (declState F s))
      (publishGround s f.selection.taken made f.selection.made) := by
  have distinct := publishWith_distinct wf (⟨(), f.selection.taken, [], [], made⟩ : Match (Ground S) Unit)
    f.selection.made madeLength shapes.2.2.1 fresh
  refine ⟨distinct, ?_, ?_⟩
  · rw [publishGround, publishWith_ids s _ _ madeLength]
    ext o
    simp only [RuleSyntax.Firing.result, fire, Selection.commit, Finset.mem_union, Finset.mem_sdiff,
      List.mem_toFinset, List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true',
      declState, Store.ids]
    constructor
    · rintro (⟨⟨x, inside, rfl⟩, notTaken⟩ | isMade)
      · left
        refine ⟨x, ⟨inside, ?_⟩, rfl⟩
        simpa [List.contains_iff_mem] using notTaken
      · exact Or.inr isMade
    · rintro (⟨x, ⟨inside, notTaken⟩, rfl⟩ | isMade)
      · left
        refine ⟨⟨x, inside, rfl⟩, ?_⟩
        simpa [List.contains_iff_mem] using notTaken
      · exact Or.inr isMade
  · intro B u solved o present
    by_cases isMade : o ∈ f.selection.made
    · obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp isMade
      have produceBound : i < f.rule.body.produce.length := by
        rw [shapes.2.2.2.2.2.1]
        exact bound
      have valueBound : i < made.length := by rw [← madeLength]; exact bound
      have pair : (f.selection.made[i], instantiateObservation f.opening (f.rule.body.produce[i])) ∈
          f.selection.made.zip (f.opened (Frames.contextual S)).produce := by
        apply List.mem_iff_getElem.mpr
        refine ⟨i, by simp [RuleSyntax.Firing.opened, RuleInstance.map, bound, produceBound], ?_⟩
        simp only [RuleSyntax.Firing.opened, RuleInstance.map, List.getElem_zip, List.getElem_map]
        rfl
      change ∃ a, _ ∧ instantiateObservation u ((f.result (Frames.contextual S) (declState F s)).label _) = _
      rw [RuleSyntax.Firing.result_label_made (s := declState F s) f shapes pair]
      refine ⟨made[i], ?_, ?_⟩
      · apply (Store.valueOf_eq_some distinct).mpr
        apply List.mem_append_right
        apply List.mem_iff_getElem.mpr
        exact ⟨i, by simp [bound, valueBound], by simp⟩
      · have related := (produced B u solved).get produceBound valueBound
        simp only [List.get_eq_getElem] at related
        exact related
    · change ∃ a, _ ∧ instantiateObservation u ((f.result (Frames.contextual S) (declState F s)).label _) = _
      rw [RuleSyntax.Firing.result_label_other (s := declState F s) f isMade]
      have survivor : o ∈ (declState F s).present ∧ o ∉ f.selection.taken := by
        simpa [RuleSyntax.Firing.result, fire, Selection.commit, isMade] using present
      obtain ⟨a, _, inside⟩ := Store.valueOf_isSome wf (List.mem_toFinset.mp survivor.1)
      refine ⟨a, ?_, row_value f wf u inside⟩
      apply (Store.valueOf_eq_some distinct).mpr
      apply List.mem_append_left
      apply List.mem_filter.mpr
      refine ⟨inside, ?_⟩
      simpa [List.contains_iff_mem] using survivor.2

end Reading

/-! ## The evaluator's firings are steps at declaration frames -/

section Lists

theorem forall₂_pair {α β : Type _} {R R' : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R' l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b ∧ R' a b
  | [], [], _, _, _, member => by simp at member
  | _ :: _, _ :: _, .cons r rs, .cons r' rs', a, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, r, r'⟩
      · exact forall₂_pair rs rs' a later

theorem forall₂_imp_mem {α β : Type _} {R R' : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b, R a b → R' a b) → List.Forall₂ R' l₁ l₂
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, .cons r rs, implies =>
      .cons (implies _ List.mem_cons_self _ r)
        (forall₂_imp_mem rs fun a member b related => implies a (List.mem_cons_of_mem _ member) b related)

end Lists

section Soundness

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name]

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] [Inhabited S.Srt] in
theorem compose_canonical {F N B : Frame S} (u : Assignment (RuleSyntax.Contextual.extend S F N).arity B.arity) :
    Assignment.compose u (RuleSyntax.Contextual.canonicalOpening S F N) = fun n => u (.inr n) := by
  funext n
  exact instantiate_generator u (.inr n)

omit [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] [Inhabited S.Srt] in
/-- **The canonical opening, read through an assignment**, is the assignment at the new declarations. -/
theorem canonical_opened {F N B : Frame S} (u : Assignment (RuleSyntax.Contextual.extend S F N).arity B.arity)
    (t : Observation S N.arity) :
    instantiateObservation u (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S F N) t) =
      instantiateObservation (fun n => u (.inr n)) t := by
  rw [instantiateObservation_comp, compose_canonical]
  rfl

omit [Inhabited S.Srt] in
/-- The machine's values of a list of terms are the trees of their ground values. -/
theorem values_lowered {arity : Name → MetaArity S} (g : GroundAssignment arity) (θ : Subst Name (Raw S)) :
    ∀ (ts : List (Observation S arity)) (ws : List (Closed (RawHead S))),
      (∀ t ∈ ts, ∃ v, groundValue g t = some v ∧ matcher.instantiate θ (translateTerm t) = some (lowerGround v)) →
      List.Forall₂ (fun t w => matcher.instantiate θ t = some w) (ts.map translateTerm) ws →
      ∃ vs : List (Ground S), ws = vs.map lowerGround ∧ List.Forall₂ (fun t v => groundValue g t = some v) ts vs
  | [], [], _, _ => ⟨[], rfl, .nil⟩
  | [], _ :: _, _, related => by simp at related
  | _ :: _, [], _, related => by simp at related
  | t :: ts, w :: ws, valued, related => by
      obtain ⟨head, tail⟩ := List.forall₂_cons.mp related
      obtain ⟨vs, rest, restValued⟩ := values_lowered g θ ts ws
        (fun t' member => valued t' (List.mem_cons_of_mem _ member)) tail
      obtain ⟨v, value, machine⟩ := valued t List.mem_cons_self
      rw [machine] at head
      cases Option.some.inj head
      exact ⟨v :: vs, by simp [rest], .cons value restValued⟩

omit [Inhabited S.Srt] [DecidableEq Name] in
/-- **The collect patterns see the occurrences carrying their ground values.** -/
theorem collect_seen {arity : Name → MetaArity S} {E B : Frame S} (u : Assignment E.arity B.arity)
    (row : ℕ → Observation S E.arity) {s : Store (Ground S)} (distinct : s.Distinct)
    (rows : ∀ o v, (o, v) ∈ s.occurrences → instantiateObservation u (row o) = includeObs B.arity v)
    (opening : Observation S arity → Observation S E.arity) :
    ∀ (patterns : List (Observation S arity)) (vs : List (Ground S)),
      List.Forall₂ (fun q v => instantiateObservation u (opening q) = includeObs B.arity v) patterns vs →
      ∀ q ∈ (patterns.map opening).zip (vs.map fun v => ((lowerStore s).carrying (lowerGround v)).toFinset),
        RuleSyntax.matchesAt (Frames.contextual S) (a := E) (b := B) u row s.ids.toFinset q.1 = q.2
  | [], [], _, q, inside => by simp at inside
  | p :: ps, v :: vs, related, q, inside => by
      obtain ⟨head, tail⟩ := List.forall₂_cons.mp related
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at inside
      rcases inside with rfl | later
      · rw [lowerStore_carrying]
        exact matchesAt_eq u row distinct rows head
      · exact collect_seen u row distinct rows opening ps vs tail q later

/-- **Every firing of the evaluator on the translated program is a step at declaration frames**, with
the canonical opening: each metavariable of the rule opens as a new declaration of the extended frame.
The firing takes and reads the evaluator's occurrences, sees its sets, and makes its values under the
given fresh identities; its result reads as the ground store whose lowering the evaluator publishes. -/
theorem admits_of_firing (P : List (NamedRule S Name)) (checked : ∀ d ∈ P, d.Checked)
    (ranged : ∀ d ∈ P, d.Ranged) (F : Frame S) (s : Store (Ground S)) (wf : s.WellFormed)
    {r : Derivation.Rule (Fragment (RawHead S) Name)} {m : Match (Closed (RawHead S)) (Subst Name (Raw S))}
    (found : (r, m) ∈ firings matcher (P.map NamedRule.translate) (lowerStore s))
    (ids : List ℕ) (idsNodup : ids.Nodup) (idsFresh : ∀ o ∈ ids, o ∉ s.ids) (idsLength : ids.length = m.made.length) :
    ∃ (d : NamedRule S Name) (_ : d ∈ P) (occurrence : (declProgram P).Occurrences d.rule) (made : List (Ground S)),
      r = d.translate ∧ m.made = made.map lowerGround ∧
      (RuleSyntax.Contextual.canonical (F := F) d.rule occurrence ⟨m.taken, m.read, ids⟩ m.seen).Admits
        (Frames.contextual S) (declState F s) ∧
      DeclReadsAs ((RuleSyntax.Contextual.canonical (F := F) d.rule occurrence ⟨m.taken, m.read, ids⟩ m.seen).result
        (Frames.contextual S) (declState F s)) (publishGround s m.taken made ids) ∧
      ∀ n, (∃ q ∈ d.premises, n ∈ support q.2.2) → ∃ b : Term S (d.arity n).1 (d.arity n).2,
        m.bindings n = some (lowerTerm b) ∧
        ∀ (B : Frame S) (u : Assignment (RuleSyntax.Contextual.extend S F d.locals).arity B.arity),
          (Frames.contextual S).Models u ((RuleSyntax.Contextual.canonical (F := F) d.rule occurrence
            ⟨m.taken, m.read, ids⟩ m.seen).information (Frames.contextual S) (declState F s)) →
          u (.inr n) = Rigid.includeTerm B.arity b := by
  obtain ⟨listed, solved⟩ := (mem_firings _ _ r m).mp found
  obtain ⟨d, inP, rfl⟩ := List.mem_map.mp listed
  obtain ⟨occurrence⟩ := RuleSyntax.Program.exists_occurrence_ofList
    (List.mem_map_of_mem (f := NamedRule.rule) inP)
  have dChecked := checked d inP
  have dRanged := ranged d inP
  have lowWf : (lowerStore s).WellFormed := (lowerStore_wellFormed s).mpr wf
  obtain ⟨_, admitted₁, _⟩ := semantics.admits_stepFiring (P.map NamedRule.translate) (lowerStore s) lowWf.1
    d.translate m found ids idsNodup (by rw [lowerStore_ids]; exact idsFresh) idsLength
  obtain ⟨⟨_, takenNodup, _, takeLen, readLen, produceLen, collectLen⟩, enabled₁, _, _⟩ := admitted₁
  obtain ⟨xs, ys, m₁, m₂, xsIn, ysIn, takes, reads, dets⟩ := (mem_solve_goals _ d.translate m).mp solved
  obtain ⟨takenEq, readEq₁, seenEq₁, madeEq₁, _, _⟩ := attemptAll_take _ _ m₁ xs takes
  obtain ⟨readEq₂, takenEq₂, seenEq₂, madeEq₂, _⟩ := attemptAll_read _ m₁ m₂ ys reads
  obtain ⟨tellsAgree, checksPass, cs, ws, csRel, wsRel, rfl⟩ :=
    (applyAll_determinates_iff (lowerStore s) d.translate m₂ _).mp dets
  simp only [Match.start, List.nil_append] at takenEq readEq₁ seenEq₁ madeEq₁
  -- the premises, solved at the final bindings
  have denotesRead := (semantics.attemptAll_denotes .read _ m₁ m₂ ys reads m₂.bindings).mp
    (fun _ _ assigned => assigned)
  have denotesTake := (semantics.attemptAll_denotes .take _ _ m₁ xs takes m₂.bindings).mp denotesRead.1
  have inTerms : ∀ t ∈ d.premises ++ d.grounded, t ∈ d.rule.terms := by
    intro t member
    change t ∈ d.body.take ++ d.body.read ++ d.body.tell.map Prod.fst ++ d.body.tell.map Prod.snd ++
      d.body.checks.flatMap RuleSyntax.checkTerms ++ d.body.produce ++ d.collect
    simp only [NamedRule.premises, NamedRule.grounded, List.mem_append] at member ⊢
    tauto
  have premiseChecked : ∀ t ∈ d.premises, ∃ q, lowerObs t = some q ∧ q.inputCheck = true :=
    fun t member => dChecked t (inTerms t (List.mem_append_left _ member))
  have groundedChecked : ∀ t ∈ d.grounded, ∃ q, lowerObs t = some q ∧ q.inputCheck = true :=
    fun t member => dChecked t (inTerms t (List.mem_append_right _ member))
  obtain ⟨xsG, xsEq, xsGIn, xsValued⟩ := premises_valued m₂.bindings d.body.take xs
    (fun t member => premiseChecked t (List.mem_append_left _ member)) xsIn denotesTake.2
  obtain ⟨ysG, ysEq, ysGIn, ysValued⟩ := premises_valued m₂.bindings d.body.read ys
    (fun t member => premiseChecked t (List.mem_append_right _ member)) ysIn denotesRead.2
  set θ := m₂.bindings with θdef
  set g : GroundAssignment d.arity := readAssign θ with gdef
  have premiseDefined : ∀ q ∈ d.premises, ∀ n ∈ support q.2.2, (g n).isSome := by
    intro q member n inside
    rcases List.mem_append.mp member with taken | read
    · obtain ⟨x, valued, _⟩ := forall₂_pair xsValued xsValued q taken
      exact groundValue_support g valued n inside
    · obtain ⟨y, valued, _⟩ := forall₂_pair ysValued ysValued q read
      exact groundValue_support g valued n inside
  have rangedDefined : ∀ t ∈ d.grounded, ∀ n ∈ support t.2.2, (g n).isSome := by
    intro t member n inside
    obtain ⟨q, qMember, qInside⟩ := dRanged t member n inside
    exact premiseDefined q qMember n qInside
  have groundedValue : ∀ t ∈ d.grounded, ∃ v, groundValue g t = some v ∧
      matcher.instantiate θ (translateTerm t) = some (lowerGround v) := by
    intro t member
    obtain ⟨v, valued⟩ := Option.isSome_iff_exists.mp (groundValue_isSome g (rangedDefined t member))
    obtain ⟨q, lowered, qChecked⟩ := groundedChecked t member
    exact ⟨v, valued, matcher_value lowered qChecked
      (fun n inside => readAssign_agrees (rangedDefined t member n inside)) valued⟩
  have tellMember : ∀ e ∈ d.body.tell, e.1 ∈ d.grounded ∧ e.2 ∈ d.grounded := by
    intro e member
    simp only [NamedRule.grounded, List.mem_append, List.mem_map]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨e, member, rfl⟩))), Or.inl (Or.inl (Or.inl (Or.inr ⟨e, member, rfl⟩)))⟩
  have tellsEqual : ∀ e ∈ d.body.tell, ∃ v, groundValue g e.1 = some v ∧ groundValue g e.2 = some v := by
    intro e member
    obtain ⟨v₁, valued₁, machine₁⟩ := groundedValue e.1 (tellMember e member).1
    obtain ⟨v₂, valued₂, machine₂⟩ := groundedValue e.2 (tellMember e member).2
    have agreeing := tellsAgree (translateTerm e.1, translateTerm e.2) (by
      change _ ∈ d.body.tell.map _
      exact List.mem_map.mpr ⟨e, member, rfl⟩)
    simp only [agree, machine₁, machine₂, decide_eq_true_eq] at agreeing
    cases lowerGround_injective agreeing
    exact ⟨v₁, valued₁, valued₂⟩
  obtain ⟨made, madeWs, madeValued⟩ := values_lowered g θ d.body.produce ws
    (fun t member => groundedValue t (by simp [NamedRule.grounded, member])) wsRel
  obtain ⟨csG, csEq, csValued⟩ := values_lowered g θ d.collect cs
    (fun t member => groundedValue t (by simp [NamedRule.grounded, member])) csRel
  -- the selection
  have mTaken : m₂.taken = xsG.map Prod.fst := by
    rw [takenEq₂, takenEq, xsEq, List.map_map]
    rfl
  have mRead : m₂.read = ysG.map Prod.fst := by
    rw [readEq₂, readEq₁, ysEq, List.map_map]
    rfl
  have mMade : (Match.record m₂ (cs.map fun w => ((lowerStore s).carrying w).toFinset) ws).made =
      made.map lowerGround := by
    change m₂.made ++ ws = _
    rw [madeEq₂, madeEq₁, List.nil_append, madeWs]
  have mSeen : (Match.record m₂ (cs.map fun w => ((lowerStore s).carrying w).toFinset) ws).seen =
      csG.map fun v => ((lowerStore s).carrying (lowerGround v)).toFinset := by
    change m₂.seen ++ _ = _
    rw [seenEq₂, seenEq₁, List.nil_append, csEq, List.map_map]
    rfl
  let f : DeclFiring P F := RuleSyntax.Contextual.canonical (F := F) d.rule occurrence
    ⟨(Match.record m₂ (cs.map fun w => ((lowerStore s).carrying w).toFinset) ws).taken,
      (Match.record m₂ (cs.map fun w => ((lowerStore s).carrying w).toFinset) ws).read, ids⟩
    (Match.record m₂ (cs.map fun w => ((lowerStore s).carrying w).toFinset) ws).seen
  have xsIds : xsG.map Prod.fst = f.selection.taken := mTaken.symm
  have ysIds : ysG.map Prod.fst = f.selection.read := mRead.symm
  change (d.body.take.map translateTerm).length = m₂.taken.length at takeLen
  change (d.body.read.map translateTerm).length = m₂.read.length at readLen
  change (d.body.produce.map translateTerm).length = ids.length at produceLen
  change (d.collect.map translateTerm).length =
    (Match.record m₂ (cs.map fun w => ((lowerStore s).carrying w).toFinset) ws).seen.length at collectLen
  rw [List.length_map] at takeLen readLen produceLen collectLen
  have takeLenG : f.rule.body.take.length = xsG.length := by
    rw [← List.length_map (f := Prod.fst), xsIds]
    exact takeLen
  have readLenG : f.rule.body.read.length = ysG.length := by
    rw [← List.length_map (f := Prod.fst), ysIds]
    exact readLen
  -- every solution of the information takes the ground values on the grounded terms
  have solvedValues : ∀ (B : Frame S) (u : Assignment (RuleSyntax.Contextual.extend S F d.locals).arity B.arity),
      (Frames.contextual S).Models u (f.information (Frames.contextual S) (declState F s)) →
      ∀ t ∈ d.grounded, ∀ v, groundValue g t = some v →
        instantiateObservation u (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S F d.locals) t) =
          includeObs B.arity v := by
    intro B u solved' t member v valued
    obtain ⟨takeSolved, readSolved, _⟩ :=
      (models_information f wf.1 xsG ysG xsIds ysIds xsGIn ysGIn takeLenG readLenG u).mp solved'
    rw [canonical_opened]
    apply solved_value _ g _ valued
    intro n inside
    obtain ⟨q, qMember, qInside⟩ := dRanged t member n inside
    obtain ⟨p, lowered, pChecked⟩ := premiseChecked q qMember
    rcases List.mem_append.mp qMember with taken | read
    · obtain ⟨x, valuedQ, solvedQ⟩ := forall₂_pair xsValued takeSolved q taken
      exact agrees_on_premise _ g lowered pChecked valuedQ ((canonical_opened u q).symm.trans solvedQ) n qInside
    · obtain ⟨y, valuedQ, solvedQ⟩ := forall₂_pair ysValued readSolved q read
      exact agrees_on_premise _ g lowered pChecked valuedQ ((canonical_opened u q).symm.trans solvedQ) n qInside
  have shapes : f.Shapes (Frames.contextual S) (declState F s) := by
    exact ⟨RuleSyntax.Contextual.canonical_fresh (declState F s) d.rule occurrence _ _, takenNodup, idsNodup,
      takeLen, readLen, produceLen, collectLen⟩
  refine ⟨d, inP, occurrence, made, rfl, mMade, ⟨shapes, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- enabling: the same occurrences as the evaluator's
    have present : (Semantics.state (semantics (Name := Name)) (lowerStore s)).present = (declState F s).present := by
      change (lowerStore s).ids.toFinset = s.ids.toFinset
      rw [lowerStore_ids]
    exact present ▸ enabled₁
  · -- solvable: the ground bodies at the new declarations
    let u : Assignment (RuleSyntax.Contextual.extend S F d.locals).arity (RuleSyntax.Contextual.extend S F d.locals).arity :=
      RuleSyntax.Contextual.copair S (RuleSyntax.Contextual.weakenNames S F d.locals)
        (patch (RuleSyntax.Contextual.canonicalOpening S F d.locals) g)
    have opened : ∀ (t : Observation S d.arity) (v : Ground S), groundValue g t = some v →
        instantiateObservation u (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S F d.locals) t) =
          includeObs (RuleSyntax.Contextual.extend S F d.locals).arity v := by
      intro t v valued
      rw [canonical_opened]
      exact patch_value (RuleSyntax.Contextual.canonicalOpening S F d.locals) g valued
    refine ⟨_, u, (models_information f wf.1 xsG ysG xsIds ysIds xsGIn ysGIn takeLenG readLenG u).mpr
      ⟨?_, ?_, ?_⟩⟩
    · exact xsValued.imp fun p x valued => opened p x.2 valued
    · exact ysValued.imp fun p x valued => opened p x.2 valued
    · intro e member
      obtain ⟨v, valued₁, valued₂⟩ := tellsEqual e member
      exact (opened e.1 v valued₁).trans (opened e.2 v valued₂).symm
  · -- entailed: every solution satisfies the checks and sees the collected sets
    intro B u solved'
    have values := solvedValues B u solved'
    refine ⟨?_, ?_⟩
    · intro c member
      simp only [RuleSyntax.Firing.opened, RuleInstance.map, List.mem_map] at member
      obtain ⟨c₀, c₀Member, rfl⟩ := member
      apply (checkHolds_iff u (f.row (Frames.contextual S) (declState F s)) wf.1
        (fun o v inside => row_value f wf.1 u inside)
        (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S F d.locals)) θ c₀ ?_).mpr
      · exact checksPass (c₀.map translateTerm) (by
          change _ ∈ d.body.checks.map _
          exact List.mem_map.mpr ⟨c₀, c₀Member, rfl⟩)
      · intro t inside
        have grounded : t ∈ d.grounded := by
          simp only [NamedRule.grounded, List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inl (Or.inr ⟨c₀, c₀Member, inside⟩))
        obtain ⟨v, valued, machine⟩ := groundedValue t grounded
        exact ⟨v, values t grounded v valued, machine⟩
    · intro q member
      change q ∈ (d.collect.map (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S F d.locals))).zip
        (Match.record m₂ (cs.map fun w => ((lowerStore s).carrying w).toFinset) ws).seen at member
      rw [mSeen] at member
      exact collect_seen u (f.row (Frames.contextual S) (declState F s)) wf.1
        (fun o v inside => row_value f wf.1 u inside)
        (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S F d.locals)) d.collect csG
        (forall₂_imp_mem csValued fun t member v valued =>
          values t (List.mem_append_left _ (List.mem_append_right _ member)) v valued) q member
  · -- the result reads as the published ground store
    exact declReadsAs_result f wf.1 shapes (fun o member present => idsFresh o member present) made
      (by change ids.length = made.length; rw [idsLength, mMade, List.length_map])
      (fun B u solved' => forall₂_imp_mem madeValued fun t member v valued =>
        solvedValues B u solved' t (List.mem_append_right _ member) v valued)
  · -- the new declarations take the bodies the machine binds
    intro n ⟨q, qMember, qInside⟩
    obtain ⟨b, defined⟩ := Option.isSome_iff_exists.mp (premiseDefined q qMember n qInside)
    refine ⟨b, ?_, fun B u solved' => ?_⟩
    · change θ n = _
      have agreeing : θ n = lowerAssign g n :=
        readAssign_agrees (σ := θ) (arity := d.arity) (by rw [← gdef, defined]; rfl)
      rw [agreeing]
      simp only [lowerAssign, defined, Option.map_some]
    · obtain ⟨takeSolved, readSolved, _⟩ :=
        (models_information f wf.1 xsG ysG xsIds ysIds xsGIn ysGIn takeLenG readLenG u).mp solved'
      obtain ⟨p, lowered, pChecked⟩ := premiseChecked q qMember
      have agrees : (fun k => u (.inr k)) n = patch (fun k => u (.inr k)) g n := by
        rcases List.mem_append.mp qMember with taken | read
        · obtain ⟨x, valuedQ, solvedQ⟩ := forall₂_pair xsValued takeSolved q taken
          exact agrees_on_premise _ g lowered pChecked valuedQ ((canonical_opened u q).symm.trans solvedQ) n qInside
        · obtain ⟨y, valuedQ, solvedQ⟩ := forall₂_pair ysValued readSolved q read
          exact agrees_on_premise _ g lowered pChecked valuedQ ((canonical_opened u q).symm.trans solvedQ) n qInside
      simpa [patch, defined] using agrees

end Soundness

/-! ## The steps at declaration frames are firings of the evaluator -/

section Completeness

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name]

omit [Inhabited S.Srt] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
theorem values_exist {arity : Name → MetaArity S} (g : GroundAssignment arity) :
    ∀ (ts : List (Observation S arity)), (∀ t ∈ ts, ∃ v, groundValue g t = some v) →
      ∃ vs : List (Ground S), List.Forall₂ (fun t v => groundValue g t = some v) ts vs
  | [], _ => ⟨[], .nil⟩
  | t :: ts, defined => by
      obtain ⟨v, valued⟩ := defined t List.mem_cons_self
      obtain ⟨vs, rest⟩ := values_exist g ts (fun t' member => defined t' (List.mem_cons_of_mem _ member))
      exact ⟨v :: vs, .cons valued rest⟩

omit [Inhabited S.Srt] [DecidableEq Name] in
/-- **The seen sets of holding collect queries** are the sets of the occurrences carrying their ground
values. -/
theorem seen_of_holds {arity : Name → MetaArity S} {E B : Frame S} (u : Assignment E.arity B.arity)
    (row : ℕ → Observation S E.arity) {s : Store (Ground S)} (distinct : s.Distinct)
    (rows : ∀ o v, (o, v) ∈ s.occurrences → instantiateObservation u (row o) = includeObs B.arity v)
    (opening : Observation S arity → Observation S E.arity) :
    ∀ (patterns : List (Observation S arity)) (vs : List (Ground S)) (seen : List (Finset ℕ)),
      List.Forall₂ (fun q v => instantiateObservation u (opening q) = includeObs B.arity v) patterns vs →
      patterns.length = seen.length →
      (∀ q ∈ (patterns.map opening).zip seen,
        RuleSyntax.matchesAt (Frames.contextual S) (a := E) (b := B) u row s.ids.toFinset q.1 = q.2) →
      seen = vs.map fun v => ((lowerStore s).carrying (lowerGround v)).toFinset
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, related, _, _ => by simp at related
  | _ :: _, [], _, related, _, _ => by simp at related
  | [], [], _ :: _, _, lengths, _ => by simp at lengths
  | _ :: _, _ :: _, [], _, lengths, _ => by simp at lengths
  | p :: ps, v :: vs, x :: xs, related, lengths, holds => by
      obtain ⟨head, tail⟩ := List.forall₂_cons.mp related
      have first := holds (opening p, x) (by simp)
      rw [matchesAt_eq u row distinct rows head, ← lowerStore_carrying] at first
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨first.symm, seen_of_holds u row distinct rows opening ps vs xs tail (Nat.succ.inj lengths)
        (fun q inside => holds q (by simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ inside))⟩

/-- **Every step at declaration frames, with any extension and any fresh opening, is a firing of the
evaluator on the translated program**, with the same rule, the same taken and read occurrences and the
same seen sets. -/
theorem firing_of_admits (P : List (NamedRule S Name)) (checked : ∀ d ∈ P, d.Checked)
    (ranged : ∀ d ∈ P, d.Ranged) (F : Frame S) (s : Store (Ground S)) (wf : s.WellFormed) (f : DeclFiring P F)
    (admitted : f.Admits (Frames.contextual S) (declState F s)) :
    ∃ (d : NamedRule S Name) (m : Match (Closed (RawHead S)) (Subst Name (Raw S))) (made : List (Ground S)),
      d ∈ P ∧ f.rule = d.rule ∧ (d.translate, m) ∈ firings matcher (P.map NamedRule.translate) (lowerStore s) ∧
      m.taken = f.selection.taken ∧ m.read = f.selection.read ∧ m.seen = f.seen ∧
      m.made = made.map lowerGround ∧ made.length = f.selection.made.length ∧
      DeclReadsAs (f.result (Frames.contextual S) (declState F s)) (publishGround s f.selection.taken made f.selection.made) := by
  obtain ⟨rule, occurrence, ext, opening, selection, seen⟩ := f
  obtain ⟨d, inP, rfl⟩ := List.mem_map.mp (RuleSyntax.Program.mem_ofList.mp ⟨occurrence.1, occurrence.2⟩)
  have dChecked := checked d inP
  have dRanged := ranged d inP
  set f : DeclFiring P F := ⟨d.rule, occurrence, ext, opening, selection, seen⟩ with fdef
  obtain ⟨shapes, enabled, ⟨B, u, solved⟩, entails⟩ := admitted
  obtain ⟨_, takenNodup, _, takeLen, readLen, produceLen, collectLen⟩ := id shapes
  have takenPresent : ∀ o ∈ selection.taken, o ∈ s.ids := fun o member =>
    List.mem_toFinset.mp (enabled.taken_subset (by simpa [Selection.commit] using member))
  have readPresent : ∀ o ∈ selection.read, o ∈ s.ids := fun o member =>
    List.mem_toFinset.mp (enabled.kept_subset (by simpa [Selection.commit] using member))
  obtain ⟨xsG, xsIds, xsGIn⟩ := Store.lift_ids selection.taken takenPresent
  obtain ⟨ysG, ysIds, ysGIn⟩ := Store.lift_ids selection.read readPresent
  have xsLength : f.rule.body.take.length = xsG.length := by
    rw [takeLen]
    change selection.taken.length = _
    rw [← xsIds, List.length_map]
  have ysLength : f.rule.body.read.length = ysG.length := by
    rw [readLen]
    change selection.read.length = _
    rw [← ysIds, List.length_map]
  obtain ⟨takeSolved, readSolved, tellSolved⟩ :=
    (models_information f wf.1 xsG ysG xsIds ysIds xsGIn ysGIn xsLength ysLength u).mp solved
  have inTerms : ∀ t ∈ d.premises ++ d.grounded, t ∈ d.rule.terms := by
    intro t member
    change t ∈ d.body.take ++ d.body.read ++ d.body.tell.map Prod.fst ++ d.body.tell.map Prod.snd ++
      d.body.checks.flatMap RuleSyntax.checkTerms ++ d.body.produce ++ d.collect
    simp only [NamedRule.premises, NamedRule.grounded, List.mem_append] at member ⊢
    tauto
  have premiseChecked : ∀ t ∈ d.premises, ∃ q, lowerObs t = some q ∧ q.inputCheck = true :=
    fun t member => dChecked t (inTerms t (List.mem_append_left _ member))
  have groundedChecked : ∀ t ∈ d.grounded, ∃ q, lowerObs t = some q ∧ q.inputCheck = true :=
    fun t member => dChecked t (inTerms t (List.mem_append_right _ member))
  -- the local assignment and its ground bodies
  set h : Assignment d.arity B.arity := Assignment.compose u opening with hdef
  have opened : ∀ t, instantiateObservation u (instantiateObservation opening t) = instantiateObservation h t :=
    fun t => instantiateObservation_comp opening u t
  set g : GroundAssignment d.arity := fun n => strip (h n) with gdef
  have premiseValue : ∀ p ∈ d.premises, ∀ v, instantiateObservation u (instantiateObservation opening p) =
      includeObs B.arity v → groundValue g p = some v := by
    intro p member v solvedP
    obtain ⟨q, lowered, _⟩ := premiseChecked p member
    exact readback_value_intrinsic h lowered ((opened p).symm.trans solvedP)
  have xsValued : List.Forall₂ (fun p x => groundValue g p = some x.2) d.body.take xsG :=
    forall₂_imp_mem takeSolved fun p member x solvedP =>
      premiseValue p (List.mem_append_left _ member) x.2 solvedP
  have ysValued : List.Forall₂ (fun p x => groundValue g p = some x.2) d.body.read ysG :=
    forall₂_imp_mem readSolved fun p member y solvedP =>
      premiseValue p (List.mem_append_right _ member) y.2 solvedP
  have agreeLocal : ∀ q ∈ d.premises, ∀ n ∈ support q.2.2, h n = patch h g n := by
    intro q member n inside
    obtain ⟨p, lowered, pChecked⟩ := premiseChecked q member
    rcases List.mem_append.mp member with taken | read
    · obtain ⟨x, valued, solvedQ⟩ := forall₂_pair xsValued takeSolved q taken
      exact agrees_on_premise h g lowered pChecked valued ((opened q).symm.trans solvedQ) n inside
    · obtain ⟨y, valued, solvedQ⟩ := forall₂_pair ysValued readSolved q read
      exact agrees_on_premise h g lowered pChecked valued ((opened q).symm.trans solvedQ) n inside
  have premiseDefined : ∀ q ∈ d.premises, ∀ n ∈ support q.2.2, (g n).isSome := by
    intro q member n inside
    rcases List.mem_append.mp member with taken | read
    · obtain ⟨x, valued, _⟩ := forall₂_pair xsValued xsValued q taken
      exact groundValue_support g valued n inside
    · obtain ⟨y, valued, _⟩ := forall₂_pair ysValued ysValued q read
      exact groundValue_support g valued n inside
  -- the evaluator accepts the premises at the trees of the ground bodies
  set σ : Subst Name (Raw S) := lowerAssign g with σdef
  have rawSolved : ∀ (patterns : List (Observation S d.arity)) (xs : List (ℕ × Ground S)),
      (∀ p ∈ patterns, p ∈ d.premises) → List.Forall₂ (fun p x => groundValue g p = some x.2) patterns xs →
      List.Forall₂ (fun p x => action.E (action.apply σ p) (semantics.embed x.2)) (patterns.map translateTerm)
        (xs.map fun x => (x.1, lowerGround x.2)) := by
    intro patterns xs inside related
    induction related with
    | nil => exact .nil
    | @cons p x ps rest head _ ih =>
        obtain ⟨q, lowered, qChecked⟩ := premiseChecked p (inside p List.mem_cons_self)
        exact .cons (fragment_solves (translateTerm_val lowered qChecked) (lowerObs_value g lowered head))
          (ih fun p' member => inside p' (List.mem_cons_of_mem _ member))
  have lowerIn : ∀ (xs : List (ℕ × Ground S)), (∀ x ∈ xs, x ∈ s.occurrences) →
      ∀ x ∈ xs.map (fun x => (x.1, lowerGround x.2)), x ∈ (lowerStore s).occurrences := by
    intro xs inside x member
    obtain ⟨⟨o, v⟩, vMember, rfl⟩ := List.mem_map.mp member
    exact mem_lowerStore.mpr ⟨v, inside _ vMember, rfl⟩
  have xsRawIds : (xsG.map fun x => (x.1, lowerGround x.2)).map Prod.fst = selection.taken := by
    rw [List.map_map]
    exact xsIds
  have ysRawIds : (ysG.map fun x => (x.1, lowerGround x.2)).map Prod.fst = selection.read := by
    rw [List.map_map]
    exact ysIds
  obtain ⟨m₁, takes⟩ := semantics.attemptAll_take_complete (d.body.take.map translateTerm) (Match.start matcher)
    (xsG.map fun x => (x.1, lowerGround x.2)) σ
    (by simpa [Match.start, xsRawIds] using takenNodup) (by simp [Match.start])
    (semantics.denotes_empty σ) (rawSolved _ _ (fun p member => List.mem_append_left _ member) xsValued)
  have denoted₁ : semantics.Denotes m₁.bindings σ :=
    (semantics.attemptAll_denotes .take _ _ m₁ _ takes σ).mpr
      ⟨semantics.denotes_empty σ, rawSolved _ _ (fun p member => List.mem_append_left _ member) xsValued⟩
  obtain ⟨takenEq, readEq₁, seenEq₁, madeEq₁, _, _⟩ := attemptAll_take _ _ m₁ _ takes
  simp only [Match.start, List.nil_append] at takenEq readEq₁ seenEq₁ madeEq₁
  obtain ⟨m₂, reads⟩ := semantics.attemptAll_read_complete (d.body.read.map translateTerm) m₁
    (ysG.map fun x => (x.1, lowerGround x.2)) σ
    (by
      intro o member taken
      rw [takenEq, xsRawIds] at taken
      rw [ysRawIds] at member
      exact Finset.disjoint_left.mp enabled.apart (List.mem_toFinset.mpr taken) (List.mem_toFinset.mpr member))
    denoted₁ (rawSolved _ _ (fun p member => List.mem_append_right _ member) ysValued)
  obtain ⟨readEq₂, takenEq₂, seenEq₂, madeEq₂, _⟩ := attemptAll_read _ m₁ m₂ _ reads
  set θ := m₂.bindings with θdef
  have denoted₂ : semantics.Denotes θ σ :=
    (semantics.attemptAll_denotes .read _ _ m₂ _ reads σ).mpr
      ⟨denoted₁, rawSolved _ _ (fun p member => List.mem_append_right _ member) ysValued⟩
  -- the bindings assign every metavariable of the premises
  have selfRead := (semantics.attemptAll_denotes .read _ m₁ m₂ _ reads θ).mp (fun _ _ assigned => assigned)
  have selfTake := (semantics.attemptAll_denotes .take _ _ m₁ _ takes θ).mp selfRead.1
  have bound : ∀ q ∈ d.premises, ∀ n ∈ support q.2.2, (θ n).isSome := by
    intro q member n inside
    obtain ⟨p, lowered, pChecked⟩ := premiseChecked q member
    have located := translateTerm_val lowered pChecked
    rcases List.mem_append.mp member with taken | read
    · obtain ⟨x, solvedQ, _⟩ := forall₂_pair (List.forall₂_map_left_iff.mp selfTake.2)
        (List.forall₂_map_left_iff.mp selfTake.2) q taken
      exact Pattern.inst_bound θ p (by rw [fragment_solved solvedQ located]; rfl) n
        ((lowerObs_vars lowered n).mpr inside)
    · obtain ⟨x, solvedQ, _⟩ := forall₂_pair (List.forall₂_map_left_iff.mp selfRead.2)
        (List.forall₂_map_left_iff.mp selfRead.2) q read
      exact Pattern.inst_bound θ p (by rw [fragment_solved solvedQ located]; rfl) n
        ((lowerObs_vars lowered n).mpr inside)
  -- every grounded term takes its ground value, at the declaration frame and in the machine
  have groundedValue : ∀ t ∈ d.grounded, ∃ v, groundValue g t = some v ∧
      instantiateObservation u (instantiateObservation opening t) = includeObs B.arity v ∧
      matcher.instantiate θ (translateTerm t) = some (lowerGround v) := by
    intro t member
    have defined : ∀ n ∈ support t.2.2, (g n).isSome := by
      intro n inside
      obtain ⟨q, qMember, qInside⟩ := dRanged t member n inside
      exact premiseDefined q qMember n qInside
    obtain ⟨v, valued⟩ := Option.isSome_iff_exists.mp (groundValue_isSome g defined)
    obtain ⟨q, lowered, qChecked⟩ := groundedChecked t member
    refine ⟨v, valued, (opened t).trans (solved_value h g (fun n inside => ?_) valued),
      matcher_value lowered qChecked (fun n inside => ?_) valued⟩
    · obtain ⟨q', qMember, qInside⟩ := dRanged t member n inside
      exact agreeLocal q' qMember n qInside
    · obtain ⟨q', qMember, qInside⟩ := dRanged t member n inside
      obtain ⟨b, assigned⟩ := Option.isSome_iff_exists.mp (bound q' qMember n qInside)
      rw [assigned]
      exact (denoted₂ n b assigned).symm
  -- the determinate goals pass
  have tellMember : ∀ e ∈ d.body.tell, e.1 ∈ d.grounded ∧ e.2 ∈ d.grounded := by
    intro e member
    simp only [NamedRule.grounded, List.mem_append, List.mem_map]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨e, member, rfl⟩))), Or.inl (Or.inl (Or.inl (Or.inr ⟨e, member, rfl⟩)))⟩
  have tellsAgree : ∀ e ∈ d.translate.body.tell, agree matcher θ e.1 e.2 = true := by
    intro e member
    change e ∈ d.body.tell.map _ at member
    obtain ⟨e₀, e₀Member, rfl⟩ := List.mem_map.mp member
    obtain ⟨v₁, _, decl₁, machine₁⟩ := groundedValue e₀.1 (tellMember e₀ e₀Member).1
    obtain ⟨v₂, _, decl₂, machine₂⟩ := groundedValue e₀.2 (tellMember e₀ e₀Member).2
    have equal := (decl₁.symm.trans (tellSolved e₀ e₀Member)).trans decl₂
    cases includeObs_injective _ equal
    simp [agree, machine₁, machine₂]
  have holds := entails B u solved
  have checksPass : ∀ c ∈ d.translate.body.checks, passes matcher (lowerStore s) θ c = true := by
    intro c member
    change c ∈ d.body.checks.map _ at member
    obtain ⟨c₀, c₀Member, rfl⟩ := List.mem_map.mp member
    refine (checkHolds_iff (arity := d.arity) u (f.row (Frames.contextual S) (declState F s)) wf.1
      (fun o v inside => row_value f wf.1 u inside) (instantiateObservation opening) θ c₀ ?_).mp
      (holds.1 _ (by
        change _ ∈ d.body.checks.map _
        exact List.mem_map.mpr ⟨c₀, c₀Member, rfl⟩))
    intro t inside
    have grounded : t ∈ d.grounded := by
      simp only [NamedRule.grounded, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨c₀, c₀Member, inside⟩))
    obtain ⟨v, _, decl, machine⟩ := groundedValue t grounded
    exact ⟨v, decl, machine⟩
  obtain ⟨csG, csValued⟩ := values_exist g d.collect (fun t member =>
    (groundedValue t (List.mem_append_left _ (List.mem_append_right _ member))).imp fun _ found => found.1)
  obtain ⟨wsG, wsValued⟩ := values_exist g d.body.produce (fun t member =>
    (groundedValue t (List.mem_append_right _ member)).imp fun _ found => found.1)
  have machineList : ∀ (ts : List (Observation S d.arity)) (vs : List (Ground S)), (∀ t ∈ ts, t ∈ d.grounded) →
      List.Forall₂ (fun t v => groundValue g t = some v) ts vs →
      List.Forall₂ (fun t w => matcher.instantiate θ t = some w) (ts.map translateTerm) (vs.map lowerGround) := by
    intro ts vs inside related
    induction related with
    | nil => exact .nil
    | @cons t v ts' vs' head _ ih =>
        obtain ⟨v', valued, _, machine⟩ := groundedValue t (inside t List.mem_cons_self)
        rw [head] at valued
        cases Option.some.inj valued
        exact .cons machine (ih fun t' member => inside t' (List.mem_cons_of_mem _ member))
  have csRel := machineList d.collect csG (fun t member => List.mem_append_left _ (List.mem_append_right _ member))
    csValued
  have wsRel := machineList d.body.produce wsG (fun t member => List.mem_append_right _ member) wsValued
  let m := Match.record m₂ ((csG.map lowerGround).map fun w => ((lowerStore s).carrying w).toFinset)
    (wsG.map lowerGround)
  have dets : applyAll matcher (lowerStore s) (determinates d.translate) m₂ = some m :=
    (applyAll_determinates_iff (lowerStore s) d.translate m₂ m).mpr
      ⟨tellsAgree, checksPass, _, _, csRel, wsRel, rfl⟩
  have found : (d.translate, m) ∈ firings matcher (P.map NamedRule.translate) (lowerStore s) :=
    (mem_firings _ _ d.translate m).mpr ⟨List.mem_map_of_mem inP, (mem_solve_goals _ d.translate m).mpr
      ⟨_, _, m₁, m₂, lowerIn xsG xsGIn, lowerIn ysG ysGIn, takes, reads, dets⟩⟩
  -- every solution of the information takes the ground values on the grounded terms
  have solvedValues : ∀ (B' : Frame S) (u' : Assignment ((RuleSyntax.Contextual.declarations S).target ext).arity B'.arity),
      (Frames.contextual S).Models u' (f.information (Frames.contextual S) (declState F s)) →
      ∀ t ∈ d.grounded, ∀ v, groundValue g t = some v →
        instantiateObservation u' (instantiateObservation opening t) = includeObs B'.arity v := by
    intro B' u' solved' t member v valued
    obtain ⟨takeSolved', readSolved', _⟩ :=
      (models_information f wf.1 xsG ysG xsIds ysIds xsGIn ysGIn xsLength ysLength u').mp solved'
    refine (instantiateObservation_comp opening u' t).trans (solved_value _ g (fun n inside => ?_) valued)
    obtain ⟨q, qMember, qInside⟩ := dRanged t member n inside
    obtain ⟨p, lowered, pChecked⟩ := premiseChecked q qMember
    rcases List.mem_append.mp qMember with taken | read
    · obtain ⟨x, valuedQ, solvedQ⟩ := forall₂_pair xsValued takeSolved' q taken
      exact agrees_on_premise _ g lowered pChecked valuedQ
        ((instantiateObservation_comp opening u' q).symm.trans solvedQ) n qInside
    · obtain ⟨y, valuedQ, solvedQ⟩ := forall₂_pair ysValued readSolved' q read
      exact agrees_on_premise _ g lowered pChecked valuedQ
        ((instantiateObservation_comp opening u' q).symm.trans solvedQ) n qInside
  have readsAs : DeclReadsAs (f.result (Frames.contextual S) (declState F s))
      (publishGround s selection.taken wsG selection.made) :=
    declReadsAs_result f wf.1 shapes
      (fun o member present => Finset.disjoint_left.mp enabled.fresh
        (by simpa [Selection.commit] using member) (List.mem_toFinset.mpr present)) wsG
      (by rw [← produceLen]; exact wsValued.length_eq)
      (fun B' u' solved' => forall₂_imp_mem wsValued fun t member v valued =>
        solvedValues B' u' solved' t (List.mem_append_right _ member) v valued)
  refine ⟨d, m, wsG, inP, rfl, found, ?_, ?_, ?_, ?_, by rw [← produceLen]; exact wsValued.length_eq.symm,
    readsAs⟩
  · change m₂.taken = selection.taken
    rw [takenEq₂, takenEq, xsRawIds]
  · change m₂.read = selection.read
    rw [readEq₂, readEq₁, List.nil_append, ysRawIds]
  · change m₂.seen ++ _ = seen
    rw [seenEq₂, seenEq₁, List.nil_append, List.map_map]
    symm
    exact seen_of_holds (arity := d.arity) u (f.row (Frames.contextual S) (declState F s)) wf.1
      (fun o v inside => row_value f wf.1 u inside) (instantiateObservation opening) d.collect csG seen
      (forall₂_imp_mem csValued fun t member v valued => by
        obtain ⟨v', valued', decl, _⟩ := groundedValue t (List.mem_append_left _ (List.mem_append_right _ member))
        rw [valued] at valued'
        cases Option.some.inj valued'
        exact decl) collectLen holds.2
  · change m₂.made ++ wsG.map lowerGround = _
    rw [madeEq₂, madeEq₁, List.nil_append]

end Completeness

/-! ## The exact correspondence -/

section Correspondence

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name]

omit [Inhabited S.Srt] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
theorem mem_checkTerms_map {T U : Type _} (f : T → U) {c : Check T} {t : U}
    (member : t ∈ RuleSyntax.checkTerms (c.map f)) : ∃ t₀ ∈ RuleSyntax.checkTerms c, t = f t₀ := by
  cases c with
  | equal l r =>
      simp only [Check.map, RuleSyntax.checkTerms, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨l, by simp [RuleSyntax.checkTerms], rfl⟩
      · exact ⟨r, by simp [RuleSyntax.checkTerms], rfl⟩
  | predicate q p =>
      simp only [Check.map, RuleSyntax.checkTerms, List.mem_singleton] at member
      exact ⟨p, by simp [RuleSyntax.checkTerms], member⟩
  | count p n =>
      simp only [Check.map, RuleSyntax.checkTerms, List.mem_singleton] at member
      exact ⟨p, by simp [RuleSyntax.checkTerms], member⟩

omit [Inhabited S.Srt] in
theorem mem_groundedTerms_translate {d : NamedRule S Name} {t : Fragment (RawHead S) Name}
    (member : t ∈ groundedTerms d.translate) : ∃ t₀ ∈ d.grounded, t = translateTerm t₀ := by
  unfold groundedTerms at member
  rcases List.mem_append.mp member with front | produced
  · rcases List.mem_append.mp front with front' | collected
    · rcases List.mem_append.mp front' with tells | checked
      · rcases List.mem_append.mp tells with lefts | rights
        · obtain ⟨e, eMember, rfl⟩ := List.mem_map.mp lefts
          change e ∈ d.body.tell.map _ at eMember
          obtain ⟨e₀, e₀Member, rfl⟩ := List.mem_map.mp eMember
          exact ⟨e₀.1, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) e₀Member)))), rfl⟩
        · obtain ⟨e, eMember, rfl⟩ := List.mem_map.mp rights
          change e ∈ d.body.tell.map _ at eMember
          obtain ⟨e₀, e₀Member, rfl⟩ := List.mem_map.mp eMember
          exact ⟨e₀.2, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) e₀Member)))), rfl⟩
      · obtain ⟨c, cMember, inside⟩ := List.mem_flatMap.mp checked
        change c ∈ d.body.checks.map _ at cMember
        obtain ⟨c₀, c₀Member, rfl⟩ := List.mem_map.mp cMember
        obtain ⟨t₀, t₀Member, rfl⟩ := mem_checkTerms_map translateTerm inside
        exact ⟨t₀, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨c₀, c₀Member, t₀Member⟩))), rfl⟩
    · change t ∈ d.collect.map _ at collected
      obtain ⟨t₀, t₀Member, rfl⟩ := List.mem_map.mp collected
      exact ⟨t₀, List.mem_append_left _ (List.mem_append_right _ t₀Member), rfl⟩
  · change t ∈ d.body.produce.map _ at produced
    obtain ⟨t₀, t₀Member, rfl⟩ := List.mem_map.mp produced
    exact ⟨t₀, List.mem_append_right _ t₀Member, rfl⟩

omit [Inhabited S.Srt] in
/-- **Range restriction at declaration frames gives range restriction in the derived machine**: after
its premises match, at any values, every other term of a translated rule of the checked fragment
instantiates. -/
theorem ranged_translate (d : NamedRule S Name) (checked : d.Checked) (ranged : d.Ranged) :
    RangeRestricted matcher d.translate := by
  rintro θ ⟨xs, ys, m₁, m₂, takes, reads, rfl⟩ t member
  obtain ⟨t₀, t₀Member, rfl⟩ := mem_groundedTerms_translate member
  have inTerms : ∀ t ∈ d.premises ++ d.grounded, t ∈ d.rule.terms := by
    intro t member
    change t ∈ d.body.take ++ d.body.read ++ d.body.tell.map Prod.fst ++ d.body.tell.map Prod.snd ++
      d.body.checks.flatMap RuleSyntax.checkTerms ++ d.body.produce ++ d.collect
    simp only [NamedRule.premises, NamedRule.grounded, List.mem_append] at member ⊢
    tauto
  obtain ⟨q, lowered, qChecked⟩ := checked t₀ (inTerms t₀ (List.mem_append_right _ t₀Member))
  obtain ⟨tree, inner, shape⟩ := lowerObs_some lowered
  have selfRead := (semantics.attemptAll_denotes .read _ m₁ m₂ ys reads m₂.bindings).mp
    (fun _ _ assigned => assigned)
  have selfTake := (semantics.attemptAll_denotes .take _ _ m₁ xs takes m₂.bindings).mp selfRead.1
  -- every metavariable of a premise has a body in scope of its parameters
  have premiseScoped : ∀ p ∈ d.premises, ∀ pp, lowerObs p = some pp → pp.AssignmentsScoped m₂.bindings := by
    intro p member pp pLowered
    obtain ⟨pp', pLowered', ppChecked⟩ := checked p (inTerms p (List.mem_append_left _ member))
    rw [pLowered] at pLowered'
    cases Option.some.inj pLowered'
    have located := translateTerm_val pLowered ppChecked
    rcases List.mem_append.mp member with taken | read
    · obtain ⟨x, solvedP, _⟩ := forall₂_pair (List.forall₂_map_left_iff.mp selfTake.2)
        (List.forall₂_map_left_iff.mp selfTake.2) p taken
      exact Pattern.inst_assignments_scoped (fragment_solved solvedP located)
    · obtain ⟨x, solvedP, _⟩ := forall₂_pair (List.forall₂_map_left_iff.mp selfRead.2)
        (List.forall₂_map_left_iff.mp selfRead.2) p read
      exact Pattern.inst_assignments_scoped (fragment_solved solvedP located)
  have bodies : ∀ o ∈ occurrences tree, ∃ body, m₂.bindings o.name = some body ∧
      GSLT.LanguageDef.SignatureIndexedABT.Term.supportedAt o.arity body = true := by
    intro o member
    have nSupport : o.name ∈ support t₀.2.2 := (lowerPat_names t₀.2.2 tree inner o.name).mp ⟨o, member, rfl⟩
    obtain ⟨p, pMember, pInside⟩ := ranged t₀ t₀Member o.name nSupport
    obtain ⟨pp, pLowered, _⟩ := checked p (inTerms p (List.mem_append_left _ pMember))
    obtain ⟨ptree, pInner, pShape⟩ := lowerObs_some pLowered
    obtain ⟨o', o'Member, o'Name⟩ := (lowerPat_names p.2.2 ptree pInner o.name).mpr pInside
    have scopedBody := premiseScoped p pMember pp pLowered o' (by
      rw [pShape]
      exact Finset.mem_union_left _ ((mem_occurrences ptree o').mp o'Member))
    obtain ⟨body, assigned, _, bodyScoped⟩ := scopedBody
    refine ⟨body, o'Name ▸ assigned, ?_⟩
    rw [lowerPat_arity t₀.2.2 tree inner o member, ← o'Name, ← lowerPat_arity p.2.2 ptree pInner o' o'Member]
    exact bodyScoped
  obtain ⟨r, applied, inScope⟩ := lowerPat_inst_scoped m₂.bindings t₀.2.2 tree inner bodies
  have instantiated : q.inst m₂.bindings = some (.node (.inr (t₀.1, t₀.2.1)) (.cons t₀.1.length r .nil)) := by
    rw [shape]
    apply (Pattern.inst_iff _ _ _).mpr
    refine ⟨by simp [TreePat.inst, TreePatFields.inst, applied], ?_⟩
    simp [GSLT.LanguageDef.SignatureIndexedABT.Term.supportedAt, GSLT.LanguageDef.SignatureIndexedABT.Term.Fields.supportedAt, inScope]
  have closed : GSLT.LanguageDef.SignatureIndexedABT.Term.supportedAt 0
      (.node (.inr (t₀.1, t₀.2.1)) (.cons t₀.1.length r .nil) : Raw S) = true := by
    simp [GSLT.LanguageDef.SignatureIndexedABT.Term.supportedAt, GSLT.LanguageDef.SignatureIndexedABT.Term.Fields.supportedAt, inScope]
  simp [matcher, translateTerm_val lowered qChecked, ContextualSemantics.instOf, instantiated, closed]

omit [Inhabited S.Srt] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
/-- A state at declaration frames with solvable knowledge reads as at most one ground store, up to
the order of occurrences. -/
theorem declReadsAs_unique {st : RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ} {first second : Store (Ground S)}
    (solvable : ∃ (B : Frame S) (u : Assignment st.frame.arity B.arity),
      (Frames.contextual S).Models (a := st.frame) (b := B) u st.knowledge)
    (one : DeclReadsAs st first) (two : DeclReadsAs st second) : Store.SameOccurrences first second := by
  obtain ⟨B, u, solved⟩ := solvable
  refine ⟨one.1, two.1, one.2.1.symm.trans two.2.1, ?_⟩
  intro o member
  have present : o ∈ st.present := by rw [one.2.1]; exact List.mem_toFinset.mpr member
  obtain ⟨a, va, ea⟩ := one.2.2 B u solved o present
  obtain ⟨b, vb, eb⟩ := two.2.2 B u solved o present
  rw [va, vb, includeObs_injective _ (ea.symm.trans eb)]

omit [Inhabited S.Srt] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
theorem declReadsAs_of_same {st : RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ} {first second : Store (Ground S)}
    (reads : DeclReadsAs st first) (same : Store.SameOccurrences first second) : DeclReadsAs st second := by
  refine ⟨same.2.1, reads.2.1.trans same.2.2.1, ?_⟩
  intro B u solved o present
  obtain ⟨a, value, equal⟩ := reads.2.2 B u solved o present
  have member : o ∈ first.ids := List.mem_toFinset.mp (reads.2.1 ▸ present)
  exact ⟨a, (same.2.2.2 o member).symm.trans value, equal⟩

omit [Inhabited S.Srt] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
theorem lowerStore_same {first second : Store (Ground S)} :
    Store.SameOccurrences (lowerStore first) (lowerStore second) ↔ Store.SameOccurrences first second := by
  simp only [Store.SameOccurrences, lowerStore_distinct, lowerStore_ids, lowerStore_valueOf]
  constructor
  · rintro ⟨d₁, d₂, ids, values⟩
    exact ⟨d₁, d₂, ids, fun o member => Option.map_injective lowerGround_injective (values o member)⟩
  · rintro ⟨d₁, d₂, ids, values⟩
    exact ⟨d₁, d₂, ids, fun o member => by rw [values o member]⟩

/-- **The exact correspondence of steps**: on ground stores, a step at declaration frames of a program
of the checked fragment (any extension, any fresh opening) is a step of the step theory of the derived
machine on the lowered stores, and every step of the latter between lowered stores is one at
declaration frames. -/
theorem declStep_iff (P : List (NamedRule S Name)) (checked : ∀ d ∈ P, d.Checked)
    (ranged : ∀ d ∈ P, d.Ranged) (F : Frame S) (s s' : Store (Ground S)) (wf : s.WellFormed) :
    DeclStep P F s s' ↔
      (semantics (Name := Name)).GroundStep (P.map NamedRule.translate) (lowerStore s) (lowerStore s') := by
  have lowWf : (lowerStore s).WellFormed := (lowerStore_wellFormed s).mpr wf
  have allRanged : ∀ r ∈ P.map NamedRule.translate, RangeRestricted matcher r := by
    intro r member
    obtain ⟨d, inP, rfl⟩ := List.mem_map.mp member
    exact ranged_translate d (checked d inP) (ranged d inP)
  rw [semantics.groundStep_iff _ _ _ lowWf.1 allRanged]
  constructor
  · rintro ⟨f, admitted, reads⟩
    obtain ⟨d, m, made, _, _, found, takenEq, _, _, madeEq, madeLength, readsMade⟩ :=
      firing_of_admits P checked ranged F s wf f admitted
    refine ⟨(d.translate, m), found, f.selection.made, admitted.1.2.2.1, ?_, ?_, ?_⟩
    · intro o member present
      rw [lowerStore_ids] at present
      exact Finset.disjoint_left.mp admitted.2.1.fresh (by simpa [Selection.commit] using member)
        (List.mem_toFinset.mpr present)
    · change f.selection.made.length = m.made.length
      rw [madeEq, List.length_map, madeLength]
    · change Store.SameOccurrences (publishWith (lowerStore s) m f.selection.made) (lowerStore s')
      rw [lowerStore_publish s m made madeEq, takenEq]
      exact lowerStore_same.mpr
        (declReadsAs_unique (st := f.result (Frames.contextual S) (declState F s)) admitted.2.2.1 readsMade reads)
  · rintro ⟨⟨r, m⟩, found, ids, nodup, fresh, length, same⟩
    obtain ⟨d, _, occurrence, made, rfl, madeEq, admitted, readsMade, _⟩ :=
      admits_of_firing P checked ranged F s wf found ids nodup (by rwa [lowerStore_ids] at fresh) length
    refine ⟨_, admitted, declReadsAs_of_same readsMade ?_⟩
    rw [← lowerStore_same, ← lowerStore_publish s m made madeEq]
    exact same

/-- **A firing of the evaluator is a step at declaration frames with the canonical opening**, to the
ground store whose lowering it publishes. -/
theorem canonical_step_of_firing (P : List (NamedRule S Name)) (checked : ∀ d ∈ P, d.Checked)
    (ranged : ∀ d ∈ P, d.Ranged) (F : Frame S) (s : Store (Ground S)) (wf : s.WellFormed)
    {r : Derivation.Rule (Fragment (RawHead S) Name)} {m : Match (Closed (RawHead S)) (Subst Name (Raw S))}
    (found : (r, m) ∈ firings matcher (P.map NamedRule.translate) (lowerStore s)) :
    ∃ (d : NamedRule S Name) (_ : d ∈ P) (occurrence : (declProgram P).Occurrences d.rule) (s' : Store (Ground S)),
      r = d.translate ∧ publish (lowerStore s) m = lowerStore s' ∧
      (RuleSyntax.Contextual.canonical (F := F) d.rule occurrence
          ⟨m.taken, m.read, freshIds s m.made.length⟩ m.seen).Admits (Frames.contextual S) (declState F s) ∧
      DeclReadsAs ((RuleSyntax.Contextual.canonical (F := F) d.rule occurrence
          ⟨m.taken, m.read, freshIds s m.made.length⟩ m.seen).result (Frames.contextual S) (declState F s)) s' ∧
      ∀ n, (∃ q ∈ d.premises, n ∈ support q.2.2) → ∃ b : Term S (d.arity n).1 (d.arity n).2,
        m.bindings n = some (lowerTerm b) ∧
        ∀ (B : Frame S) (u : Assignment (RuleSyntax.Contextual.extend S F d.locals).arity B.arity),
          (Frames.contextual S).Models u ((RuleSyntax.Contextual.canonical (F := F) d.rule occurrence
            ⟨m.taken, m.read, freshIds s m.made.length⟩ m.seen).information (Frames.contextual S) (declState F s)) →
          u (.inr n) = Rigid.includeTerm B.arity b := by
  have lowWf : (lowerStore s).WellFormed := (lowerStore_wellFormed s).mpr wf
  have ids : freshIds (lowerStore s) m.made.length = freshIds s m.made.length := rfl
  obtain ⟨d, inP, occurrence, made, rfl, madeEq, admitted, readsMade, bound⟩ :=
    admits_of_firing P checked ranged F s wf found (freshIds s m.made.length) (freshIds_nodup s _)
      (by rw [← lowerStore_ids, ← ids]; exact freshIds_fresh lowWf _) (by simp [freshIds])
  refine ⟨d, inP, occurrence, publishGround s m.taken made (freshIds s m.made.length), rfl, ?_, admitted, readsMade,
    bound⟩
  rw [publish_eq_publishWith, ids, lowerStore_publish s m made madeEq]

/-- **A step at declaration frames is found by the evaluator.** -/
theorem firings_ne_nil_of_step (P : List (NamedRule S Name)) (checked : ∀ d ∈ P, d.Checked)
    (ranged : ∀ d ∈ P, d.Ranged) (F : Frame S) (s : Store (Ground S)) (wf : s.WellFormed) {s' : Store (Ground S)}
    (step : DeclStep P F s s') : firings matcher (P.map NamedRule.translate) (lowerStore s) ≠ [] := by
  obtain ⟨f, admitted, _⟩ := step
  obtain ⟨d, m, _, _, _, found, _⟩ := firing_of_admits P checked ranged F s wf f admitted
  intro none
  rw [none] at found
  cases found

end Correspondence

end Mettapedia.Machines.TIsa.Derivation.DeclarationFrames
