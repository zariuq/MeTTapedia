module

public import Mettapedia.Machines.TIsa.StoreInstructions.ContextualStepRefinement
public import Mettapedia.Machines.TIsa.Derivation.DeclarationFrames

/-!
# t-ISA execution refines the step at declaration frames

A program at declaration frames (`Derivation.DeclarationFrames.NamedRule`: rules declaring their
metavariables with their arities, over intrinsically scoped terms of a binding signature) compiles to
t-ISA through its translation into the checked fragment of contextual patterns over binding trees
(`NamedRule.translate`); a ground store compiles to the store of closed trees (`lowerStore`).

**The main theorem** (`program_refines_declaration_step`): one invocation of the compiled program
on a lowered ground store either

* FIRES: the store advances to the lowering of a ground store `s'`, and the firing is a step of
  `RuleSyntax.step (Frames.contextual S) ℕ (Contextual.declarations S)` from the ground state of `s`
  at the frame `F`, with the canonical opening: each metavariable of the rule is opened as its own new
  declaration of the extended frame, and the result reads as `s'`. In the same invocation the
  compiled program writes the firing's activation in a fresh frame of the machine
  (`ContextualFrames.Ledger.open`, `ContextualFrames.framedProgram`), and every live activation and
  the new one are resident and every two are apart. The two openings are one:
  each private slot of the activation is a metavariable whose binding is the tree of a ground body,
  and every solution of the step's information sends that metavariable's new declaration to the
  body;
* REFUSES: no step at declaration frames exists, with any extension and any fresh opening;
* is EXHAUSTED: a step at declaration frames exists and no unit is left.

It is `ContextualFrames.program_refines_contextual_step` composed with the exact correspondence of
steps `DeclarationFrames.declStep_iff`, whose range restriction is derived from the declaration-frame
one (`ranged_translate`).

**Scope.** The rules covered are those of the checked fragment (`NamedRule.Checked`): every
metavariable is applied to distinct bound variables, as many as its parameters, in every term,
premise or not; and they are range restricted (`NamedRule.Ranged`). The controls fire a rule with a
binder end to end (`Controls.binder_step_compiled`) and exhibit a rule outside the fragment, a
metavariable applied to a repeated variable, which has a step at declaration frames although its
translation has no firing (`Controls.repeated_outside`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.DeclarationSteps

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources (Subst)
open Interface (Frames)
open Interface.Frames (Frame)
open Derivation
open Derivation.ContextualLowering
open Derivation.ContextualSemantics (Fragment Closed action matcher semantics)
open Derivation.DeclarationFrames
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns (Pattern)
open ContextualFrames (Ledger CellTable firingLayout ruleNames framedProgram)
open ContextualActivations (Frames frameBytes openFrame)
open ActivationOpening (cellAt Celled argumentSlot)

variable {S : Signature} [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [Inhabited S.Srt]
  {Name : Type} [DecidableEq Name]

omit [Inhabited S.Srt] in
theorem mem_terms_translate {d : NamedRule S Name} {t : Fragment (RawHead S) Name}
    (member : t ∈ d.translate.terms) : ∃ t₀ : Observation S d.arity, t₀ ∈ d.rule.terms ∧ t = translateTerm t₀ := by
  unfold RuleSyntax.Rule.terms at member
  rcases List.mem_append.mp member with front | collected
  · rcases List.mem_append.mp front with front | produced
    · rcases List.mem_append.mp front with front | checked
      · rcases List.mem_append.mp front with front | rights
        · rcases List.mem_append.mp front with front | lefts
          · rcases List.mem_append.mp front with taken | read
            · change t ∈ d.body.take.map _ at taken
              obtain ⟨t₀, t₀Member, rfl⟩ := List.mem_map.mp taken
              exact ⟨t₀, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t₀Member))))), rfl⟩
            · change t ∈ d.body.read.map _ at read
              obtain ⟨t₀, t₀Member, rfl⟩ := List.mem_map.mp read
              exact ⟨t₀, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t₀Member))))), rfl⟩
          · obtain ⟨e, eMember, rfl⟩ := List.mem_map.mp lefts
            change e ∈ d.body.tell.map _ at eMember
            obtain ⟨e₀, e₀Member, rfl⟩ := List.mem_map.mp eMember
            exact ⟨e₀.1, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) e₀Member))))), rfl⟩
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
    · change t ∈ d.body.produce.map _ at produced
      obtain ⟨t₀, t₀Member, rfl⟩ := List.mem_map.mp produced
      exact ⟨t₀, List.mem_append_left _ (List.mem_append_right _ t₀Member), rfl⟩
  · change t ∈ d.collect.map _ at collected
    obtain ⟨t₀, t₀Member, rfl⟩ := List.mem_map.mp collected
    exact ⟨t₀, List.mem_append_right _ t₀Member, rfl⟩

omit [Inhabited S.Srt] [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq Name] in
theorem premise_or_grounded {d : NamedRule S Name} {t : Observation S d.arity} (member : t ∈ d.rule.terms) :
    t ∈ d.premises ∨ t ∈ d.grounded := by
  change t ∈ d.body.take ++ d.body.read ++ d.body.tell.map Prod.fst ++ d.body.tell.map Prod.snd ++
    d.body.checks.flatMap RuleSyntax.checkTerms ++ d.body.produce ++ d.collect at member
  simp only [NamedRule.premises, NamedRule.grounded, List.mem_append] at member ⊢
  tauto

omit [Inhabited S.Srt] in
/-- **The private slots of a firing's activation are metavariables of the rule's premises.** -/
theorem ruleNames_premise {d : NamedRule S Name} (checked : d.Checked) (ranged : d.Ranged) {name : Name}
    (member : name ∈ ruleNames d.translate) : ∃ q ∈ d.premises, name ∈ support q.2.2 := by
  obtain ⟨t, tMember, inNames⟩ := List.mem_flatMap.mp (List.mem_dedup.mp member)
  obtain ⟨t₀, t₀Member, rfl⟩ := mem_terms_translate tMember
  obtain ⟨p, located, occurs⟩ := ContextualFrames.mem_termNames inNames
  obtain ⟨q, lowered, qChecked⟩ := checked t₀ t₀Member
  rw [translateTerm_val lowered qChecked] at located
  cases located
  have inSupport := (lowerObs_vars lowered name).mp occurs
  rcases premise_or_grounded t₀Member with premise | grounded
  · exact ⟨t₀, premise, inSupport⟩
  · exact ranged t₀ grounded name inSupport

/-- **One invocation of the compiled program on a lowered ground store is one step at declaration
frames, with the canonical opening and the firing's activation opened in a fresh frame; or a verdict
that no step at declaration frames is possible; or a verdict that none can be paid for.** -/
theorem program_refines_declaration_step (cap : BitVec 32) (P : List (NamedRule S Name))
    (checked : ∀ d ∈ P, d.Checked) (ranged : ∀ d ∈ P, d.Ranged) (F : Frame S)
    (st : StoreInstructions.State (Closed (RawHead S)) (Subst Name (Raw S))) (s : Store (Ground S))
    (lowered : st.store = lowerStore s) (wf : s.WellFormed)
    (capped : st.store.occurrences.length ≤ cap.toNat)
    (funds : st.machine.spent.toNat ≤ st.machine.budget.toNat)
    (small : ∀ d ∈ P, d.body.take.length + d.body.read.length ≤ 8)
    (ledger : Ledger Name ℕ) (frames : ContextualActivations.Frames) (cells : SourceSyntax.Region)
    (stride : ℕ) (table : CellTable frames cells stride st.machine)
    (holds : ledger.Holds frames (cellAt (st.machine.regions cells).base.toNat) st.machine)
    (coherent : FrameWords.Coherent st.machine)
    (argument : st.machine.frame argumentSlot = BitVec.ofNat 64 (stride * ledger.fresh))
    (present : ∀ o ∈ st.store.ids, Celled cells st.machine o)
    (fits : ∀ d ∈ P, 8 * (frames.metadata + (ruleNames d.translate).length + d.body.read.length) ≤ stride)
    (ledgerFits : ∀ scope ∈ ledger.live, frameBytes frames (ledger.layouts scope) ≤ stride)
    (ledgerCells : ∀ scope ∈ ledger.live, ∀ name, Sum.inr name ∈ ledger.layouts scope →
      Celled cells st.machine name)
    (room : stride * ledger.fresh + stride ≤ (st.machine.regions frames.region).length.toNat) :
    (∃ (payload : Word) (after : StoreInstructions.State (Closed (RawHead S)) (Subst Name (Raw S)))
        (d : NamedRule S Name) (occurrence : (declProgram P).Occurrences d.rule)
        (m : Match (Closed (RawHead S)) (Subst Name (Raw S))) (s' : Store (Ground S)),
        execute matcher st (framedProgram cap frames cells (P.map NamedRule.translate)) = .returned .completed payload after ∧
        (d.translate, m) ∈ firings matcher (P.map NamedRule.translate) st.store ∧
        after.store = publish st.store m ∧ after.store = lowerStore s' ∧
        (RuleSyntax.Contextual.canonical (F := F) d.rule occurrence
            ⟨m.taken, m.read, freshIds s m.made.length⟩ m.seen).Admits (Frames.contextual S) (declState F s) ∧
        DeclReadsAs ((RuleSyntax.Contextual.canonical (F := F) d.rule occurrence
            ⟨m.taken, m.read, freshIds s m.made.length⟩ m.seen).result (Frames.contextual S) (declState F s)) s' ∧
        DeclStep P F s s' ∧
        after.machine.spent = st.machine.spent + 1 ∧ after.machine.budget = st.machine.budget ∧
        (∀ name ∈ ruleNames d.translate, ∃ b : Term S (d.arity name).1 (d.arity name).2,
          m.bindings name = some (lowerTerm b) ∧
          ∀ (B : Frame S) (u : Assignment (RuleSyntax.Contextual.extend S F d.locals).arity B.arity),
            (Frames.contextual S).Models u ((RuleSyntax.Contextual.canonical (F := F) d.rule occurrence
              ⟨m.taken, m.read, freshIds s m.made.length⟩ m.seen).information (Frames.contextual S) (declState F s)) →
            u (.inr name) = Rigid.includeTerm B.arity b) ∧
        ledger.fresh ∉ ledger.live ∧
        after.machine.memory = (openFrame frames (cellAt (st.machine.regions cells).base.toNat)
          (firingLayout d.translate m) ledger.fresh st.machine).memory ∧
        (ledger.open (firingLayout d.translate m)).Holds frames (cellAt (st.machine.regions cells).base.toNat)
          after.machine) ∨
    (∃ payload after, execute matcher st (framedProgram cap frames cells (P.map NamedRule.translate)) = .returned .refused payload after ∧
        after.store = st.store ∧ after.machine.spent = st.machine.spent ∧
        after.machine.memory = st.machine.memory ∧
        (∀ s', ¬ DeclStep P F s s') ∧ ledger.Holds frames (cellAt (st.machine.regions cells).base.toNat) after.machine) ∨
    (∃ payload after, execute matcher st (framedProgram cap frames cells (P.map NamedRule.translate)) = .returned .exhausted payload after ∧
        after.store = st.store ∧ after.machine.spent = st.machine.spent ∧
        after.machine.memory = st.machine.memory ∧
        st.machine.budget.toNat ≤ st.machine.spent.toNat ∧
        (∃ s', DeclStep P F s s') ∧ ledger.Holds frames (cellAt (st.machine.regions cells).base.toNat) after.machine) := by
  have lowWf : st.store.WellFormed := by rw [lowered]; exact (lowerStore_wellFormed s).mpr wf
  have allRanged : ∀ r ∈ P.map NamedRule.translate, RangeRestricted matcher r := by
    intro r member
    obtain ⟨d, inP, rfl⟩ := List.mem_map.mp member
    exact ranged_translate d (checked d inP) (ranged d inP)
  have allSmall : ∀ r ∈ P.map NamedRule.translate, r.body.take.length + r.body.read.length ≤ 8 := by
    intro r member
    obtain ⟨d, inP, rfl⟩ := List.mem_map.mp member
    simpa [NamedRule.translate, RuleInstance.map] using small d inP
  have allFits : ∀ r ∈ P.map NamedRule.translate,
      8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride := by
    intro r member
    obtain ⟨d, inP, rfl⟩ := List.mem_map.mp member
    simpa [NamedRule.translate, RuleInstance.map] using fits d inP
  rcases ContextualFrames.program_refines_contextual_step cap (P.map NamedRule.translate) st lowWf capped funds
      allSmall allRanged ledger frames cells stride table holds coherent argument present allFits ledgerFits
      ledgerCells room with
    ⟨payload, after, r, m, flowing, member, published, _, spent, budget, _, freshNot, memory, opened⟩ |
      ⟨payload, after, flowing, store, spent, memory, noStep, holds'⟩ |
      ⟨payload, after, flowing, store, spent, memory, broke, ⟨next, step⟩, holds'⟩
  · have found : (r, m) ∈ firings matcher (P.map NamedRule.translate) (lowerStore s) := lowered ▸ member
    obtain ⟨d, inP, occurrence, s', rfl, publishEq, admitted, reads, bound⟩ :=
      canonical_step_of_firing P checked ranged F s wf found
    exact .inl ⟨payload, after, d, occurrence, m, s', flowing, member, published, by rw [published, lowered, publishEq],
      admitted, reads, ⟨_, admitted, reads⟩, spent, budget,
      fun name inside => bound name (ruleNames_premise (checked d inP) (ranged d inP) inside), freshNot, memory,
      opened⟩
  · refine .inr (.inl ⟨payload, after, flowing, store, spent, memory, fun s' declStep => ?_, holds'⟩)
    have none := (semantics.firings_eq_nil_iff _ st.store lowWf allRanged).mpr noStep
    rw [lowered] at none
    exact firings_ne_nil_of_step P checked ranged F s wf declStep none
  · refine .inr (.inr ⟨payload, after, flowing, store, spent, memory, broke, ?_, holds'⟩)
    cases first : firings matcher (P.map NamedRule.translate) st.store with
    | nil => exact absurd step ((semantics.firings_eq_nil_iff _ st.store lowWf allRanged).mp first next)
    | cons f rest =>
        have found : (f.1, f.2) ∈ firings matcher (P.map NamedRule.translate) (lowerStore s) := by
          rw [← lowered, first]
          exact List.mem_cons_self
        obtain ⟨d, _, occurrence, s', _, _, admitted, reads, _⟩ := canonical_step_of_firing P checked ranged F s wf found
        exact ⟨s', _, admitted, reads⟩

/-! ## Controls -/

namespace Controls

/-- One sort, an abstraction binding one variable of it, and a constant. -/
inductive LamOp : Unit → Type
  | lam : LamOp ()
  | c : LamOp ()

instance (s : Unit) : DecidableEq (LamOp s) := fun a b => by
  cases a <;> cases b
  · exact isTrue rfl
  · exact isFalse (fun same => by cases same)
  · exact isFalse (fun same => by cases same)
  · exact isTrue rfl

/-- The binding signature of the controls. -/
abbrev lamSig : Signature where
  Srt := Unit
  Op := LamOp
  arity := fun {_} operator => match operator with
    | .lam => [([()], ())]
    | .c => []

instance : Inhabited lamSig.Srt := inferInstanceAs (Inhabited Unit)

instance : DecidableEq (Store (Closed (RawHead lamSig))) := @instDecidableEqStore _ inferInstance

/-- The abstraction, over any family of metavariables. -/
def lamOver {V : Type} {decl : V → MetaArity lamSig} {Γ : Ctx lamSig}
    (body : Term (signature lamSig decl) (() :: Γ) ()) : Term (signature lamSig decl) Γ () := by
  refine Term.op (Sum.inl LamOp.lam) ?_
  change Args (signature lamSig decl) [([()], ())] Γ
  exact .cons body .nil

/-- The constant, over any family of metavariables. -/
def constantOver {V : Type} {decl : V → MetaArity lamSig} {Γ : Ctx lamSig} : Term (signature lamSig decl) Γ () := by
  refine Term.op (Sum.inl LamOp.c) ?_
  change Args (signature lamSig decl) [] Γ
  exact .nil

/-- The abstraction of the signature. -/
def lamTerm {Γ : Ctx lamSig} (body : Term lamSig (() :: Γ) ()) : Term lamSig Γ () := by
  refine Term.op LamOp.lam ?_
  change Args lamSig [([()], ())] Γ
  exact .cons body .nil

/-! ### A rule with a binder, in the checked fragment -/

/-- Every metavariable of the first rule has one parameter. -/
abbrev unary : ℕ → MetaArity lamSig := fun _ => ([()], ())

/-- `?F[x]` at the context binding `x`. -/
def oneHole : Term (signature lamSig unary) [()] () := generator unary 0

/-- `?F[x]` at the context binding `y` within `x`. -/
def innerHole : Term (signature lamSig unary) [(), ()] () := by
  have hole : Term (signature lamSig unary) [()] () := generator unary 0
  exact rename (fun _ v => Var.succ v) hole

/-- `λx. ?F[x]`. -/
def underBinder : Observation lamSig unary := ⟨[], (), lamOver oneHole⟩

/-- `λx. λy. ?F[x]`. -/
def weakened : Observation lamSig unary := ⟨[], (), lamOver (lamOver innerHole)⟩

/-- **A rule with a binder at declaration frames**: `λx. ?F[x] ⟹ λx. λy. ?F[x]`. -/
def weakenRule : NamedRule lamSig ℕ := ⟨unary, ⟨[underBinder], [], [], [], [weakened]⟩, []⟩

/-- The closed `λx. x`. -/
def identity : Ground lamSig := ⟨[], (), lamTerm (.var .zero)⟩

/-- The closed `λx. λy. x`. -/
def constantK : Ground lamSig := ⟨[], (), lamTerm (lamTerm (.var (.succ .zero)))⟩

/-- One occurrence of `λx. x`. -/
def store : Store (Ground lamSig) := ⟨[(0, identity)], 1⟩

/-- One occurrence of `λx. λy. x`. -/
def store' : Store (Ground lamSig) := ⟨[(1, constantK)], 2⟩

/-- The frame with no declaration. -/
def emptyFrame : Frame lamSig := ⟨Empty, fun e => e.elim⟩

theorem weakenRule_checked : weakenRule.Checked := NamedRule.checked_of_checkedB (by decide)

theorem weakenRule_ranged : weakenRule.Ranged := by
  unfold NamedRule.Ranged
  decide

/-- **The evaluator finds one firing of the translated rule**: it publishes the lowering of
`λx. λy. x`, and its activation has one private slot, for `?F`. -/
theorem one_firing :
    (firings matcher [weakenRule.translate] (lowerStore store)).map (fun f => publish (lowerStore store) f.2) =
        [lowerStore store'] ∧
      (firings matcher [weakenRule.translate] (lowerStore store)).map (fun f => firingLayout f.1 f.2) =
        [[.inl 0]] :=
  ⟨by decide, by decide⟩

/-- **The rule with a binder steps at declaration frames**, consuming `λx. x` and making `λx. λy. x`. -/
theorem binder_step : DeclStep [weakenRule] emptyFrame store store' := by
  have checked : ∀ d ∈ [weakenRule], d.Checked := by simp [weakenRule_checked]
  have ranged : ∀ d ∈ [weakenRule], d.Ranged := by simp [weakenRule_ranged]
  obtain ⟨listed, _⟩ := one_firing
  cases first : firings matcher [weakenRule.translate] (lowerStore store) with
  | nil => simp [first] at listed
  | cons f rest =>
      have found : (f.1, f.2) ∈ firings matcher [weakenRule.translate] (lowerStore store) := by
        rw [first]
        exact List.mem_cons_self
      obtain ⟨d, _, occurrence, s', _, publishEq, admitted, reads, _⟩ :=
        canonical_step_of_firing [weakenRule] checked ranged emptyFrame store ⟨by decide, by decide⟩ found
      have value : publish (lowerStore store) f.2 ∈ [lowerStore store'] := by
        rw [← listed]
        exact List.mem_map.mpr ⟨f, by simp [first], rfl⟩
      rw [List.mem_singleton, publishEq] at value
      cases lowerStore_injective value
      exact ⟨_, admitted, reads⟩

/-- The machine of the controls of the step on terms with binders, on the lowered store. -/
def initial : StoreInstructions.State (Closed (RawHead lamSig)) (Subst ℕ (Raw lamSig)) :=
  ⟨ContextualFrames.Controls.machine, lowerStore store, fun _ => Match.start matcher⟩

/-- **A compiled t-ISA program refines one step at declaration frames of a rule with a binder, and
opens the firing's activation in the same invocation**: one invocation completes, the store advances
to the lowering of `λx. λy. x`, which is one step at declaration frames from `λx. x`, and the
firing's activation, the private slot of `?F`, is resident at the fresh scope in the machine the
invocation returns. -/
theorem binder_step_compiled :
    ∃ payload after, execute matcher initial (framedProgram 4 ContextualFrames.Controls.frames 1
        [weakenRule.translate]) = .returned .completed payload after ∧
      after.store = lowerStore store' ∧ DeclStep [weakenRule] emptyFrame store store' ∧
      ContextualActivations.Resident [.inl 0] ContextualFrames.Controls.frames (cellAt 0) 1 after.machine := by
  have checked : ∀ d ∈ [weakenRule], d.Checked := by simp [weakenRule_checked]
  have ranged : ∀ d ∈ [weakenRule], d.Ranged := by simp [weakenRule_ranged]
  have refined := program_refines_declaration_step 4 [weakenRule] checked ranged emptyFrame initial store rfl
    ⟨by decide, by decide⟩ (by decide) (by decide)
    (by
      intro d member
      simp only [List.mem_singleton] at member
      subst member
      decide)
    ContextualFrames.Controls.empty ContextualFrames.Controls.frames 1 16 ContextualFrames.Controls.table
    ⟨fun _ member => by simp [ContextualFrames.Controls.empty] at member,
      fun _ member => by simp [ContextualFrames.Controls.empty] at member⟩
    ContextualFrames.Controls.coherent (by rw [ContextualFrames.Controls.empty_fresh]; decide)
    (by
      intro o member
      simp [initial, store, lowerStore, Store.ids] at member
      subst member
      decide)
    (by
      intro d member
      simp only [List.mem_singleton] at member
      subst member
      decide)
    (fun _ member => by simp [ContextualFrames.Controls.empty] at member)
    (fun _ member => by simp [ContextualFrames.Controls.empty] at member)
    (by rw [ContextualFrames.Controls.empty_fresh]; decide)
  obtain ⟨published, layouts⟩ := one_firing
  rcases refined with ⟨payload, after, d, occurrence, m, s', flowing, member, storeEq, lowerEq, _, _, _, _, _, _, _,
      _, holds⟩ | ⟨_, _, _, _, _, _, none, _⟩ | ⟨_, _, _, _, _, _, broke, _⟩
  · have publishEntry : publish (lowerStore store) m ∈ [lowerStore store'] := by
      rw [← published]
      exact List.mem_map.mpr ⟨(d.translate, m), member, rfl⟩
    have layoutEntry : firingLayout d.translate m ∈ [([.inl 0] : ContextualActivations.Layout ℕ ℕ)] := by
      rw [← layouts]
      exact List.mem_map.mpr ⟨(d.translate, m), member, rfl⟩
    rw [List.mem_singleton] at publishEntry layoutEntry
    have afterStore : after.store = lowerStore store' := storeEq.trans publishEntry
    refine ⟨payload, after, flowing, afterStore, binder_step, ?_⟩
    have resident := holds.resident ContextualFrames.Controls.empty.fresh (Finset.mem_insert_self _ _)
    have layoutAt : (ContextualFrames.Controls.empty.open (firingLayout d.translate m)).layouts
        ContextualFrames.Controls.empty.fresh = firingLayout d.translate m := by
      simp [ContextualFrames.Ledger.open]
    rw [layoutAt, layoutEntry, ContextualFrames.Controls.empty_fresh] at resident
    exact resident
  · exact absurd binder_step (none store')
  · exact absurd broke (by decide)

/-! ### Outside the checked fragment -/

/-- The metavariable of the second rule has two parameters. -/
abbrev binary : ℕ → MetaArity lamSig := fun _ => ([(), ()], ())

/-- Both parameters of a binary metavariable onto one variable. -/
def collapse : (s : lamSig.Srt) → Var [(), ()] s → Var [()] s
  | _, .zero => .zero
  | _, .succ .zero => .zero
  | _, .succ (.succ j) => nomatch j

/-- `?G[x, x]`: a metavariable applied to a repeated variable. -/
def repeatedHole : Term (signature lamSig binary) [()] () := by
  have hole : Term (signature lamSig binary) [(), ()] () := generator binary 0
  exact rename collapse hole

/-- `λx. ?G[x, x]`. -/
def repeated : Observation lamSig binary := ⟨[], (), lamOver repeatedHole⟩

/-- The closed constant. -/
def constantGround : Ground lamSig := ⟨[], (), (by
  refine Term.op LamOp.c ?_
  change Args lamSig [] []
  exact .nil)⟩

/-- **A rule outside the checked fragment**: `λx. ?G[x, x] ⟹ c`. -/
def repeatedRule : NamedRule lamSig ℕ := ⟨binary, ⟨[repeated], [], [], [], [includeObs binary constantGround]⟩, []⟩

/-- One occurrence of the constant. -/
def storeC : Store (Ground lamSig) := ⟨[(1, constantGround)], 2⟩

/-- The ground body `?G := (x, y) ↦ x`. -/
def firstBody : GroundAssignment binary := fun n => if n = 0 then some (.var .zero) else none

theorem repeated_value : groundValue firstBody repeated = some identity := by decide

/-- **A rule outside the checked fragment steps at declaration frames, and its translation does not
fire**: the metavariable applied to a repeated variable fails the input check, so its pattern is the
failed term of the checked fragment and the evaluator finds no firing, while at declaration frames
`?G := (x, y) ↦ x` solves `λx. ?G[x, x] = λx. x` and the rule consumes `λx. x` and makes the constant.
The correspondence of steps holds exactly on the checked fragment. -/
theorem repeated_outside :
    ¬ repeatedRule.Checked ∧ firings matcher [repeatedRule.translate] (lowerStore store) = [] ∧
      DeclStep [repeatedRule] emptyFrame store storeC := by
  refine ⟨fun checked => ?_, by decide, ?_⟩
  · obtain ⟨p, lowered, passing⟩ := checked repeated
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))))))
    have failing : ((lowerObs repeated).map Pattern.inputCheck) = some false := by decide
    have mapped := congrArg (Option.map Pattern.inputCheck) lowered
    rw [Option.map_some, passing] at mapped
    cases failing.symm.trans mapped
  · obtain ⟨occurrence⟩ : Nonempty ((declProgram [repeatedRule]).Occurrences repeatedRule.rule) :=
      RuleSyntax.Program.exists_occurrence_ofList (List.mem_singleton_self _)
    let f : DeclFiring [repeatedRule] emptyFrame :=
      RuleSyntax.Contextual.canonical (F := emptyFrame) repeatedRule.rule occurrence ⟨[0], [], [1]⟩ []
    have wf : store.WellFormed := ⟨by decide, by decide⟩
    have shapes : f.Shapes (Frames.contextual lamSig) (declState emptyFrame store) :=
      ⟨RuleSyntax.Contextual.canonical_fresh (declState emptyFrame store) repeatedRule.rule occurrence _ _,
        List.nodup_singleton 0, List.nodup_singleton 1, rfl, rfl, rfl, rfl⟩
    have enabled : Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Enabled (fun _ : ℕ => ())
        (declState emptyFrame store).present (f.selection.commit (T := Unit)) := by
      change Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Enabled (fun _ : ℕ => ())
        ([0] : List ℕ).toFinset ⟨([0] : List ℕ).toFinset, ([] : List ℕ).toFinset, ([1] : List ℕ).toFinset, []⟩
      decide
    refine ⟨f, ⟨shapes, enabled, ?_, ?_⟩, ?_⟩
    · let u : Assignment (RuleSyntax.Contextual.extend lamSig emptyFrame repeatedRule.locals).arity
          (RuleSyntax.Contextual.extend lamSig emptyFrame repeatedRule.locals).arity :=
        RuleSyntax.Contextual.copair lamSig (RuleSyntax.Contextual.weakenNames lamSig emptyFrame repeatedRule.locals)
          (patch (RuleSyntax.Contextual.canonicalOpening lamSig emptyFrame repeatedRule.locals) firstBody)
      refine ⟨_, u, (models_information f wf.1 [(0, identity)] [] rfl rfl (by simp [store]) (by simp) rfl rfl u).mpr
        ⟨.cons ?_ .nil, .nil, fun e member => absurd member List.not_mem_nil⟩⟩
      exact (canonical_opened u repeated).trans
        (patch_value (RuleSyntax.Contextual.canonicalOpening lamSig emptyFrame repeatedRule.locals) firstBody
          repeated_value)
    · intro B u _
      exact ⟨fun c member => absurd member List.not_mem_nil, fun q member => absurd member List.not_mem_nil⟩
    · have reads := declReadsAs_result f wf.1 shapes
        (by
          change ∀ o ∈ ([1] : List ℕ), o ∉ store.ids
          decide) [constantGround] rfl
        (fun B u _ => .cons ((congrArg (instantiateObservation u) (instantiate_includeObs f.opening constantGround)).trans
          (instantiate_includeObs u constantGround)) .nil)
      exact reads

end Controls

end Mettapedia.Machines.TIsa.StoreInstructions.DeclarationSteps
