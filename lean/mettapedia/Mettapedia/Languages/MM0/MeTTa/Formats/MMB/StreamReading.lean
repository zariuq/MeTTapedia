module

public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.ExecutedSoundness
public import Mettapedia.Languages.MM0.Kernel.SubstitutionStability

/-!
# What a unification stream says about the expression that it matched

An MMB file gives the statement of an assertion and the body of a definition as streams of
unification commands. The proof machine runs such a stream against an expression that it has
allocated (`Formats.MMB.unifyRun`); a reader turns the same stream into an expression of the kernel
and looks at no store (`Statements.decodeExpr`, `Statements.theoremDecl`, `Statements.termDecl`).
This file proves that the two agree.

* `Denotes` says which kernel expression an allocated one denotes, once the variables have names.
* `read_step`: a stream that the unifier accepts is read, and what is read is what the matched entry
  denotes. The proof is one induction for expressions and lists of arguments, so it covers saved
  subterms and dummy variables.
* `read_statement` and `read_definition` are the two uses: the conclusion and hypotheses of an
  assertion, and the body of a definition with its dummies.
* `Denotes.typed`: a denoted expression has the sort that the machine has stored for it.
* `Denotes.free`: its free variables are among those that the stored dependencies name.

The machine compares expressions by their address. All that this uses of the store is that every
application fits its term (`Applications`), and every run of the machine keeps that
(`Applications.run`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.MeTTa.StreamReading

open Formats.MMB Kernel
open Statements (Decoding decodeExpr decodeExprs decodeHyps arityOf)
open MMBDefinitionUnificationSoundness (unsavedPositions unsavedPositions_append
  unsavedPositions_mem)
open Kernel.Contextual (forall₂_lookup_left)

/-! ## The store that a stream builds -/

/-- The type of an allocated expression. -/
def typeAt (store : List Alloc) (p : Nat) : Option ExprType := (store[p]?).map (·.type)

/-- Every application in the store is one that the machine allocates: a term of the table applied to
earlier entries whose types fit the arguments of the term, with the type that this gives. -/
def Applications (tables : Tables) (mode : Mode) (store : List Alloc) : Prop :=
  ∀ (p t : Nat) (args : List Nat) (type : ExprType), store[p]? = some ⟨.app t args, type⟩ →
    ∃ entry types, tables.terms[t]? = some entry ∧
      type = ⟨entry.sort, false, appDeps mode entry.args entry.ret types⟩ ∧
      List.Forall₂ (fun arg type => arg < p ∧ typeAt store arg = some type) args types ∧
      List.Forall₂ (fun source target => ExprType.fits source target = true) types entry.args

variable {tables : Tables} {store : List Alloc} {mode : Mode} {before after : Formats.MMB.State}

theorem Applications.append (built : Applications tables mode store) {new : Alloc}
    (fits : ∀ t args, new.node = .app t args → ∃ entry types, tables.terms[t]? = some entry ∧
      new.type = ⟨entry.sort, false, appDeps mode entry.args entry.ret types⟩ ∧
      List.Forall₂ (fun arg type => typeAt store arg = some type) args types ∧
      List.Forall₂ (fun source target => ExprType.fits source target = true) types entry.args) :
    Applications tables mode (store ++ [new]) := by
  have allocated : ∀ {arg type}, typeAt store arg = some type → arg < store.length := by
    intro arg type found
    obtain ⟨_, found, _⟩ := Option.map_eq_some_iff.mp found
    exact (List.getElem?_eq_some_iff.mp found).1
  have kept : ∀ {arg type}, typeAt store arg = some type →
      typeAt (store ++ [new]) arg = some type := fun found => by
    rw [typeAt, List.getElem?_append_left (allocated found)]
    exact found
  intro p t args type found
  rcases Nat.lt_trichotomy p store.length with old | rfl | beyond
  · rw [List.getElem?_append_left old] at found
    obtain ⟨entry, types, known, same, read, fitted⟩ := built p t args type found
    exact ⟨entry, types, known, same, read.imp fun _ _ ⟨earlier, read⟩ => ⟨earlier, kept read⟩,
      fitted⟩
  · obtain rfl : new = ⟨.app t args, type⟩ := by simpa using found
    obtain ⟨entry, types, known, same, read, fitted⟩ := fits t args rfl
    exact ⟨entry, types, known, same, read.imp fun _ _ read => ⟨allocated read, kept read⟩, fitted⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at found
    cases found

theorem Applications.stepTerm (built : Applications tables mode before.store) {t : Nat}
    {save : Bool}
    (stepped : Formats.MMB.stepTerm tables mode before t save = some after) :
    Applications tables mode after.store := by
  obtain ⟨entry, known, _⟩ := Option.bind_eq_some_iff.mp stepped
  obtain ⟨args, types, lengths, read, fits, stored⟩ :=
    stepTerm_operands tables mode before after t save entry known stepped
  rw [stored]
  refine built.append fun _ _ same => ?_
  obtain ⟨rfl, rfl⟩ := Node.app.inj same
  have read := List.mapM_eq_some_iff_forall₂.mp read
  exact ⟨entry, types, known, rfl, read,
    List.forall₂_iff_zip.mpr ⟨read.length_eq.symm.trans lengths, fun member =>
      List.all_eq_true.mp fits _ member⟩⟩

theorem Applications.step (built : Applications tables mode before.store) {command : ProofCmd}
    (stepped : Formats.MMB.step tables mode before command = some after) :
    Applications tables mode after.store := by
  cases command with
  | term t => exact built.stepTerm stepped
  | termSave t => exact built.stepTerm stepped
  | dummy sort =>
    obtain ⟨_, _, _, _, rfl⟩ :=
      MMBStateScopeSoundness.step_dummy_shape tables mode before after sort stepped
    exact built.append fun _ _ same => nomatch same
  | _ =>
    rw [MMBStateScopeSoundness.step_nonallocating_keeps_store tables mode before after _
      (by simp) (by simp) (by simp) stepped]
    exact built

/-- **Every application that a stream builds fits its term.** -/
theorem Applications.run {commands : List ProofCmd} (built : Applications tables mode before.store)
    (ran : Formats.MMB.run tables mode before commands = some after) :
    Applications tables mode after.store := by
  induction commands generalizing before with
  | nil => cases ran; exact built
  | cons command commands ih =>
    obtain ⟨middle, stepped, ran⟩ := Option.bind_eq_some_iff.mp ran
    exact ih (built.step stepped) ran

/-! ## Reading a stream that was matched -/

/-- The expression that an allocated one denotes when variable `x` is allocated at `names[x]`. -/
inductive Denotes (store : List Alloc) (names : List Nat) : Nat → Preterm → Prop where
  | var {p x v : Nat} {type : ExprType} : store[p]? = some ⟨.var v, type⟩ → names[x]? = some p →
      Denotes store names p (.var x)
  | app {p t : Nat} {args : List Nat} {type : ExprType} {es : List Preterm} :
      store[p]? = some ⟨.app t args, type⟩ → List.Forall₂ (Denotes store names) args es →
      Denotes store names p (Preterm.applyArgs (.term t) es)

/-- The sorts of the dummy variables that a stream of unification commands introduces. -/
def dummies (commands : List UnifyCmd) : List Nat :=
  commands.filterMap fun | .dummy sort => some sort | _ => none

/-- The decoder's slot holds the expression that an entry of the unifier's heap denotes. -/
def Filled (store : List Alloc) (names : List Nat) (entry : Nat × Bool) (slot : Option Preterm) :
    Prop :=
  ∃ e, slot = some e ∧ Denotes store names entry.1 e

/-- What the decoder keeps for an entry of the unifier's heap: the expression that it denotes, or
nothing while the entry, which is then not below `bound`, is still being read. -/
def Slot (store : List Alloc) (names : List Nat) (bound : Nat) (entry : Nat × Bool) :
    Option Preterm → Prop
  | some e => Denotes store names entry.1 e
  | none => bound ≤ entry.1

/-- The decoder and the unifier after some expressions of a stream: the new slots hold what the new
entries of the heap denote, each variable has its number, the dummies are those of the stream, and
the unifier goes on with the entries that were below. -/
def Follows (store : List Alloc) (mode : UMode) (arguments : Nat) (final u : Unifier)
    (below : List Nat) (state next : Decoding) (commands rest : List UnifyCmd) : Prop :=
  ∃ heap filled, next.slots = state.slots ++ filled ∧
    List.Forall₂ (Filled store (unsavedPositions final.heap)) heap filled ∧
    (unsavedPositions (u.heap ++ heap)).length = arguments + next.dummies.length ∧
    next.dummies ++ dummies rest = state.dummies ++ dummies commands ∧
    unifyRun store mode { u with stack := below, heap := u.heap ++ heap } rest = some final

/-- What an accepted `UDummy` has checked: the expression on top is a bound variable of the sort,
which occurs in no argument and is none of the earlier dummies. -/
theorem unify_dummy {way : UMode} {u next : Unifier} {sort : Nat}
    (stepped : unifyStep store way u (.dummy sort) = some next) :
    ∃ p below v type, u.stack = p :: below ∧ store[p]? = some ⟨.var v, type⟩ ∧ type.bound = true ∧
      type.sort = sort ∧ next = { u with stack := below, heap := u.heap ++ [(p, false)] } ∧
      ∀ q ∈ unsavedPositions u.heap, ∀ other, typeAt store q = some other →
        Disjoint other.deps type.deps := by
  simp only [unifyStep] at stepped
  split at stepped
  · cases stepped
  · split at stepped
    · next p below stack =>
      obtain ⟨⟨node, type⟩, found, stepped⟩ := Option.bind_eq_some_iff.mp stepped
      cases node with
      | app t args => cases stepped
      | var v =>
        dsimp only at stepped
        split at stepped
        · next checked =>
          refine ⟨p, below, v, type, stack, found, checked.1, checked.2.1,
            (Option.some.inj stepped).symm, fun q member other known => ?_⟩
          obtain ⟨a, stored, rfl⟩ := Option.map_eq_some_iff.mp known
          have passed := List.all_eq_true.mp checked.2.2 _ ((unsavedPositions_mem _ q).mp member)
          simpa [stored] using passed
        · cases stepped
    · cases stepped

theorem read_step (built : Applications tables mode store) {way : UMode} (direct : way ≠ .apply)
    (arguments : Nat) (final : Unifier) (fuel : Nat) :
    (∀ {u : Unifier} {p : Nat} {below : List Nat} {state : Decoding} {commands : List UnifyCmd}
        {bound : Nat}, 2 * commands.length ≤ fuel + 1 → u.stack = p :: below → p < bound →
      (unsavedPositions u.heap).length = arguments + state.dummies.length →
      List.Forall₂ (Slot store (unsavedPositions final.heap) bound) u.heap state.slots →
      unifyRun store way u commands = some final →
      ∃ e next rest, decodeExpr (arityOf tables.terms) arguments fuel state commands =
          some (e, next, rest) ∧ rest.length < commands.length ∧
        Denotes store (unsavedPositions final.heap) p e ∧
        Follows store way arguments final u below state next commands rest) ∧
    (∀ {children : List Nat} {u : Unifier} {below : List Nat} {state : Decoding}
        {commands : List UnifyCmd} {bound : Nat}, 2 * commands.length ≤ fuel →
      u.stack = children ++ below → (∀ child ∈ children, child < bound) →
      (unsavedPositions u.heap).length = arguments + state.dummies.length →
      List.Forall₂ (Slot store (unsavedPositions final.heap) bound) u.heap state.slots →
      unifyRun store way u commands = some final →
      ∃ es next rest, decodeExprs (arityOf tables.terms) arguments fuel children.length state
          commands = some (es, next, rest) ∧ rest.length ≤ commands.length ∧
        List.Forall₂ (Denotes store (unsavedPositions final.heap)) children es ∧
        Follows store way arguments final u below state next commands rest) := by
  have nothing : ∀ (fuel : Nat) {u : Unifier} {below : List Nat} {state : Decoding}
      {commands : List UnifyCmd}, u.stack = [] ++ below →
      (unsavedPositions u.heap).length = arguments + state.dummies.length →
      unifyRun store way u commands = some final →
      ∃ es next rest, decodeExprs (arityOf tables.terms) arguments fuel 0 state commands =
          some (es, next, rest) ∧ rest.length ≤ commands.length ∧
        List.Forall₂ (Denotes store (unsavedPositions final.heap)) [] es ∧
        Follows store way arguments final u below state next commands rest := by
    rintro fuel ⟨_, heap, main, hyps⟩ below state commands rfl counted ran
    exact ⟨[], state, commands, by cases fuel <;> rfl, Nat.le_refl _, .nil, [], [], by simp, .nil,
      by simpa using counted, rfl, by simpa using ran⟩
  induction fuel with
  | zero =>
    refine ⟨fun {u p below state commands bound} short stack _ _ _ ran => ?_,
      fun {children u below state commands bound} short stack _ counted _ ran => ?_⟩
    · obtain rfl : commands = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [unifyRun, stack] at ran
    · obtain rfl : commands = [] := List.eq_nil_of_length_eq_zero (by omega)
      cases children with
      | nil => exact nothing 0 stack counted ran
      | cons child children => simp [unifyRun, stack] at ran
  | succ fuel ih =>
    obtain ⟨readOne, readMany⟩ := ih
    constructor
    · intro u p below state commands bound short stack inside counted slots ran
      cases commands with
      | nil => simp [unifyRun, stack] at ran
      | cons command commands =>
        obtain ⟨middle, stepped, onward⟩ := Option.bind_eq_some_iff.mp ran
        clear ran
        simp only [List.length_cons] at short
        cases command with
        | term t =>
          obtain ⟨children, type, found, rfl⟩ :=
            MMBUnificationSoundness.unifyTerm_operands store u middle t p false below stack stepped
          obtain ⟨entry, types, known, _, read, fitted⟩ := built p t children type found
          have earlier := ((List.forall₂_and_left _ _).mp read).1
          have arity : arityOf tables.terms t = some children.length := by
            simp [arityOf, known, read.length_eq, fitted.length_eq]
          obtain ⟨es, next, rest, decoded, shorter, denoted, follows⟩ :=
            readMany (u := { u with stack := children ++ below }) (commands := commands) (by omega)
              rfl (fun child member => Nat.lt_trans (earlier child member) inside) counted slots
              onward
          exact ⟨_, next, rest, by simp [decodeExpr, arity, decoded], by simp; omega,
            .app found denoted, follows⟩
        | termSave t =>
          obtain ⟨children, type, found, rfl⟩ :=
            MMBUnificationSoundness.unifyTerm_operands store u middle t p true below stack stepped
          obtain ⟨entry, types, known, _, read, fitted⟩ := built p t children type found
          have earlier := ((List.forall₂_and_left _ _).mp read).1
          have arity : arityOf tables.terms t = some children.length := by
            simp [arityOf, known, read.length_eq, fitted.length_eq]
          have reserved : List.Forall₂ (Slot store (unsavedPositions final.heap) p)
              (u.heap ++ [(p, true)]) (state.slots ++ [none]) :=
            List.rel_append (slots.imp fun entry slot held => by
              cases slot with
              | none => exact Nat.le_trans (Nat.le_of_lt inside) held
              | some e => exact held) (.cons (Nat.le_refl p) .nil)
          obtain ⟨es, next, rest, decoded, shorter, denoted, heap, filled, grown, new, count, seen,
              onward⟩ :=
            readMany (u := { u with stack := children ++ below, heap := u.heap ++ [(p, true)] })
              (state := { state with slots := state.slots ++ [none] }) (commands := commands)
              (by omega) rfl earlier
              (by simpa [unsavedPositions_append, unsavedPositions] using counted) reserved onward
          have whole := Denotes.app found denoted
          refine ⟨_, { next with slots := next.slots.set state.slots.length (some _) }, rest,
            by simp [decodeExpr, arity, decoded]; rfl, by simp; omega, whole,
            (p, true) :: heap, some _ :: filled, ?_, .cons ⟨_, rfl, whole⟩ new,
            by simpa using count, seen, by simpa using onward⟩
          simp [grown]
        | ref index =>
          obtain ⟨⟨entry, saved⟩, held, stepped⟩ := Option.bind_eq_some_iff.mp stepped
          simp only [stack] at stepped
          split at stepped
          · next same =>
            subst same
            obtain rfl := Option.some.inj stepped
            obtain ⟨slot, kept, denoted⟩ := forall₂_lookup_left slots held
            cases slot with
            | none => exact absurd inside (Nat.not_lt.mpr denoted)
            | some e =>
              exact ⟨e, state, commands, by simp [decodeExpr, kept], by simp, denoted, [], [],
                by simp, .nil, by simpa using counted, rfl, by simpa using onward⟩
          · cases stepped
        | dummy sort =>
          obtain ⟨q, others, v, type, top, found, _, _, rfl, _⟩ := unify_dummy stepped
          obtain ⟨rfl, rfl⟩ := List.cons.inj (stack.symm.trans top)
          obtain ⟨later, whole⟩ :=
            MMBUnificationSoundness.unifyRun_heap_prefix store way _ _ _ onward
          have named :
              (unsavedPositions final.heap)[arguments + state.dummies.length]? = some p := by
            rw [whole, ← counted]
            simp [unsavedPositions]
          have denoted : Denotes store (unsavedPositions final.heap) p
              (.var (arguments + state.dummies.length)) := .var found named
          exact ⟨_, _, commands, rfl, by simp, denoted, [(p, false)], [some _], rfl,
            .cons ⟨_, rfl, denoted⟩ .nil,
            by simp only [unsavedPositions_append, List.length_append, counted]; rfl,
            by simp [dummies], onward⟩
        | hyp =>
          cases way with
          | apply => exact absurd rfl direct
          | definition => cases stepped
          | statement => simp [unifyStep, stack] at stepped
    · intro children u below state commands bound short stack inside counted slots ran
      cases children with
      | nil => exact nothing (fuel + 1) stack counted ran
      | cons child children =>
        obtain ⟨e, middle, rest, decoded, shorter, denoted, heap, filled, grown, new, count, seen,
            ran⟩ :=
          readOne (by omega) stack (inside child List.mem_cons_self) counted slots ran
        have joined : List.Forall₂ (Slot store (unsavedPositions final.heap) bound)
            (u.heap ++ heap) middle.slots := by
          rw [grown]
          refine List.rel_append slots (new.imp ?_)
          rintro _ _ ⟨_, rfl, denoted⟩
          exact denoted
        obtain ⟨es, next, rest', decoded', shorter', others, heap', filled', grown', new', count',
            seen', ran'⟩ :=
          readMany (u := { u with stack := children ++ below, heap := u.heap ++ heap }) (by omega)
            rfl (fun other member => inside other (List.mem_cons_of_mem _ member)) count joined ran
        exact ⟨e :: es, next, rest', by simp [decodeExprs, decoded, decoded'], by omega,
          .cons denoted others, heap ++ heap', filled ++ filled',
          by rw [grown', grown, List.append_assoc], List.rel_append new new',
          by simpa [List.append_assoc] using count', seen'.trans seen,
          by simpa [List.append_assoc] using ran'⟩

/-- **The variables of a stream.** The unifier's heap grows by one variable for each dummy that the
stream introduces: a bound variable of its sort, on which nothing before it depends. -/
theorem unifyRun_names {way : UMode} {u final : Unifier} {commands : List UnifyCmd}
    (ran : unifyRun store way u commands = some final) :
    ∃ fresh, unsavedPositions final.heap = unsavedPositions u.heap ++ fresh ∧
      List.Forall₂ (fun q sort => ∃ v type, store[q]? = some ⟨.var v, type⟩ ∧ type.bound = true ∧
        type.sort = sort) fresh (dummies commands) ∧
      ∀ (i j q q' : Nat) (type type' : ExprType), i < j → (unsavedPositions u.heap).length ≤ j →
        (unsavedPositions final.heap)[i]? = some q → (unsavedPositions final.heap)[j]? = some q' →
        typeAt store q = some type → typeAt store q' = some type' →
        Disjoint type.deps type'.deps := by
  induction commands generalizing u with
  | nil =>
    simp only [unifyRun] at ran
    split at ran
    · cases ran
      refine ⟨[], by simp, .nil, fun i j q q' type type' _ beyond _ found => ?_⟩
      rw [List.getElem?_eq_none beyond] at found
      cases found
    · cases ran
  | cons command commands ih =>
    obtain ⟨next, stepped, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨fresh, whole, introduced, apart⟩ := ih ran
    have same : (∀ sort, command ≠ .dummy sort) →
        unsavedPositions next.heap = unsavedPositions u.heap ∧
          dummies (command :: commands) = dummies commands := by
      intro other
      cases command with
      | dummy sort => exact absurd rfl (other sort)
      | term t | termSave t =>
        cases stack : u.stack with
        | nil => simp [unifyStep, unifyTerm, stack] at stepped
        | cons p below =>
          obtain ⟨_, _, _, rfl⟩ :=
            MMBUnificationSoundness.unifyTerm_operands store u next t p _ below stack stepped
          exact ⟨by simp [unsavedPositions], rfl⟩
      | ref index =>
        obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
        repeat' split at stepped
        all_goals first
          | (cases stepped; done)
          | (cases Option.some.inj stepped; exact ⟨rfl, rfl⟩)
      | hyp =>
        simp only [unifyStep] at stepped
        repeat' split at stepped
        all_goals first
          | (cases stepped; done)
          | (cases Option.some.inj stepped; exact ⟨rfl, rfl⟩)
    by_cases dummy : ∃ sort, command = .dummy sort
    · obtain ⟨sort, rfl⟩ := dummy
      obtain ⟨p, below, v, type, _, found, bound, rfl, rfl, disjoint⟩ := unify_dummy stepped
      have grown : unsavedPositions (u.heap ++ [(p, false)]) = unsavedPositions u.heap ++ [p] := by
        rw [unsavedPositions_append]; rfl
      dsimp only at whole apart
      rw [grown] at whole apart
      refine ⟨p :: fresh, by simpa using whole, .cons ⟨v, type, found, bound, rfl⟩ introduced, ?_⟩
      intro i j q q' first second before late here there known known'
      rcases Nat.eq_or_lt_of_le late with rfl | later
      · rw [whole] at here there
        obtain rfl : p = q' := by simpa using there
        rw [List.append_assoc, List.getElem?_append_left before] at here
        obtain rfl : type = second := by simpa [typeAt, found] using known'
        exact disjoint q (List.mem_of_getElem? here) first known
      · exact apart i j q q' first second before (by simp; omega) here there known known'
    · obtain ⟨kept, keptDummies⟩ := same fun sort equal => dummy ⟨sort, equal⟩
      rw [kept] at whole apart
      rw [keptDummies]
      exact ⟨fresh, whole, introduced, apart⟩

/-! ## Definitions and statements -/

/-- A definition's stream ends when its expression has been read. -/
theorem unifyRun_definition_done {u final : Unifier} {commands : List UnifyCmd}
    (empty : u.stack = []) (ran : unifyRun store .definition u commands = some final) :
    commands = [] := by
  cases commands with
  | nil => rfl
  | cons command commands =>
    obtain ⟨next, stepped, _⟩ := Option.bind_eq_some_iff.mp ran
    cases command with
    | term t | termSave t => simp [unifyStep, unifyTerm, empty] at stepped
    | ref index =>
      obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
      simp [empty] at stepped
    | dummy sort => simp [unifyStep, empty] at stepped
    | hyp => cases stepped

/-- A statement introduces no dummies. -/
theorem dummies_statement {u final : Unifier} {commands : List UnifyCmd}
    (ran : unifyRun store .statement u commands = some final) : dummies commands = [] := by
  induction commands generalizing u with
  | nil => rfl
  | cons command commands ih =>
    obtain ⟨next, stepped, onward⟩ := Option.bind_eq_some_iff.mp ran
    cases command with
    | dummy sort => simp [unifyStep] at stepped
    | _ => exact ih onward

/-- The hypotheses of a matched statement are read as well, the last one first. -/
theorem read_hypotheses (built : Applications tables mode store) {arguments : Nat} {final : Unifier}
    (fuel : Nat) : ∀ {u : Unifier} {state : Decoding} {commands : List UnifyCmd},
      2 * commands.length ≤ fuel → u.stack = [] → state.dummies = [] →
      (unsavedPositions u.heap).length = arguments →
      List.Forall₂ (Filled store (unsavedPositions final.heap)) u.heap state.slots →
      unifyRun store .statement u commands = some final →
      ∃ es, decodeHyps (arityOf tables.terms) arguments fuel state commands = some es ∧
        List.Forall₂ (Denotes store (unsavedPositions final.heap)) u.hyps.reverse es := by
  induction fuel with
  | zero =>
    intro u state commands short stack _ _ _ ran
    obtain rfl : commands = [] := List.eq_nil_of_length_eq_zero (by omega)
    have consumed : u.hyps = [] := by
      simp only [unifyRun, stack, true_and] at ran
      split at ran
      · next passed => exact passed.resolve_left (by simp)
      · cases ran
    exact ⟨[], rfl, by rw [consumed]; exact .nil⟩
  | succ fuel ih =>
    intro u state commands short stack none counted slots ran
    cases commands with
    | nil =>
      have consumed : u.hyps = [] := by
        simp only [unifyRun, stack, true_and] at ran
        split at ran
        · next passed => exact passed.resolve_left (by simp)
        · cases ran
      exact ⟨[], rfl, by rw [consumed]; exact .nil⟩
    | cons command commands =>
      have free := dummies_statement ran
      obtain ⟨middle, stepped, onward⟩ := Option.bind_eq_some_iff.mp ran
      cases command with
      | term t | termSave t => simp [unifyStep, unifyTerm, stack] at stepped
      | ref index =>
        obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
        simp [stack] at stepped
      | dummy sort => simp [unifyStep] at stepped
      | hyp =>
        simp only [unifyStep, stack, ite_true] at stepped
        split at stepped
        · next p earlier hyps =>
          obtain rfl := Option.some.inj stepped
          simp only [List.length_cons] at short
          obtain ⟨e, next, rest, decoded, shorter, denoted, heap, filled, grown, new, count, seen,
              onward⟩ :=
            (read_step built (way := .statement) (by simp) arguments final fuel).1
              (u := ⟨[p], u.heap, u.main, earlier⟩) (bound := p + 1) (state := state)
              (commands := commands) (by omega) rfl (Nat.lt_succ_self p)
              (by simpa [none] using counted)
              (slots.imp fun entry slot held => by
                obtain ⟨_, rfl, denoted⟩ := held
                exact denoted) onward
          have still : next.dummies = [] := by
            rw [none, show dummies commands = [] from free] at seen
            exact (List.append_eq_nil_iff.mp seen).1
          obtain ⟨es, others, read⟩ := ih (u := ⟨[], u.heap ++ heap, u.main, earlier⟩) (by omega)
            rfl still (by simpa [still] using count)
            (by rw [grown]; exact List.rel_append slots new) onward
          refine ⟨es ++ [e], by simp [decodeHyps, decoded, still, others], ?_⟩
          rw [hyps, List.reverse_cons]
          exact List.rel_append read (.cons denoted .nil)
        · cases stepped

/-- The entries for the arguments of a declaration, before its stream is matched. -/
theorem initial_filled {arguments : Nat} {names : List Nat}
    (loaded : ∀ x < arguments, (∃ type, store[x]? = some ⟨.var x, type⟩) ∧ names[x]? = some x) :
    List.Forall₂ (Filled store names) ((List.range arguments).map (·, false))
      (Statements.initial arguments).slots := by
  rw [Statements.initial, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro x member
  obtain ⟨⟨_, found⟩, named⟩ := loaded x (List.mem_range.mp member)
  exact ⟨_, rfl, .var found named⟩

theorem unsavedPositions_arguments (arguments : Nat) :
    unsavedPositions ((List.range arguments).map (·, false)) = List.range arguments := by
  simp [unsavedPositions, List.filterMap_map]

/-- **A matched statement is the one that the stream describes.** -/
theorem read_statement (built : Applications tables mode store) {entry : ThmEntry} {p : Nat}
    {hyps : List Nat} {final : Unifier}
    (loaded : ∀ x < entry.args.length, ∃ type, store[x]? = some ⟨.var x, type⟩)
    (matched : unifyRun store .statement
      ⟨[p], (List.range entry.args.length).map (·, false), [], hyps⟩ entry.unify = some final) :
    ∃ hypotheses conclusion, Statements.theoremDecl tables.terms entry =
        some ⟨Statements.context entry.args, hypotheses, conclusion⟩ ∧
      List.Forall₂ (Denotes store (List.range entry.args.length)) hyps.reverse hypotheses ∧
      Denotes store (List.range entry.args.length) p conclusion := by
  have free := dummies_statement matched
  obtain ⟨fresh, whole, introduced, _⟩ := unifyRun_names matched
  rw [free] at introduced
  cases introduced
  rw [unsavedPositions_arguments, List.append_nil] at whole
  have filled : List.Forall₂ (Filled store (unsavedPositions final.heap))
      ((List.range entry.args.length).map (·, false))
      (Statements.initial entry.args.length).slots :=
    initial_filled fun x inside => ⟨loaded x inside, by rw [whole]; simp [inside]⟩
  obtain ⟨e, next, rest, decoded, _, denoted, heap, slots, grown, new, count, seen, onward⟩ :=
    (read_step built (by simp) entry.args.length final (2 * entry.unify.length + 2)).1
      (bound := p + 1) (state := Statements.initial entry.args.length) (by omega) rfl
      (Nat.lt_succ_self p)
      (by simp [unsavedPositions_arguments, Statements.initial])
      (filled.imp fun entry slot held => by
        obtain ⟨_, rfl, denoted⟩ := held
        exact denoted) matched
  have still : next.dummies = [] := by
    rw [free] at seen
    exact (List.append_eq_nil_iff.mp seen).1
  obtain ⟨es, others, read⟩ := read_hypotheses built (arguments := entry.args.length)
    (2 * entry.unify.length + 2) (by omega) rfl still (by simpa [still] using count)
    (by rw [grown]; exact List.rel_append filled new) onward
  rw [whole] at denoted read
  exact ⟨es, e, by simp [Statements.theoremDecl, decoded, still, others], read, denoted⟩

/-- **A matched definition is the one that the stream describes.** The variables of its body are the
arguments, followed by one bound variable for each dummy that the stream introduces. -/
theorem read_definition (built : Applications tables mode store) {arguments p : Nat}
    {value : List UnifyCmd} {final : Unifier}
    (loaded : ∀ x < arguments, ∃ type, store[x]? = some ⟨.var x, type⟩)
    (matched : unifyRun store .definition
      ⟨[p], (List.range arguments).map (·, false), [], []⟩ value = some final) :
    ∃ slots body fresh, decodeExpr (arityOf tables.terms) arguments (2 * value.length + 2)
        (Statements.initial arguments) value = some (body, ⟨slots, dummies value⟩, []) ∧
      Denotes store (List.range arguments ++ fresh) p body ∧
      List.Forall₂ (fun q sort => ∃ v type, store[q]? = some ⟨.var v, type⟩ ∧ type.bound = true ∧
        type.sort = sort) fresh (dummies value) ∧
      ∀ (i j q q' : Nat) (type type' : ExprType), i < j → arguments ≤ j →
        (List.range arguments ++ fresh)[i]? = some q →
        (List.range arguments ++ fresh)[j]? = some q' →
        typeAt store q = some type → typeAt store q' = some type' →
        Disjoint type.deps type'.deps := by
  obtain ⟨fresh, whole, introduced, apart⟩ := unifyRun_names matched
  dsimp only at whole apart
  rw [unsavedPositions_arguments] at whole apart
  rw [whole, List.length_range] at apart
  have filled : List.Forall₂ (Filled store (unsavedPositions final.heap))
      ((List.range arguments).map (·, false)) (Statements.initial arguments).slots :=
    initial_filled fun x inside => ⟨loaded x inside, by
      rw [whole, List.getElem?_append_left (by simpa using inside)]; simp [inside]⟩
  obtain ⟨e, next, rest, decoded, _, denoted, heap, slots, grown, new, count, seen, onward⟩ :=
    (read_step built (by simp) arguments final (2 * value.length + 2)).1 (bound := p + 1)
      (state := Statements.initial arguments) (by omega) rfl (Nat.lt_succ_self p)
      (by simp [unsavedPositions_arguments, Statements.initial])
      (filled.imp fun entry slot held => by
        obtain ⟨_, rfl, denoted⟩ := held
        exact denoted) matched
  obtain rfl := unifyRun_definition_done rfl onward
  obtain ⟨held, sorts⟩ := next
  obtain rfl : sorts = dummies value := by simpa [dummies, Statements.initial] using seen
  exact ⟨held, e, fresh, decoded, whole ▸ denoted, introduced, apart⟩

/-! ## The type of what was read -/

/-- The declaration that an entry of the term table describes. -/
def termDeclaration (entry : TermEntry) : TermDecl :=
  ⟨Statements.context entry.args, entry.sort,
    entry.ret.deps.image fun rank => (Statements.boundPositions entry.args).getD rank rank⟩

/-- The terms that the tables declare. -/
def terms (tables : Tables) : TermSignature := fun t => (tables.terms[t]?).map termDeclaration

/-- An expression has the type of an allocated one: its sort, and it is a bound variable if that one
is. -/
def Typed (signature : TermSignature) (context : Context) (e : Preterm) (type : ExprType) : Prop :=
  Preterm.HasType signature context e [] type.sort ∧
    (type.bound = true → ∃ x, e = .var x ∧ context[x]? = some (.bound type.sort))

theorem Typed.fits {signature : TermSignature} {context : Context} {e : Preterm}
    {source target : ExprType} (typed : Typed signature context e source)
    (fits : source.fits target = true) (positions : List Nat) :
    Preterm.FitsBinder signature context e (Statements.binder positions target) := by
  obtain ⟨typed, bound⟩ := typed
  simp only [ExprType.fits, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
    at fits
  rw [fits.1] at typed bound
  unfold Statements.binder
  split
  · next isBound =>
    obtain ⟨x, rfl, known⟩ := bound (fits.2.resolve_left (by simp [isBound]))
    exact .bound known
  · exact .regular typed

theorem Typed.arguments {signature : TermSignature} {context : Context} (positions : List Nat) :
    ∀ {es : List Preterm} {types targets : List ExprType},
      List.Forall₂ (Typed signature context) es types →
      List.Forall₂ (fun source target => ExprType.fits source target = true) types targets →
      List.Forall₂ (Preterm.FitsBinder signature context) es
        (targets.map (Statements.binder positions))
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons typed others, .cons fits fitted =>
    .cons (typed.fits fits positions) (Typed.arguments positions others fitted)

/-- Variable `x` is allocated as the bound variable of rank `r`. -/
def Rank (store : List Alloc) (names : List Nat) (x r : Nat) : Prop :=
  ∃ q type, names[x]? = some q ∧ typeAt store q = some type ∧ type.bound = true ∧ type.deps = {r}

/-- A context describes the variables: a bound one has its sort and a rank, and any other one has
its sort and depends on no more variables than its allocation does. -/
def Describes (context : Context) (store : List Alloc) (names : List Nat) : Prop :=
  ∀ (x q : Nat) (type : ExprType), names[x]? = some q → typeAt store q = some type →
    (type.bound = true ∧ context[x]? = some (.bound type.sort) ∧ ∃ r, type.deps = {r}) ∨
    (type.bound = false ∧ ∃ deps, context[x]? = some (.regular type.sort deps) ∧
      ∀ y ∈ deps, ∃ r ∈ type.deps, Rank store names y r)

/-- The parts of an application that denotes an allocated one. -/
theorem Denotes.children {names : List Nat} {p : Nat} {args : List Nat} {types : List ExprType}
    {es : List Preterm} {R : Preterm → ExprType → Prop}
    (each : ∀ arg < p, ∀ e type, Denotes store names arg e → typeAt store arg = some type →
      R e type)
    (read : List.Forall₂ (fun arg type => arg < p ∧ typeAt store arg = some type) args types)
    (denoted : List.Forall₂ (Denotes store names) args es) : List.Forall₂ R es types := by
  induction read generalizing es with
  | nil => cases denoted; exact .nil
  | cons first _ ih =>
    cases denoted with
    | cons here denoted => exact .cons (each _ first.1 _ _ here first.2) (ih denoted)

/-- **What an allocated expression denotes has its type.** -/
theorem Denotes.typed (built : Applications tables mode store) {context : Context}
    {names : List Nat} (described : Describes context store names) (p : Nat) :
    ∀ (e : Preterm) (type : ExprType), Denotes store names p e → typeAt store p = some type →
      Typed (terms tables) context e type := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro e type denoted read
    cases denoted with
    | var found named =>
      rcases described _ _ _ named read with ⟨_, known, _⟩ | ⟨regular, _, known, _⟩
      · exact ⟨.var known, fun _ => ⟨_, rfl, known⟩⟩
      · exact ⟨.var known, fun bound => by simp [regular] at bound⟩
    | @app _ t args stored es found denoted =>
      obtain rfl : stored = type := by simpa [typeAt, found] using read
      obtain ⟨entry, types, known, rfl, children, fitted⟩ := built p t args _ found
      have declared : terms tables t = some (termDeclaration entry) := by simp [terms, known]
      refine ⟨(Preterm.HasType.term declared).applyArgs ?_, fun bound => nomatch bound⟩
      exact Typed.arguments _
        (Denotes.children (fun arg earlier => ih arg earlier) children denoted) fitted

/-! ## The free variables of what was read -/

theorem mem_foldl_sdiff (chosen : Finset Nat) (r : Nat) :
    ∀ (bounds : List (Finset Nat × Nat)) (deps : Finset Nat),
      r ∈ bounds.foldl (fun deps (bound, j) => if j ∈ chosen then deps \ bound else deps) deps ↔
        r ∈ deps ∧ ∀ entry ∈ bounds, entry.2 ∈ chosen → r ∉ entry.1
  | [], deps => by simp
  | (bound, j) :: bounds, deps => by
    rw [List.foldl_cons, mem_foldl_sdiff chosen r bounds]
    by_cases member : j ∈ chosen <;> simp [member, and_assoc]

theorem mem_foldl_union (chosen : Finset Nat) (r : Nat) :
    ∀ (bounds : List (Finset Nat × Nat)) (deps : Finset Nat),
      r ∈ bounds.foldl (fun deps (bound, j) => if j ∈ chosen then deps ∪ bound else deps) deps ↔
        r ∈ deps ∨ ∃ entry ∈ bounds, entry.2 ∈ chosen ∧ r ∈ entry.1
  | [], deps => by simp
  | (bound, j) :: bounds, deps => by
    rw [List.foldl_cons, mem_foldl_union chosen r bounds]
    by_cases member : j ∈ chosen <;> simp [member, or_assoc]

/-- The free variables of an application are computed from those of its arguments. -/
theorem freeSpine_applyArgs {signature : TermSignature} {context : Context} :
    ∀ {es : List Preterm} {head : Preterm} {args : List Preterm} {sets : List (Finset Nat)}
      {free : Finset Nat},
      Preterm.FreeSpine signature context (Preterm.applyArgs head es) args sets free →
      ∃ earlier, List.Forall₂ (Preterm.FreeVars signature context) es earlier ∧
        Preterm.FreeSpine signature context head (es ++ args) (earlier ++ sets) free
  | [], _, _, _, _, spine => ⟨[], .nil, spine⟩
  | e :: es, head, args, sets, free, spine => by
    obtain ⟨earlier, each, spine⟩ := freeSpine_applyArgs (es := es) (head := .app head e) spine
    cases spine with
    | app first spine => exact ⟨_ :: earlier, .cons first each, spine⟩

theorem boundPositions_append (first second : List ExprType) :
    Statements.boundPositions (first ++ second) = Statements.boundPositions first ++
      ((second.zipIdx first.length).filter (·.1.bound)).map (·.2) := by
  simp [Statements.boundPositions, List.zipIdx_append]

/-- What is known of an argument of an application: its free variables have ranks among its
dependencies, and a bound one is a variable. -/
def Covered (signature : TermSignature) (context : Context) (store : List Alloc) (names : List Nat)
    (e : Preterm) (type : ExprType) : Prop :=
  (∀ free, Preterm.FreeVars signature context e free →
    ∀ x ∈ free, ∃ r ∈ type.deps, Rank store names x r) ∧
  (type.bound = true → ∃ y r, e = .var y ∧ type.deps = {r} ∧ Rank store names y r)

/-- **The machine's dependencies cover the kernel's free variables**, for one application: the
contributions of the arguments, and the variables on which the result depends. -/
theorem appDeps_covers {signature : TermSignature} {context : Context} {names : List Nat}
    (apart : ∀ x y r, Rank store names x r → Rank store names y r → x = y)
    {targets : List ExprType} {ret : ExprType} {es : List Preterm} (remaining : List ExprType) :
    ∀ {first : List ExprType} {before rest : List Preterm} {sources : List ExprType}
      {sets : List (Finset Nat)} {bounds : List (Finset Nat)} {result : Finset Nat},
      targets = first ++ remaining → es = before ++ rest → before.length = first.length →
      bounds.length = (Statements.boundPositions first).length →
      (∀ (j : Nat) (b : Finset Nat), bounds[j]? = some b → ∃ position y r,
        (Statements.boundPositions targets)[j]? = some position ∧ es[position]? = some (.var y) ∧
          b = {r} ∧ Rank store names y r) →
      List.Forall₂ (Covered signature context store names) rest sources →
      List.Forall₂ (fun source target => ExprType.fits source target = true) sources remaining →
      List.Forall₂ (Preterm.FreeVars signature context) rest sets →
      FreeVariables.Contributions context (Statements.context targets) es
        (remaining.map (Statements.binder (Statements.boundPositions targets))) sets result →
      (∀ x ∈ result, ∃ r ∈ appDeps.go .definition ret remaining sources bounds,
        Rank store names x r) ∧
      ∀ j ∈ ret.deps, ∀ position x, (Statements.boundPositions targets)[j]? = some position →
        es[position]? = some (.var x) →
        ∃ r ∈ appDeps.go .definition ret remaining sources bounds, Rank store names x r := by
  induction remaining with
  | nil =>
    intro first before rest sources sets bounds result split splitEs lengths counted known covered
      fitted frees contributed
    cases fitted
    cases covered
    cases contributed
    refine ⟨by simp, fun j member position x found here => ?_⟩
    have inside : j < bounds.length := by
      rw [counted, ← List.append_nil first, ← split]
      exact (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨position', y, r, found', here', same, rank⟩ :=
      known j _ (List.getElem?_eq_getElem inside)
    obtain rfl : position = position' := Option.some.inj (found.symm.trans found')
    obtain rfl : x = y := by simpa using here.symm.trans here'
    refine ⟨r, ?_, rank⟩
    simp only [appDeps.go, ite_true, mem_foldl_union]
    exact .inr ⟨(bounds[j], j), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inside),
      member, by simp [same]⟩
  | cons target remaining ih =>
    intro first before rest sources sets bounds result split splitEs lengths counted known covered
      fitted frees contributed
    cases fitted with
    | @cons source _ sources _ fits fitted =>
    cases covered with
    | @cons e _ rest _ here covered =>
    cases frees with
    | @cons _ free _ sets firstFree frees =>
    have here' : targets = (first ++ [target]) ++ remaining := by simp [split]
    have splitEs' : es = (before ++ [e]) ++ rest := by simp [splitEs]
    have lengths' : (before ++ [e]).length = (first ++ [target]).length := by simp [lengths]
    cases bound : target.bound with
    | true =>
      rw [List.map_cons, show Statements.binder (Statements.boundPositions targets) target =
        .bound target.sort by simp [Statements.binder, bound]] at contributed
      cases contributed with
      | bound contributed =>
      have isBound : source.bound = true := by simp [ExprType.fits, bound] at fits; exact fits.2
      obtain ⟨y, r, rfl, deps, rank⟩ := here.2 isBound
      have place : (Statements.boundPositions targets)[(Statements.boundPositions first).length]? =
          some first.length := by
        rw [split, boundPositions_append]
        simp [bound]
      have both := ih (bounds := bounds ++ [source.deps]) here' splitEs' lengths'
        (by rw [boundPositions_append]; simp [counted, bound]) (fun j b found => ?_) covered fitted
        frees contributed
      · simpa only [appDeps.go, bound, ite_true] using both
      · rcases Nat.lt_or_ge j bounds.length with old | new
        · rw [List.getElem?_append_left old] at found
          exact known j b found
        · have inside := (List.getElem?_eq_some_iff.mp found).1
          obtain rfl : j = bounds.length := by simp at inside; omega
          obtain rfl : source.deps = b := by simpa using found
          exact ⟨first.length, y, r, counted ▸ place, by simp [splitEs, ← lengths], deps, rank⟩
    | false =>
      rw [List.map_cons, show Statements.binder (Statements.boundPositions targets) target =
        .regular target.sort (target.deps.image fun rank =>
          (Statements.boundPositions targets).getD rank rank) by
            simp [Statements.binder, bound]] at contributed
      cases contributed with
      | @regular _ _ _ excluded result _ _ images contributed =>
      obtain ⟨others, returned⟩ := ih here' splitEs' lengths'
        (by rw [boundPositions_append]; simp [counted, bound]) known covered fitted frees
        contributed
      rw [show appDeps.go .definition ret (target :: remaining) (source :: sources) bounds =
        bounds.zipIdx.foldl (fun deps (bound, j) => if j ∈ target.deps then deps \ bound else deps)
          source.deps ∪ appDeps.go .definition ret remaining sources bounds by
            simp [appDeps.go, bound]]
      refine ⟨fun x member => ?_, fun j member position x found named => ?_⟩
      · rcases Finset.mem_union.mp member with own | later
        · obtain ⟨inFree, kept⟩ := Finset.mem_sdiff.mp own
          obtain ⟨r, inDeps, rank⟩ := here.1 free firstFree x inFree
          refine ⟨r, Finset.mem_union_left _ ((mem_foldl_sdiff _ _ _ _).mpr ⟨inDeps, ?_⟩), rank⟩
          rintro ⟨b, j⟩ entry chosen inBound
          obtain ⟨position, y, r', found, named, rfl, rank'⟩ :=
            known j b (List.mem_zipIdx_iff_getElem?.mp entry)
          obtain rfl : r = r' := by simpa using inBound
          obtain rfl := apart x y r rank rank'
          have dependent : position ∈ target.deps.image fun rank =>
              (Statements.boundPositions targets).getD rank rank :=
            Finset.mem_image.mpr ⟨j, chosen, by simp [List.getD, found]⟩
          obtain ⟨z, image⟩ := images.defined position dependent
          obtain rfl : x = z := by simpa using named.symm.trans image.argument
          exact kept ((images.members x).mpr ⟨position, dependent, image⟩)
        · obtain ⟨r, inDeps, rank⟩ := others x later
          exact ⟨r, Finset.mem_union_right _ inDeps, rank⟩
      · obtain ⟨r, inDeps, rank⟩ := returned j member position x found named
        exact ⟨r, Finset.mem_union_right _ inDeps, rank⟩

/-- **The dependencies that the machine records for a definition's body cover its free
variables.** -/
theorem Denotes.free (built : Applications tables .definition store)
    (returns : ∀ (t : Nat) (entry : TermEntry), tables.terms[t]? = some entry →
      entry.ret.deps ⊆ Finset.range (Statements.boundPositions entry.args).length)
    {context : Context} {names : List Nat} (described : Describes context store names)
    (apart : ∀ x y r, Rank store names x r → Rank store names y r → x = y) (p : Nat) :
    ∀ (e : Preterm) (type : ExprType), Denotes store names p e → typeAt store p = some type →
      Covered (terms tables) context store names e type := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro e type denoted read
    cases denoted with
    | var found named =>
      rcases described _ _ _ named read with ⟨bound, known, r, deps⟩ | ⟨regular, _, known, free⟩
      · have rank : Rank store names _ r := ⟨_, _, named, read, bound, deps⟩
        refine ⟨fun set spine x member => ?_, fun _ => ⟨_, r, rfl, deps, rank⟩⟩
        cases spine with
        | var supported =>
          cases supported with
          | bound _ =>
            obtain rfl := Finset.mem_singleton.mp member
            exact ⟨r, by simp [deps], rank⟩
          | regular other => rw [known] at other; cases other
      · refine ⟨fun set spine x member => ?_, fun bound => by simp [regular] at bound⟩
        cases spine with
        | var supported =>
          cases supported with
          | bound other => rw [known] at other; cases other
          | regular same =>
            cases Option.some.inj (known.symm.trans same)
            exact free x member
    | @app _ t args stored es found denoted =>
      obtain rfl : stored = type := by simpa [typeAt, found] using read
      obtain ⟨entry, types, known, rfl, children, fitted⟩ := built p t args _ found
      refine ⟨fun set spine x member => ?_, fun bound => nomatch bound⟩
      obtain ⟨sets, frees, spine⟩ := freeSpine_applyArgs spine
      rw [List.append_nil, List.append_nil] at spine
      cases spine with
      | @term _ declaration _ _ contributed returned declared _ contributions images =>
      obtain rfl : declaration = termDeclaration entry := by
        simpa [terms, known] using declared.symm
      have covered := Denotes.children (fun arg earlier => ih arg earlier) children denoted
      obtain ⟨others, result⟩ := appDeps_covers apart (ret := entry.ret) entry.args (first := [])
        (before := []) (bounds := []) rfl rfl rfl rfl (fun j b found => by simp at found) covered
        fitted frees contributions
      rcases Finset.mem_union.mp member with early | late
      · exact others x early
      · obtain ⟨position, dependent, image⟩ := (images.members x).mp late
        obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp dependent
        have inside := Finset.mem_range.mp (returns t entry known chosen)
        refine result j chosen _ x ?_ image.argument
        simp [List.getD, inside]

end Mettapedia.Languages.MM0.MeTTa.StreamReading
