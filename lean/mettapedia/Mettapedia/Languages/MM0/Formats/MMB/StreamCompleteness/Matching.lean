module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Shared

/-!
# A unification stream matches the instances of what it describes

A statement or the body of a definition is stored as a stream of unification commands. The reader of statements turns the
stream into an expression (`Statements.decodeExpr`), and the proof machine matches it against an expression of its store
(`unifyRun`). If the machine's state is shared, the match succeeds for every instance of what is read:

* `match_expression`: the stream of an expression, on the position of one of its instances;
* `match_hypotheses`: the hypotheses of a statement, which come from the last to the first;
* `match_statement`: the whole statement of a theorem;
* `match_body`: the body of a definition, where the positions of the dummies must hold bound variables of their sorts on
  which nothing before them depends (`Introduces`).

`MeTTa.StreamReading` proves the converse, for any store: what a stream matches is what is read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (Decoding decodeExpr decodeExprs decodeHyps)
open MeTTa.MMBDefinitionUnificationSoundness (unsavedPositions unsavedPositions_append unsavedPositions_mem)

variable {tables : Tables} {mode : Mode} {args : List ExprType} {dummies : List Nat} {stage : Stage}
  {arity : Nat → Option Nat} {arguments : Nat}

/-! ## The dummies that are read -/

/-- Reading only adds dummies. -/
theorem read_dummies (fuel : Nat) :
    (∀ {state next : Decoding} {commands rest : List UnifyCmd} {source : Preterm},
      decodeExpr arity arguments fuel state commands = some (source, next, rest) → state.dummies <+: next.dummies) ∧
    (∀ {count : Nat} {state next : Decoding} {commands rest : List UnifyCmd} {sources : List Preterm},
      decodeExprs arity arguments fuel count state commands = some (sources, next, rest) →
      state.dummies <+: next.dummies) := by
  induction fuel with
  | zero =>
    refine ⟨(fun read => nomatch read), fun {count} _ _ _ _ _ read => ?_⟩
    cases count with
    | zero => cases read; exact List.prefix_rfl
    | succ count => cases read
  | succ fuel ih =>
    constructor
    · intro state next commands rest source read
      cases commands with
      | nil => cases read
      | cons command commands =>
        cases command with
        | term t =>
          obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨_, children, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          exact ih.2 children
        | termSave t =>
          obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨_, children, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          have grown := ih.2 children
          exact grown
        | ref index =>
          obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          exact List.prefix_rfl
        | dummy sort => cases read; exact List.prefix_append _ _
        | hyp => cases read
    · intro count state next commands rest sources read
      cases count with
      | zero => cases read; exact List.prefix_rfl
      | succ count =>
        obtain ⟨_, first, read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨_, others, read⟩ := Option.bind_eq_some_iff.mp read
        cases read
        exact (ih.1 first).trans (ih.2 others)

/-! ## Matching an expression -/

/-- What a slot of the reader has to do with an entry of the unifier's heap: the entry is the position of an instance of
the expression in the slot. A slot that is still being read is empty. -/
def Slot (held values : List Preterm) (entry : Nat × Bool) (slot : Option Preterm) : Prop :=
  ∀ source, slot = some source →
    ∃ image, Preterm.Substitutes (Substitution.ofList values) source image ∧ held[entry.1]? = some image

/-- The unifier's heap, without the saved applications, has the positions of the values of the variables read so far. -/
def Unsaved (held values : List Preterm) (heap : List (Nat × Bool)) (count : Nat) : Prop :=
  List.Forall₂ (fun p e => held[p]? = some e) (unsavedPositions heap) (values.take count)

/-- The values after the arguments may stand for dummies of these sorts: each is a bound variable of its sort, on which no
earlier value depends. -/
def Introduces (stage : Stage) (arguments : Nat) (values : List Preterm) (sorts : List Nat) : Prop :=
  ∀ (k sort p : Nat) (e : Preterm), sorts[k]? = some sort → values[arguments + k]? = some e →
    stage.held[p]? = some e → ∃ v type, stage.state.store[p]? = some ⟨.var v, type⟩ ∧ type.bound = true ∧
      type.sort = sort ∧ ∀ (i q : Nat) (e' : Preterm), i < arguments + k → values[i]? = some e' →
        stage.held[q]? = some e' → ∃ allocation, stage.state.store[q]? = some allocation ∧
          Disjoint allocation.type.deps type.deps

/-- **The stream of an expression matches every instance of it**, and the unifier goes on with what is below. The new
entries of its heap are instances of what is read into the new slots. -/
theorem match_expression (shared : Shared tables mode args dummies stage) {values : List Preterm} {sorts : List Nat}
    {way : UMode} (introduces : Introduces stage arguments values sorts) (definition : sorts = [] ∨ way = .definition)
    (fuel : Nat) :
    (∀ {state next : Decoding} {commands rest : List UnifyCmd} {source : Preterm},
      decodeExpr arity arguments fuel state commands = some (source, next, rest) → next.dummies <+: sorts →
      ∀ {image : Preterm} {p : Nat} {below : List Nat} {heap : List (Nat × Bool)} {main : List Elem} {hyps : List Nat},
      Preterm.Substitutes (Substitution.ofList values) source image → stage.held[p]? = some image →
      List.Forall₂ (Slot stage.held values) heap state.slots →
      Unsaved stage.held values heap (arguments + state.dummies.length) →
      ∃ more filled, next.slots = state.slots ++ filled ∧ List.Forall₂ (Slot stage.held values) more filled ∧
        Unsaved stage.held values (heap ++ more) (arguments + next.dummies.length) ∧
        unifyRun stage.state.store way ⟨p :: below, heap, main, hyps⟩ commands =
          unifyRun stage.state.store way ⟨below, heap ++ more, main, hyps⟩ rest) ∧
    (∀ {count : Nat} {state next : Decoding} {commands rest : List UnifyCmd} {sources : List Preterm},
      decodeExprs arity arguments fuel count state commands = some (sources, next, rest) → next.dummies <+: sorts →
      ∀ {images : List Preterm} {ps below : List Nat} {heap : List (Nat × Bool)} {main : List Elem} {hyps : List Nat},
      List.Forall₂ (Preterm.Substitutes (Substitution.ofList values)) sources images →
      List.Forall₂ (fun p e => stage.held[p]? = some e) ps images →
      List.Forall₂ (Slot stage.held values) heap state.slots →
      Unsaved stage.held values heap (arguments + state.dummies.length) →
      ∃ more filled, next.slots = state.slots ++ filled ∧ List.Forall₂ (Slot stage.held values) more filled ∧
        Unsaved stage.held values (heap ++ more) (arguments + next.dummies.length) ∧
        unifyRun stage.state.store way ⟨ps ++ below, heap, main, hyps⟩ commands =
          unifyRun stage.state.store way ⟨below, heap ++ more, main, hyps⟩ rest) := by
  have nothing : ∀ {state : Decoding} {images : List Preterm} {ps below : List Nat} {heap : List (Nat × Bool)}
      {main : List Elem} {hyps : List Nat} {commands : List UnifyCmd},
      List.Forall₂ (Preterm.Substitutes (Substitution.ofList values)) [] images →
      List.Forall₂ (fun p e => stage.held[p]? = some e) ps images →
      Unsaved stage.held values heap (arguments + state.dummies.length) →
      ∃ more filled, state.slots = state.slots ++ filled ∧ List.Forall₂ (Slot stage.held values) more filled ∧
        Unsaved stage.held values (heap ++ more) (arguments + state.dummies.length) ∧
        unifyRun stage.state.store way ⟨ps ++ below, heap, main, hyps⟩ commands =
          unifyRun stage.state.store way ⟨below, heap ++ more, main, hyps⟩ commands := by
    intro state images ps below heap main hyps commands substituted positions unsaved
    cases substituted
    cases positions
    exact ⟨[], [], (List.append_nil _).symm, .nil, by rwa [List.append_nil], by rw [List.append_nil]; rfl⟩
  induction fuel with
  | zero =>
    refine ⟨(fun read => nomatch read), fun {count} _ _ _ _ _ read => ?_⟩
    cases count with
    | zero => cases read; exact fun _ _ _ _ _ _ _ substituted positions _ unsaved => nothing substituted positions unsaved
    | succ count => cases read
  | succ fuel ih =>
    obtain ⟨one, many⟩ := ih
    constructor
    · intro state next commands rest source read within image p below heap main hyps substituted position slots unsaved
      cases commands with
      | nil => cases read
      | cons command commands =>
        cases command with
        | term t =>
          obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨⟨sources, middle, others⟩, children, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          obtain ⟨head, images, rfl, headed, each⟩ :=
            (Preterm.substitutes_applyArgs_iff _ _ _ _).mp substituted
          cases headed
          obtain ⟨ps, type, found, positions⟩ := shared.application position
          obtain ⟨more, filled, grown, new, unsaved, ran⟩ :=
            many children within (below := below) (main := main) (hyps := hyps) each positions slots unsaved
          refine ⟨more, filled, grown, new, unsaved, ?_⟩
          rw [← ran]
          simp [unifyRun, unifyStep, unifyTerm, found]
        | termSave t =>
          obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨⟨sources, middle, others⟩, children, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          obtain ⟨head, images, rfl, headed, each⟩ :=
            (Preterm.substitutes_applyArgs_iff _ _ _ _).mp substituted
          cases headed
          obtain ⟨ps, type, found, positions⟩ := shared.application position
          obtain ⟨more, filled, grown, new, unsaved, ran⟩ :=
            many children within (below := below) (heap := heap ++ [(p, true)]) (main := main) (hyps := hyps) each
              positions (List.rel_append slots (.cons (fun _ empty => nomatch empty) .nil))
              (by simpa [Unsaved, unsavedPositions_append, unsavedPositions] using unsaved)
          refine ⟨(p, true) :: more, some (Preterm.applyArgs (.term t) sources) :: filled, ?_,
            .cons (fun source same => ?_) new, by simpa using unsaved, ?_⟩
          · simp [grown]
          · cases same
            exact ⟨_, substituted, position⟩
          · rw [List.append_cons, ← ran]
            simp [unifyRun, unifyStep, unifyTerm, found]
        | ref index =>
          obtain ⟨source', found, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          obtain ⟨slot, found, filled⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨⟨entry, saved⟩, there, kept⟩ := forall₂_getElem? slots found
          obtain ⟨image', substituted', position'⟩ := kept source filled
          obtain rfl := substituted.deterministic substituted'
          obtain rfl := shared.same position position'
          exact ⟨[], [], (List.append_nil _).symm, .nil, by rwa [List.append_nil],
            by simp [unifyRun, unifyStep, there]⟩
        | dummy sort =>
          cases read
          have listed : sorts[state.dummies.length]? = some sort := getElem?_of_prefix within (by simp)
          obtain rfl : way = .definition := definition.resolve_left fun none => by simp [none] at listed
          cases substituted with
          | var value =>
            obtain ⟨v, type, found, bound, sorted, apart⟩ := introduces _ sort p image listed value position
            have disjoint : ∀ entry ∈ heap, (entry.2 || ((stage.state.store[entry.1]?).map
                (fun a => decide (Disjoint a.type.deps type.deps))).getD false) = true := by
              rintro ⟨q, saved⟩ member
              cases saved with
              | true => rfl
              | false =>
                obtain ⟨e, among, there⟩ := forall₂_mem_left unsaved q ((unsavedPositions_mem heap q).mpr member)
                obtain ⟨i, taken⟩ := List.getElem?_of_mem among
                rw [List.getElem?_take] at taken
                split at taken
                · next early =>
                  obtain ⟨allocation, stored, disjoint⟩ := apart i q e early taken there
                  simpa [stored] using disjoint
                · cases taken
            refine ⟨[(p, false)], [some _], rfl, .cons (fun source same => ?_) .nil, ?_, ?_⟩
            · cases same
              exact ⟨image, .var value, position⟩
            · have value : values[arguments + state.dummies.length]? = some image := value
              have longer : arguments + (state.dummies ++ [sort]).length = arguments + state.dummies.length + 1 := by
                simp [Nat.add_assoc]
              simp only [Unsaved, unsavedPositions_append, longer, List.take_add_one, value]
              exact List.rel_append unsaved (.cons position .nil)
            · have passes := List.all_eq_true.mpr disjoint
              simp [unifyRun, unifyStep, found, bound, sorted, passes]
        | hyp => cases read
    · intro count state next commands rest sources read within images ps below heap main hyps substituted positions slots
        unsaved
      cases count with
      | zero => cases read; exact nothing substituted positions unsaved
      | succ count =>
        obtain ⟨⟨first, middle, others⟩, here, read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨⟨later, last, remaining⟩, there, read⟩ := Option.bind_eq_some_iff.mp read
        cases read
        cases substituted with
        | cons image substituted =>
          cases positions with
          | cons position positions =>
            obtain ⟨more, filled, grown, new, unsaved, ran⟩ :=
              one here (((read_dummies fuel).2 there).trans within) (below := _ ++ below) (main := main) (hyps := hyps)
                image position slots unsaved
            obtain ⟨more', filled', grown', new', unsaved', ran'⟩ :=
              many there within (below := below) (main := main) (hyps := hyps) substituted positions
                (by rw [grown]; exact List.rel_append slots new) unsaved
            exact ⟨more ++ more', filled ++ filled', by rw [grown', grown, List.append_assoc],
              List.rel_append new new', by rwa [← List.append_assoc], by
                rw [List.cons_append, ran, ran', List.append_assoc]⟩

/-- The arguments with which the matching of a declaration begins. -/
theorem initial_slots {held first values : List Preterm} (within : first <+: values) {ps : List Nat}
    (positions : List.Forall₂ (fun p e => held[p]? = some e) ps first) :
    List.Forall₂ (Slot held values) (ps.map (·, false)) (Statements.initial first.length).slots ∧
      Unsaved held values (ps.map (·, false)) first.length := by
  constructor
  · rw [Statements.initial, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨by simp [positions.length_eq], fun i inside bounded source same => ?_⟩
    cases same
    have here := (List.forall₂_iff_get.mp positions).2 i inside (positions.length_eq ▸ inside)
    exact ⟨_, .var (by simpa [Substitution.ofList] using
      getElem?_of_prefix within (List.getElem?_eq_getElem (positions.length_eq ▸ inside))), by simpa using here⟩
  · have listed : unsavedPositions (ps.map (·, false)) = ps := by
      induction ps with
      | nil => rfl
      | cons p ps ih => simp [unsavedPositions]
    rw [Unsaved, listed, ← List.prefix_iff_eq_take.mp within]
    exact positions

/-! ## Statements and bodies -/

theorem forall₂_concat {α β : Type} {R : α → β → Prop} {as : List α} {a : α} {cs : List β}
    (related : List.Forall₂ R (as ++ [a]) cs) : ∃ bs b, cs = bs ++ [b] ∧ List.Forall₂ R as bs ∧ R a b := by
  induction as generalizing cs with
  | nil =>
    cases related with
    | cons here rest => cases rest; exact ⟨[], _, rfl, .nil, here⟩
  | cons _ _ ih =>
    cases related with
    | cons here rest =>
      obtain ⟨bs, b, rfl, first, last⟩ := ih rest
      exact ⟨_ :: bs, b, rfl, .cons here first, last⟩

/-- **The hypotheses of a statement.** When a theorem is applied, the proofs of its premises lie on the stack, the last
one on top; when a proof is finished, the recorded hypotheses are compared, the last one first. -/
theorem match_hypotheses (shared : Shared tables mode args dummies stage) {values : List Preterm} (fuel : Nat) :
    ∀ {state : Decoding} {commands : List UnifyCmd} {hypotheses : List Preterm},
      decodeHyps arity arguments fuel state commands = some hypotheses → state.dummies = [] →
      ∀ {images : List Preterm} {ps : List Nat} {heap : List (Nat × Bool)},
      List.Forall₂ (Preterm.Substitutes (Substitution.ofList values)) hypotheses images →
      List.Forall₂ (fun p e => stage.held[p]? = some e) ps images →
      List.Forall₂ (Slot stage.held values) heap state.slots → Unsaved stage.held values heap arguments →
      (∀ rest hyps, ∃ heap', unifyRun stage.state.store .apply
          ⟨[], heap, (ps.map Elem.proof).reverse ++ rest, hyps⟩ commands = some ⟨[], heap', rest, hyps⟩) ∧
      ∀ main, ∃ heap', unifyRun stage.state.store .statement ⟨[], heap, main, ps.reverse⟩ commands =
          some ⟨[], heap', main, []⟩ := by
  have nothing : ∀ {images : List Preterm} {ps : List Nat} {heap : List (Nat × Bool)},
      List.Forall₂ (Preterm.Substitutes (Substitution.ofList values)) [] images →
      List.Forall₂ (fun p e => stage.held[p]? = some e) ps images →
      (∀ rest hyps, ∃ heap', unifyRun stage.state.store .apply
          ⟨[], heap, (ps.map Elem.proof).reverse ++ rest, hyps⟩ [] = some ⟨[], heap', rest, hyps⟩) ∧
      ∀ main, ∃ heap', unifyRun stage.state.store .statement ⟨[], heap, main, ps.reverse⟩ [] =
          some ⟨[], heap', main, []⟩ := by
    intro images ps heap substituted positions
    cases substituted
    cases positions
    exact ⟨fun rest hyps => ⟨heap, by simp [unifyRun]⟩, fun main => ⟨heap, by simp [unifyRun]⟩⟩
  induction fuel with
  | zero =>
    intro state commands hypotheses read _ images ps heap substituted positions _ _
    cases commands with
    | nil => cases read; exact nothing substituted positions
    | cons _ _ => cases read
  | succ fuel ih =>
    intro state commands hypotheses read closed images ps heap substituted positions slots unsaved
    cases commands with
    | nil => cases read; exact nothing substituted positions
    | cons command commands =>
      cases command with
      | hyp =>
        obtain ⟨⟨hypothesis, next, others⟩, first, read⟩ := Option.bind_eq_some_iff.mp read
        by_cases introduced : next.dummies ≠ []
        · simp [introduced] at read
        · have closed' : next.dummies = [] := not_not.mp introduced
          dsimp only at read
          rw [ite_eq_right introduced] at read
          obtain ⟨earlier, later, read⟩ := Option.bind_eq_some_iff.mp read
          cases read
          obtain ⟨images, image, rfl, substituted, here⟩ := forall₂_concat substituted
          obtain ⟨ps, p, rfl, positions, position⟩ := forall₂_concat positions.flip
          have matched := fun way main hyps => (match_expression (way := way) shared (sorts := [])
            (fun _ _ _ _ none => by simp at none) (.inl rfl) fuel).1 first (by simp [closed']) (below := [])
              (main := main) (hyps := hyps) here position slots (by simpa [closed] using unsaved)
          constructor
          · intro rest hyps
            obtain ⟨more, filled, grown, new, unsaved', ran⟩ :=
              matched .apply ((ps.map Elem.proof).reverse ++ rest) hyps
            obtain ⟨heap', ran'⟩ := (ih later closed' substituted positions.flip
              (by rw [grown]; exact List.rel_append slots new) (by simpa [closed'] using unsaved')).1 rest hyps
            exact ⟨heap', by simpa [unifyRun, unifyStep] using ran.trans ran'⟩
          · intro main
            obtain ⟨more, filled, grown, new, unsaved', ran⟩ := matched .statement main ps.reverse
            obtain ⟨heap', ran'⟩ := (ih later closed' substituted positions.flip
              (by rw [grown]; exact List.rel_append slots new) (by simpa [closed'] using unsaved')).2 main
            exact ⟨heap', by simpa [unifyRun, unifyStep] using ran.trans ran'⟩
      | _ => cases read

/-- **The statement of a theorem matches every instance of it**: where the theorem is applied, and where its own proof is
finished. -/
theorem match_statement (shared : Shared tables mode args dummies stage) {entry : ThmEntry} {declaration : TheoremDecl}
    (declared : Statements.theoremDecl tables.terms entry = some declaration) {values : List Preterm} {as : List Nat}
    (count : values.length = entry.args.length)
    (arguments : List.Forall₂ (fun p e => stage.held[p]? = some e) as values) {conclusion : Preterm} {p : Nat}
    (concluded : Preterm.Substitutes (Substitution.ofList values) declaration.conclusion conclusion)
    (position : stage.held[p]? = some conclusion) {premises : List Preterm} {ps : List Nat}
    (substituted : List.Forall₂ (Preterm.Substitutes (Substitution.ofList values)) declaration.hypotheses premises)
    (positions : List.Forall₂ (fun p e => stage.held[p]? = some e) ps premises) :
    (∀ rest hyps, ∃ heap, unifyRun stage.state.store .apply
        ⟨[p], as.map (·, false), (ps.map Elem.proof).reverse ++ rest, hyps⟩ entry.unify = some ⟨[], heap, rest, hyps⟩) ∧
      ∀ main, ∃ heap, unifyRun stage.state.store .statement ⟨[p], as.map (·, false), main, ps.reverse⟩ entry.unify =
        some ⟨[], heap, main, []⟩ := by
  obtain ⟨⟨conclusion', next, others⟩, first, read⟩ := Option.bind_eq_some_iff.mp declared
  by_cases introduced : next.dummies ≠ []
  · simp [introduced] at read
  have closed : next.dummies = [] := not_not.mp introduced
  dsimp only at read
  rw [ite_eq_right introduced] at read
  obtain ⟨hypotheses, later, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  rw [← count] at first later
  obtain ⟨slots, unsaved⟩ := initial_slots List.prefix_rfl arguments
  constructor
  · intro rest hyps
    obtain ⟨more, filled, grown, new, unsaved, ran⟩ := (match_expression (way := .apply) shared (sorts := [])
      (fun _ _ _ _ none => by simp at none) (.inl rfl) _).1 first (by simp [closed]) (below := [])
      (main := (ps.map Elem.proof).reverse ++ rest) (hyps := hyps) concluded position slots unsaved
    obtain ⟨heap, ran'⟩ := (match_hypotheses shared _ later closed substituted positions
      (by rw [grown]; exact List.rel_append slots new) (by simpa [closed] using unsaved)).1 rest hyps
    exact ⟨heap, ran.trans ran'⟩
  · intro main
    obtain ⟨more, filled, grown, new, unsaved, ran⟩ := (match_expression (way := .statement) shared (sorts := [])
      (fun _ _ _ _ none => by simp at none) (.inl rfl) _).1 first (by simp [closed]) (below := [])
      (main := main) (hyps := ps.reverse) concluded position slots unsaved
    obtain ⟨heap, ran'⟩ := (match_hypotheses shared _ later closed substituted positions
      (by rw [grown]; exact List.rel_append slots new) (by simpa [closed] using unsaved)).2 main
    exact ⟨heap, ran.trans ran'⟩

/-- **The body of a definition matches every instance of it** whose dummies are bound variables that nothing before them
depends on. -/
theorem match_body (shared : Shared tables mode args dummies stage) {first rest : List Preterm} {fuel : Nat}
    {value : List UnifyCmd} {body : Preterm} {state : Decoding}
    (read : decodeExpr arity first.length fuel (Statements.initial first.length) value = some (body, state, []))
    (introduces : Introduces stage first.length (first ++ rest) state.dummies) {as : List Nat}
    (arguments : List.Forall₂ (fun p e => stage.held[p]? = some e) as first) {image : Preterm} {p : Nat}
    (substituted : Preterm.Substitutes (Substitution.ofList (first ++ rest)) body image)
    (position : stage.held[p]? = some image) (main : List Elem) (hyps : List Nat) :
    ∃ heap, unifyRun stage.state.store .definition ⟨[p], as.map (·, false), main, hyps⟩ value =
      some ⟨[], heap, main, hyps⟩ := by
  obtain ⟨slots, unsaved⟩ := initial_slots (List.prefix_append first rest) arguments
  obtain ⟨more, _, _, _, _, ran⟩ := (match_expression shared introduces (.inr rfl) fuel).1 read List.prefix_rfl (below := [])
    (main := main) (hyps := hyps) substituted position slots unsaved
  exact ⟨as.map (·, false) ++ more, by rw [ran]; simp [unifyRun]⟩

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
