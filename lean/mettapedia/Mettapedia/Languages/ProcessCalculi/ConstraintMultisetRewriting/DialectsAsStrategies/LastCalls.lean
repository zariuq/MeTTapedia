module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SharedStacks
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithControlSimulation

/-!
# The frame of a clause, and when it goes

A clause that runs has a frame: the values of its variables. When it calls something, the frame has
to stay for what the clause does afterwards. When it calls something as the last thing it does,
nothing of the clause is left, and the frame of the callee can take its place: a recursive clause
becomes a loop. In a search with alternatives this is not always so, since an alternative that was
made inside the clause may still come back to it.

## The machine

A branch has a stack of clause frames (`ClauseFrame`). A frame holds the values of the variables of
its clause and what waits in its caller, `back`; so a return needs no frame of its own. The branch
runs code of the clause on top, or it tries the rules for a call (`Doing`). Rules are tried one
after the other. While some are left, a branch waits that will try them, and the last rule that is
tried leaves none (`tryRules`). Which rules are tried at all may be left to an index
(`Index.Complete`).

A last call takes the frame of its clause off the stack before the rules are tried
(`runInPlace`). That is all there is to it: the waiting alternatives of a call hold on to the frame
of its caller, and not to the frame of the clause that they are alternatives of.

## What is proved

* `frames_simulate`: for all programs and all code, whatever values it returns, the machine is the
  machine with captured return frames that opens all rules of a call at once (`equationRules`), in
  the sense of `Machines.CreditSimulation`.
* `frames_go_on_for_prolog`: with the frames of all branches in one arena, which is cut back after
  every move, clauses with control run as Prolog's search does, for every program and query, step by
  step. If a call tries at most `most` rules, the machine makes at most `4 * (most + 2)` steps for
  one of Prolog's search.
* Where the frames lie. A call that is not the last thing its clause does leaves the frame of the
  clause (`call_step`), and a last call doesn't (`last_call_step`). A new frame lies right above the
  highest place that is still wanted, by a branch that waits or by the caller (`enter_last`). While
  rules are left to try, the branch that waits for them wants the stack of the caller and no more
  (`enter_one_of_several`). So if nothing that waits was made while the clause ran, the frame of the
  callee takes the place of the clause's own (`last_call_is_a_jump`).

## What is assumed

An index leaves out only rules that would not be entered, and keeps the order of the others.

## What is not covered

Frames are written once, when a rule is entered. Not covered are frames that shrink while their
clause runs, and variables of a clause that get their place in the frame later. The values in a
frame are terms: a term never points into a frame, so that it can outlive every frame.

## Related work

Clause frames with the place to go back to, and rules tried one after the other with one choice
point that is changed in place, are D. H. D. Warren's. That a frame may be given up before the last
call is in his *An Improved Prolog Implementation which Optimises Tail Recursion*, Logic Programming
Workshop, 1980.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs instArgs_congr argsSupport unifyAll capture reconstruct
    reconstruct_capture)
open Search.Commitment
open ClausesAsEquations (Truth)
open Mettapedia.Machines.SharedContinuation (Arena)
open Mettapedia.Machines.CreditSimulation (Machine Simulates GoesOnFor)

variable {Term Store Rel Op ε : Type}

/-! ## One rule at a time -/

section Enter

variable {L : TemplateLanguage Term} (S : StoreAlgebra Term Store Op) {X : ℕ → Type}

/-- Enter one rule: its variables are renamed apart and its head is unified with the call. -/
def enterOne (args : List Term) (σ : Store) (rule : Rule L X) : Option (Activation Term Store X) :=
  let fresh := S.fresh σ rule.slots
  (unifyAll S (instArgs L rule.params fresh.1) args fresh.2).map fun σ' =>
    ⟨rule.slots, fresh.1, σ', rule.body⟩

/-- The rules of a relation, in program order. -/
def rulesOf [DecidableEq Rel] (P : Program L Rel X) (rel : Rel) : List (Rule L X) :=
  (P.filter fun rule => rule.1 == rel).map Prod.snd

/-- A call enters the rules of its relation that can be entered. -/
theorem enter_eq [DecidableEq Rel] (P : Program L Rel X) (rel : Rel) (args : List Term)
    (σ : Store) : enter L S P rel args σ = (rulesOf P rel).filterMap (enterOne S args σ) := by
  simp only [rulesOf, List.filterMap_map]
  rfl

end Enter

/-- **An index**: which rules a call tries. -/
abbrev Index (L : TemplateLanguage Term) (Rel Op Store : Type) :=
  Program L Rel (Code L Rel Op) → Rel → List Term → Store → List (Rule L (Code L Rel Op))

/-- The index leaves out only rules that would not be entered, and keeps the order. -/
def Index.Complete [DecidableEq Rel] {L : TemplateLanguage Term} (S : StoreAlgebra Term Store Op)
    (pick : Index L Rel Op Store) : Prop :=
  ∀ P rel args σ, (pick P rel args σ).filterMap (enterOne S args σ) = enter L S P rel args σ

/-- To try all rules of the relation is an index. -/
theorem rulesOf_complete [DecidableEq Rel] {L : TemplateLanguage Term}
    (S : StoreAlgebra Term Store Op) :
    Index.Complete S fun (P : Program L Rel (Code L Rel Op)) rel _ _ => rulesOf P rel :=
  fun P rel args σ => (enter_eq S P rel args σ).symm

/-! ## Frames of clauses -/

/-- **The frame of a clause**: the values of its variables, and what waits in its caller for the
value of the call, over the `caller` variables of the frame below. If nothing waits, the value is an
answer. -/
structure ClauseFrame (L : TemplateLanguage Term) (Rel Op : Type) (T : Type) : Type where
  slots : ℕ
  cells : Fin slots → Term
  caller : ℕ
  back : List (Segment L Rel Op caller T)

/-- **What a branch does**: it runs code of the clause whose frame is on top of its stack, or it
tries these rules for a call, one after the other. -/
inductive Doing (L : TemplateLanguage Term) (Rel Op Store : Type) (T : Type) : Type where
  | run (slots : ℕ) (store : Store) (code : Code L Rel Op slots) (cutTo : T)
      (later : List (Segment L Rel Op slots T))
  | attempt (rules : List (Rule L (Code L Rel Op))) (args : List Term) (store : Store) (cutTo : T)
      (caller : ℕ) (back : List (Segment L Rel Op caller T))

section Scopes

variable {L : TemplateLanguage Term}

instance : Scoped (ClauseFrame L Rel Op) where
  rename f b := ⟨b.slots, b.cells, b.caller, b.back.map (rename f)⟩
  Mentions b s := ∃ g ∈ b.back, Mentions g s
  rename_id b := by rw [map_rename_id]
  rename_rename g f b := by rw [map_rename_rename]
  mentions_rename := by
    rintro _ _ f b t ⟨g, member, mentioned⟩
    obtain ⟨g', inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
    exact ⟨s, ⟨g', inside, named⟩, rfl⟩
  restrict b P inside := by
    obtain ⟨back, same⟩ := restrict_list b.back fun g member s named => inside s ⟨g, member, named⟩
    exact ⟨⟨b.slots, b.cells, b.caller, back⟩, by rw [same]⟩

instance : Scoped (Doing L Rel Op Store) where
  rename f
    | .run k σ code s later => .run k σ code (f s) (later.map (rename f))
    | .attempt rules args σ s caller back =>
        .attempt rules args σ (f s) caller (back.map (rename f))
  Mentions b s :=
    match b with
    | .run _ _ _ s' later => s' = s ∨ ∃ g ∈ later, Mentions g s
    | .attempt _ _ _ s' _ back => s' = s ∨ ∃ g ∈ back, Mentions g s
  rename_id b := by cases b <;> simp only [map_rename_id, id_eq]
  rename_rename g f b := by cases b <;> simp only [map_rename_rename, Function.comp_apply]
  mentions_rename := by
    rintro _ _ f (⟨k, σ, code, s', later⟩ | ⟨rules, args, σ, s', caller, back⟩) t
      (same | ⟨g, member, mentioned⟩)
    · exact ⟨s', .inl rfl, same⟩
    · obtain ⟨g', inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inr ⟨g', inside, named⟩, rfl⟩
    · exact ⟨s', .inl rfl, same⟩
    · obtain ⟨g', inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inr ⟨g', inside, named⟩, rfl⟩
  restrict b P inside := by
    cases b with
    | run k σ code s' later =>
        obtain ⟨later', same⟩ := restrict_list later fun g member s named =>
          inside s (.inr ⟨g, member, named⟩)
        exact ⟨.run k σ code ⟨s', inside s' (.inl rfl)⟩ later', by simp only [same]⟩
    | attempt rules args σ s' caller back =>
        obtain ⟨back', same⟩ := restrict_list back fun g member s named =>
          inside s (.inr ⟨g, member, named⟩)
        exact ⟨.attempt rules args σ ⟨s', inside s' (.inl rfl)⟩ caller back', by simp only [same]⟩

end Scopes

/-- A branch of the machine: what it does, and the frames of the clauses it is in. -/
abbrev InFrames (L : TemplateLanguage Term) (Rel Op Store : Type) :=
  Framed (Doing L Rel Op Store) (ClauseFrame L Rel Op)

section Frames

variable {L : TemplateLanguage Term} {T T' : Type}

/-- The frame of the clause that runs. On an empty stack it is a frame without variables, whose
caller waits for nothing. -/
def topFrame (frames : List (ClauseFrame L Rel Op T)) : ClauseFrame L Rel Op T :=
  frames.headD ⟨0, Fin.elim0, 0, []⟩

theorem topFrame_rename (f : T → T') (frames : List (ClauseFrame L Rel Op T)) :
    topFrame (frames.map (rename f)) = rename f (topFrame frames) := by
  cases frames <;> rfl

variable [Inhabited Term]

/-- The values of a frame, as code over `k` variables reads them. -/
def ClauseFrame.values (b : ClauseFrame L Rel Op T) (k : ℕ) : Fin k → Term := fun i =>
  if inside : i.val < b.slots then b.cells ⟨i.val, inside⟩ else default

theorem ClauseFrame.values_self (b : ClauseFrame L Rel Op T) : b.values b.slots = b.cells := by
  funext i
  simp only [ClauseFrame.values, i.isLt, dite_true, Fin.eta]

theorem ClauseFrame.values_rename (f : T → T') (b : ClauseFrame L Rel Op T) (k : ℕ) :
    (rename f b).values k = b.values k := rfl

end Frames

/-! ## The machine -/

section Machine

variable (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op) [Inhabited Term]

/-- A segment receives the value it waits for, while the frame of its clause is on top. -/
def Segment.receiveInPlace {k : ℕ} {T : Type} (values : Fin k → Term) (σ : Store) (value : Term)
    (later : List (Segment L Rel Op k T)) :
    Segment L Rel Op k T → Move (InFrames L Rel Op Store) (Term × Store) ε T
  | .bind p rest s =>
      match S.unify (L.inst p values) value σ with
      | some σ' => .next ⟨.run k σ' rest s later, []⟩
      | none => .split []
  | .commit scope rest s => .commit scope ⟨.run k σ rest s later, []⟩

/-- **What code does next**, with the frames of clauses in place: how many frames it takes off, and
its move. A value goes to the segment that waits for it in the clause, or in the caller, and then
the frame goes. A call that is the last thing the clause does takes its frame off as well: the
callee returns to where the clause would have returned. Everything else leaves the frames alone. -/
def runInPlace (pick : Index L Rel Op Store) (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) {k : ℕ} {T : Type} (σ : Store)
    (frames : List (ClauseFrame L Rel Op T)) :
    Code L Rel Op k → T → List (Segment L Rel Op k T) →
      ℕ × Move (InFrames L Rel Op Store) (Term × Store) ε T
  | .ret v, _, segment :: later =>
      (0, segment.receiveInPlace L S ((topFrame frames).values k) σ
        (L.inst v ((topFrame frames).values k)) later)
  | .ret v, _, [] =>
      match (topFrame frames).back with
      | [] => (0, .answer (L.inst v ((topFrame frames).values k), σ))
      | segment :: later =>
          (1, segment.receiveInPlace L S
            ((topFrame frames.tail).values (topFrame frames).caller) σ
            (L.inst v ((topFrame frames).values k)) later)
  | .fail, _, _ => (0, .split [])
  | .call rel args, _, later =>
      match R.unknown rel with
      | some e => (0, .raise e)
      | none =>
          match later with
          | [] => (1, .split [.inr ⟨.attempt
              (pick E rel (instArgs L args ((topFrame frames).values k)) σ)
              (instArgs L args ((topFrame frames).values k)) σ none (topFrame frames).caller
              ((topFrame frames).back.map (rename some)), []⟩])
          | segment :: later => (0, .split [.inr ⟨.attempt
              (pick E rel (instArgs L args ((topFrame frames).values k)) σ)
              (instArgs L args ((topFrame frames).values k)) σ none k
              ((segment :: later).map (rename some)), []⟩])
  | .run goal rest, s, later =>
      match perform S R (goal.map fun t => L.inst t ((topFrame frames).values k)) σ with
      | .yes σ' => (0, .next ⟨.run k σ' rest s later, []⟩)
      | .no => (0, .split [])
      | .raise e => (0, .raise e)
  | .branch goals yes no, s, later =>
      match performAll S R (goals.map (Local.map fun t => L.inst t ((topFrame frames).values k)))
          σ with
      | .yes σ' => (0, .next ⟨.run k σ' yes s later, []⟩)
      | .no => (0, .next ⟨.run k σ no s later, []⟩)
      | .raise e => (0, .raise e)
  | .letE p c rest, s, later => runInPlace pick E R σ frames c s (.bind p rest s :: later)
  | .cut rest, s, later => (0, .commit s ⟨.run k σ rest s later, []⟩)
  | .disj l r, s, later =>
      (0, .split [.inr ⟨.run k σ l (some s) (later.map (rename some)), []⟩,
        .inr ⟨.run k σ r (some s) (later.map (rename some)), []⟩])
  | .ifThen t y, s, later =>
      (0, .split [.inr ⟨.run k σ t none (.commit none y (some s) :: later.map (rename some)), []⟩])
  | .ifThenElse t y n, s, later =>
      (0, .fork ⟨.run k σ t .first (.commit .whole y (.outer s) :: later.map (rename .outer)), []⟩
        ⟨.run k σ n s later, []⟩)
  | .softIfThenElse t y n, s, later =>
      (0, .fork ⟨.run k σ t .first (.commit .second y (.outer s) :: later.map (rename .outer)), []⟩
        ⟨.run k σ n s later, []⟩)

/-- **Trying the rules for a call one after the other.** A rule that is entered puts its frame on
the stack. While rules are left a branch waits that will try them; the last one leaves none. -/
def tryRules {T : Type} (args : List Term) (σ : Store) (s : T) (caller : ℕ)
    (back : List (Segment L Rel Op caller T)) :
    List (Rule L (Code L Rel Op)) → Move (InFrames L Rel Op Store) (Term × Store) ε T
  | [] => .split []
  | rule :: rules =>
      match enterOne S args σ rule with
      | none => .next ⟨.attempt rules args σ s caller back, []⟩
      | some a =>
          match rules with
          | [] => .next ⟨.run a.slots a.store a.body s [], [⟨a.slots, a.frame, caller, back⟩]⟩
          | next :: rules => .split
              [.inr ⟨.run a.slots a.store a.body (some s) [],
                [⟨a.slots, a.frame, caller, back.map (rename some)⟩]⟩,
                .inr ⟨.attempt (next :: rules) args σ (some s) caller (back.map (rename some)), []⟩]

/-- **The rules of the machine with the frames of clauses in place.** -/
def frameRules (pick : Index L Rel Op Store) (W : World L Store Rel Op ε (Code L Rel Op)) :
    List (Term × Store) → StackRules (Doing L Rel Op Store) (ClauseFrame L Rel Op) (Term × Store) ε :=
  fun answers _ doing frames =>
    match doing with
    | .run _ σ code s later =>
        runInPlace L S pick (W.program (answers.map Prod.snd)) (W.errors (answers.map Prod.snd)) σ
          frames code s later
    | .attempt rules args σ s caller back => (0, tryRules L S args σ s caller back rules)

end Machine

/-! ### The machine uses scopes only as names -/

section Naturality

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [Inhabited Term] {k : ℕ}
  {T T' : Type}

omit [Inhabited Term] in
theorem receiveInPlace_natural (f : T → T') (values : Fin k → Term) (σ : Store) (value : Term)
    (g : Segment L Rel Op k T) (later : List (Segment L Rel Op k T)) :
    (rename f g).receiveInPlace (ε := ε) L S values σ value (later.map (rename f)) =
      (g.receiveInPlace L S values σ value later).rename f := by
  cases g with
  | bind p rest s =>
      change (match S.unify (L.inst p values) value σ with
        | some σ' => _
        | none => _) = Move.rename f (match S.unify (L.inst p values) value σ with
        | some σ' => _
        | none => _)
      cases S.unify (L.inst p values) value σ <;> rfl
  | commit scope rest s => rfl

theorem runInPlace_natural (pick : Index L Rel Op Store) (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) (f : T → T') (σ : Store)
    (frames : List (ClauseFrame L Rel Op T)) (code : Code L Rel Op k) (s : T)
    (later : List (Segment L Rel Op k T)) :
    runInPlace L S pick E R σ (frames.map (rename f)) code (f s) (later.map (rename f)) =
      ((runInPlace L S pick E R σ frames code s later).1,
        (runInPlace L S pick E R σ frames code s later).2.rename f) := by
  induction code generalizing s later with
  | ret v =>
      cases later with
      | cons g later =>
          simp only [List.map_cons, runInPlace, topFrame_rename, ClauseFrame.values_rename,
            receiveInPlace_natural]
      | nil =>
          rcases frames with _ | ⟨⟨slots, cells, caller, _ | ⟨g, later⟩⟩, below⟩
          · rfl
          · rfl
          · cases below <;>
              exact congrArg (Prod.mk 1) (receiveInPlace_natural f _ σ _ g later)
  | fail => rfl
  | call rel args =>
      simp only [runInPlace]
      cases R.unknown rel with
      | some e => rfl
      | none =>
          cases later with
          | nil =>
              cases frames with
              | nil => rfl
              | cons b below =>
                  exact congrArg (fun back : List (Segment L Rel Op b.caller (Option T')) =>
                    ((1, .split [.inr ⟨.attempt (pick E rel (instArgs L args (b.values k)) σ)
                        (instArgs L args (b.values k)) σ none b.caller back, []⟩]) :
                      ℕ × Move (InFrames L Rel Op Store) (Term × Store) ε T'))
                    (map_some_rename f b.back)
          | cons g later =>
              rw [topFrame_rename]
              exact congrArg (fun back : List (Segment L Rel Op k (Option T')) =>
                ((0, .split [.inr ⟨.attempt
                    (pick E rel (instArgs L args ((topFrame frames).values k)) σ)
                    (instArgs L args ((topFrame frames).values k)) σ none k back, []⟩]) :
                  ℕ × Move (InFrames L Rel Op Store) (Term × Store) ε T'))
                (map_some_rename f (g :: later))
  | run goal rest _ =>
      simp only [runInPlace, topFrame_rename, ClauseFrame.values_rename]
      cases perform S R (goal.map fun t => L.inst t ((topFrame frames).values k)) σ <;> rfl
  | branch goals yes no _ _ =>
      simp only [runInPlace, topFrame_rename, ClauseFrame.values_rename]
      cases performAll S R
        (goals.map (Local.map fun t => L.inst t ((topFrame frames).values k))) σ <;> rfl
  | letE p bound rest ih _ => exact ih s (.bind p rest s :: later)
  | cut rest _ => rfl
  | disj l r _ _ =>
      simp only [runInPlace, map_some_rename]
      rfl
  | ifThen t y _ _ =>
      simp only [runInPlace, map_some_rename]
      rfl
  | ifThenElse t y n _ _ _ =>
      simp only [runInPlace, map_outer_rename]
      rfl
  | softIfThenElse t y n _ _ _ =>
      simp only [runInPlace, map_outer_rename]
      rfl

omit [Inhabited Term] in
theorem tryRules_natural (f : T → T') (args : List Term) (σ : Store) (s : T) (caller : ℕ)
    (back : List (Segment L Rel Op caller T)) (rules : List (Rule L (Code L Rel Op))) :
    tryRules (ε := ε) L S args σ (f s) caller (back.map (rename f)) rules =
      (tryRules L S args σ s caller back rules).rename f := by
  cases rules with
  | nil => rfl
  | cons rule rules =>
      simp only [tryRules]
      cases enterOne S args σ rule with
      | none => rfl
      | some a =>
          cases rules with
          | nil => rfl
          | cons next rules =>
              simp only [map_some_rename]
              rfl

theorem frameRules_natural (pick : Index L Rel Op Store)
    (W : World L Store Rel Op ε (Code L Rel Op)) (answers : List (Term × Store)) :
    (frameRules L S pick W answers).Natural := by
  rintro T T' f (⟨k, σ, code, s, later⟩ | ⟨rules, args, σ, s, caller, back⟩) frames
  · exact runInPlace_natural pick _ _ f σ frames code s later
  · exact congrArg (Prod.mk 0) (tryRules_natural f args σ s caller back rules)

end Naturality

/-! ### The scopes of a branch are nested -/

section Nesting

variable {L : TemplateLanguage Term} {T : Type}

/-- What the clauses in a stack may still commit to, the newest first. -/
def framesUses (frames : List (ClauseFrame L Rel Op T)) : List (Use T) :=
  frames.flatMap fun b => b.back.flatMap Segment.uses

/-- What the clause on top may still commit to. -/
def Doing.uses : Doing L Rel Op Store T → List (Use T)
  | .run _ _ _ s later => .cut s :: later.flatMap Segment.uses
  | .attempt _ _ _ s _ back => .cut s :: back.flatMap Segment.uses

/-- What a branch may still commit to, in the order in which it comes to it. -/
def branchUses (b : InFrames L Rel Op Store T) : List (Use T) :=
  b.state.uses ++ framesUses b.frames

theorem mentions_branchUses {b : InFrames L Rel Op Store T} {s : T} (mentioned : Mentions b s) :
    .cut s ∈ branchUses b ∨ .arrow s ∈ branchUses b := by
  rcases b with ⟨doing, frames⟩
  simp only [branchUses, List.mem_append]
  rcases mentioned with mentioned | ⟨g, member, mentioned⟩
  · have here : .cut s ∈ doing.uses ∨ .arrow s ∈ doing.uses := by
      rcases doing with ⟨k, σ, code, s', later⟩ | ⟨rules, args, σ, s', caller, back⟩
      all_goals
        rcases mentioned with rfl | mentioned
        · exact .inl (List.mem_cons_self ..)
        · exact (segments_mentions mentioned).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    exact here.imp .inl .inl
  · exact (segments_mentions mentioned).imp
      (fun h => .inr (List.mem_flatMap.mpr ⟨g, member, h⟩))
      fun h => .inr (List.mem_flatMap.mpr ⟨g, member, h⟩)

variable {S : StoreAlgebra Term Store Op}

theorem receiveInPlace_keeps {k : ℕ} {values : Fin k → Term} {σ : Store} {value : Term} {j : ℕ}
    {g : Segment L Rel Op k Height} {later : List (Segment L Rel Op k Height)}
    {rest : List (ClauseFrame L Rel Op Height)}
    (nested : Nested j (g.uses ++ (later.flatMap Segment.uses ++ framesUses rest))) :
    ((g.receiveInPlace (ε := ε) L S values σ value later).onto rest).Keeps
      (fun j (b : InFrames L Rel Op Store Height) => Nested j (branchUses b)) j := by
  cases g with
  | bind p next s =>
      simp only [Segment.receiveInPlace]
      split
      · exact nested
      · simp [Move.onto, Move.Keeps]
  | commit scope next s => exact nested.2

/-- What a branch of a split may commit to, back under the names of the branch that split. -/
theorem inSplit_uses (j : ℕ) (frames : List (ClauseFrame L Rel Op Height)) :
    framesUses ((frames.map (rename some)).map (rename (heights.inSplit j))) =
      framesUses frames := by
  rw [inSplit_some]

theorem inFork_uses (j : ℕ) (frames : List (ClauseFrame L Rel Op Height)) :
    framesUses ((frames.map (rename Inside.outer)).map (rename (heights.inFork j))) =
      framesUses frames := by
  rw [inFork_outer]

variable [Inhabited Term]

/-- **Every move of code keeps the scopes of its branch nested.** -/
theorem runInPlace_keeps (pick : Index L Rel Op Store) (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) {k : ℕ} (σ : Store)
    (frames : List (ClauseFrame L Rel Op Height)) (code : Code L Rel Op k) (s : Height)
    (later : List (Segment L Rel Op k Height)) (j : ℕ)
    (nested : Nested j (.cut s :: (later.flatMap Segment.uses ++ framesUses frames))) :
    ((runInPlace L S pick E R σ frames code s later).2.onto
        (frames.drop (runInPlace L S pick E R σ frames code s later).1)).Keeps
      (fun j (b : InFrames L Rel Op Store Height) => Nested j (branchUses b)) j := by
  induction code generalizing s later with
  | ret v =>
      cases later with
      | cons g later =>
          exact receiveInPlace_keeps (rest := frames) (by
            simpa only [List.flatMap_cons, List.append_assoc] using nested.tail)
      | nil =>
          rcases frames with _ | ⟨⟨slots, cells, caller, _ | ⟨g, later⟩⟩, below⟩
          · simp [runInPlace, topFrame, Move.onto, Move.Keeps]
          · simp [runInPlace, topFrame, Move.onto, Move.Keeps]
          · have inside := nested.tail
            simp only [List.flatMap_nil, List.nil_append, framesUses, List.flatMap_cons,
              List.append_assoc] at inside
            exact receiveInPlace_keeps (rest := below) inside
  | fail => simp [runInPlace, Move.onto, Move.Keeps]
  | call rel args =>
      simp only [runInPlace]
      cases R.unknown rel with
      | some e => simp [Move.onto, Move.Keeps]
      | none =>
          cases later with
          | nil =>
              intro b member after
              rw [Sum.inr.inj (List.mem_singleton.mp member)]
              change Nested (j + after) (.cut (.upFrom j) ::
                (((((topFrame frames).back.map (rename some)).map
                    (rename (heights.inSplit j))).flatMap Segment.uses) ++
                  framesUses (((frames.drop 1).map (rename some)).map
                    (rename (heights.inSplit j)))))
              rw [inSplit_some, inSplit_uses]
              refine ⟨j, Nat.le_add_right .., rfl, ?_⟩
              cases frames with
              | nil => exact nested.tail
              | cons b below =>
                  change Nested j (b.back.flatMap Segment.uses ++ framesUses below)
                  simpa only [List.flatMap_nil, List.nil_append, framesUses, List.flatMap_cons]
                    using nested.tail
          | cons g later =>
              intro b member after
              rw [Sum.inr.inj (List.mem_singleton.mp member)]
              change Nested (j + after) (.cut (.upFrom j) ::
                ((((g :: later).map (rename some)).map
                    (rename (heights.inSplit j))).flatMap Segment.uses ++
                  framesUses ((frames.map (rename some)).map (rename (heights.inSplit j)))))
              rw [inSplit_some, inSplit_uses]
              exact ⟨j, Nat.le_add_right .., rfl, nested.tail⟩
  | run goal rest _ =>
      simp only [runInPlace]
      cases perform S R (goal.map fun t => L.inst t ((topFrame frames).values k)) σ with
      | yes σ' => exact nested
      | no => simp [Move.onto, Move.Keeps]
      | raise e => simp [Move.onto, Move.Keeps]
  | branch goals yes no _ _ =>
      simp only [runInPlace]
      cases performAll S R
          (goals.map (Local.map fun t => L.inst t ((topFrame frames).values k))) σ with
      | yes σ' => exact nested
      | no => exact nested
      | raise e => simp [Move.onto, Move.Keeps]
  | letE p bound rest ih _ => exact ih s (.bind p rest s :: later) nested.again
  | cut rest _ => exact nested.after_cut
  | disj l r _ _ =>
      have both : ∀ after, Nested (j + after) (.cut s ::
          (((later.map (rename some)).map (rename (heights.inSplit j))).flatMap Segment.uses ++
            framesUses ((frames.map (rename some)).map (rename (heights.inSplit j))))) := by
        intro after
        rw [inSplit_some, inSplit_uses]
        exact nested.mono (Nat.le_add_right ..)
      intro b member after
      rcases List.mem_cons.mp member with same | member
      · rw [Sum.inr.inj same]
        exact both after
      · rw [Sum.inr.inj (List.mem_singleton.mp member)]
        exact both after
  | ifThen t y _ _ =>
      intro b member after
      rw [Sum.inr.inj (List.mem_singleton.mp member)]
      change Nested (j + after) (.cut (.upFrom j) :: .arrow (.upFrom j) :: .cut s ::
        (((later.map (rename some)).map (rename (heights.inSplit j))).flatMap Segment.uses ++
          framesUses ((frames.map (rename some)).map (rename (heights.inSplit j)))))
      rw [inSplit_some, inSplit_uses]
      exact ⟨j, Nat.le_add_right .., rfl, le_refl j, by simpa [heights] using nested⟩
  | ifThenElse t y n _ _ _ =>
      refine ⟨?_, nested⟩
      change Nested (j + 1) (.cut (.upFrom (j + 1)) :: .arrow (.upFrom j) :: .cut s ::
        (((later.map (rename Inside.outer)).map (rename (heights.inFork j))).flatMap Segment.uses ++
          framesUses ((frames.map (rename Inside.outer)).map (rename (heights.inFork j)))))
      rw [inFork_outer, inFork_uses]
      exact ⟨j + 1, le_rfl, rfl, Nat.le_succ j, by simpa [heights] using nested⟩
  | softIfThenElse t y n _ _ _ =>
      refine ⟨?_, nested⟩
      change Nested (j + 1) (.cut (.upFrom (j + 1)) :: .arrow (.only j) :: .cut s ::
        (((later.map (rename Inside.outer)).map (rename (heights.inFork j))).flatMap Segment.uses ++
          framesUses ((frames.map (rename Inside.outer)).map (rename (heights.inFork j)))))
      rw [inFork_outer, inFork_uses]
      exact ⟨j + 1, le_rfl, rfl, Nat.lt_succ_self j, by simpa [heights] using nested⟩

omit [Inhabited Term] in
theorem tryRules_keeps (args : List Term) (σ : Store) (s : Height) (caller : ℕ)
    (back : List (Segment L Rel Op caller Height)) (rules : List (Rule L (Code L Rel Op)))
    (frames : List (ClauseFrame L Rel Op Height)) (j : ℕ)
    (nested : Nested j (.cut s :: (back.flatMap Segment.uses ++ framesUses frames))) :
    ((tryRules (ε := ε) L S args σ s caller back rules).onto frames).Keeps
      (fun j (b : InFrames L Rel Op Store Height) => Nested j (branchUses b)) j := by
  cases rules with
  | nil => simp [tryRules, Move.onto, Move.Keeps]
  | cons rule rules =>
      simp only [tryRules]
      cases enterOne S args σ rule with
      | none => exact nested
      | some a =>
          cases rules with
          | nil => exact nested
          | cons next rules =>
              have both : ∀ after, Nested (j + after) (.cut s ::
                  (((back.map (rename some)).map (rename (heights.inSplit j))).flatMap
                      Segment.uses ++
                    framesUses ((frames.map (rename some)).map (rename (heights.inSplit j))))) := by
                intro after
                rw [inSplit_some, inSplit_uses]
                exact nested.mono (Nat.le_add_right ..)
              intro b member after
              rcases List.mem_cons.mp member with same | member
              · rw [Sum.inr.inj same]
                exact both after
              · rw [Sum.inr.inj (List.mem_singleton.mp member)]
                exact both after

/-- **No commitment of the machine goes wrong**: the scopes of its branches are nested, under every
program and every index. -/
theorem frameRules_nesting (pick : Index L Rel Op Store)
    (W : World L Store Rel Op ε (Code L Rel Op)) (answers : List (Term × Store)) :
    Search.Commitment.Nesting (frameRules L S pick W answers).own
      fun j (b : InFrames L Rel Op Store Height) => Nested j (branchUses b) where
  below nested _ mentioned := nested.below (mentions_branchUses mentioned)
  move := by
    rintro j ⟨⟨k, σ, code, s, later⟩ | ⟨rules, args, σ, s, caller, back⟩, frames⟩ nested
    · exact runInPlace_keeps pick _ _ σ frames code s later j nested
    · exact tryRules_keeps args σ s caller back rules frames j nested

end Nesting

/-! ## The machine is the one with captured return frames -/

section Captured

variable (L : TemplateLanguage Term) [Inhabited Term] {T T' : Type}

/-- **The return frames that a stack of clause frames is**, when `later` waits in the clause on top,
whose code reads `k` variables. A call captures what `later` reads; here it stays in place. -/
def returnsOf : List (ClauseFrame L Rel Op T) → (k : ℕ) → List (Segment L Rel Op k T) →
    List (ReturnFrame L Rel Op T)
  | _, _, [] => []
  | [], k, g :: later =>
      push L ((topFrame ([] : List (ClauseFrame L Rel Op T))).values k) (g :: later) []
  | b :: below, k, g :: later =>
      push L (b.values k) (g :: later) (returnsOf below b.caller b.back)

/-- The return frames around the clause on top. -/
def returnsBelow (frames : List (ClauseFrame L Rel Op T)) : List (ReturnFrame L Rel Op T) :=
  returnsOf L frames.tail (topFrame frames).caller (topFrame frames).back

theorem returnsOf_nil (frames : List (ClauseFrame L Rel Op T)) (k : ℕ) :
    returnsOf L frames k [] = [] := by cases frames <;> rfl

/-- What waits in a clause is pushed on the return frames around it. -/
theorem returnsOf_cons (frames : List (ClauseFrame L Rel Op T)) {k : ℕ} (g : Segment L Rel Op k T)
    (later : List (Segment L Rel Op k T)) :
    returnsOf L frames k (g :: later) =
      push L ((topFrame frames).values k) (g :: later) (returnsBelow L frames) := by
  cases frames <;> rfl

theorem returnsOf_rename (f : T → T') (frames : List (ClauseFrame L Rel Op T)) (k : ℕ)
    (later : List (Segment L Rel Op k T)) :
    returnsOf L (frames.map (rename f)) k (later.map (rename f)) =
      (returnsOf L frames k later).map (rename f) := by
  induction frames generalizing k with
  | nil =>
      cases later with
      | nil => rfl
      | cons g later => exact push_rename f _ (g :: later) []
  | cons b below ih =>
      cases later with
      | nil => rfl
      | cons g later =>
          have inner := ih b.caller b.back
          change push L (b.values k) ((g :: later).map (rename f))
            (returnsOf L (below.map (rename f)) b.caller (b.back.map (rename f))) = _
          rw [inner]
          exact push_rename f _ (g :: later) _

theorem returnsBelow_rename (f : T → T') (frames : List (ClauseFrame L Rel Op T)) :
    returnsBelow L (frames.map (rename f)) = (returnsBelow L frames).map (rename f) := by
  cases frames with
  | nil => rfl
  | cons b below => exact returnsOf_rename L f below b.caller b.back

omit [Inhabited Term] in
/-- A return frame keeps only what is read. -/
theorem push_congr {k : ℕ} {frame frame' : Fin k → Term} (later : List (Segment L Rel Op k T))
    (agree : ∀ i ∈ segmentsSupport L later, frame i = frame' i)
    (returns : List (ReturnFrame L Rel Op T)) :
    push L frame later returns = push L frame' later returns := by
  cases later with
  | nil => rfl
  | cons g later =>
      have same : capture frame (segmentsSupport L (g :: later)) =
          capture frame' (segmentsSupport L (g :: later)) := by
        funext i
        by_cases member : i ∈ segmentsSupport L (g :: later)
        · simp only [capture, member, ite_true, agree i member]
        · simp only [capture, member, ite_false]
      simp only [push, same]

variable (S : StoreAlgebra Term Store Op)

/-- **What a branch of the machine stands for.** A branch that runs code is the task with this code,
whatever the task knows of variables that are not read any more. A branch that tries rules is all
the tasks of the rules that will be entered. -/
inductive Stands (T : Type) :
    InFrames L Rel Op Store T → List ((Term × Store) ⊕ Task L Rel Op Store T) → Prop
  | run {k : ℕ} {σ : Store} {code : Code L Rel Op k} {s : T} {later : List (Segment L Rel Op k T)}
      {frames : List (ClauseFrame L Rel Op T)} (frame : Fin k → Term)
      (agree : ∀ i ∈ code.support L ∪ segmentsSupport L later,
        frame i = (topFrame frames).values k i) :
      Stands T ⟨.run k σ code s later, frames⟩
        [.inr ⟨k, frame, σ, code, s, later, returnsBelow L frames⟩]
  | attempt (rules : List (Rule L (Code L Rel Op))) (args : List Term) (σ : Store) (s : T)
      (caller : ℕ) (back : List (Segment L Rel Op caller T))
      (frames : List (ClauseFrame L Rel Op T)) :
      Stands T ⟨.attempt rules args σ s caller back, frames⟩
        ((rules.filterMap (enterOne S args σ)).map fun a =>
          .inr ⟨a.slots, a.frame, a.store, a.body, s, [], returnsOf L frames caller back⟩)

variable {L S}

theorem Stands.renamed (f : T → T') {b : InFrames L Rel Op Store T}
    {xs : List ((Term × Store) ⊕ Task L Rel Op Store T)} (here : Stands L S T b xs) :
    Stands L S T' (rename f b) (xs.map (renameItem f)) := by
  cases here with
  | @run k σ code s later frames frame agree =>
      have there := Stands.run (L := L) (S := S) (σ := σ) (code := code) (s := f s)
        (later := later.map (rename f)) (frames := frames.map (rename f)) frame (by
          rw [segmentsSupport_rename, topFrame_rename]
          exact agree)
      rw [returnsBelow_rename] at there
      exact there
  | attempt rules args σ s caller back frames =>
      have there := Stands.attempt (S := S) rules args σ (f s) caller (back.map (rename f))
        (frames.map (rename f))
      rw [returnsOf_rename] at there
      rw [List.map_map]
      exact there

/-- A branch under renamed frames, whose state may name new scopes. -/
theorem Stands.over (f : T → T') {k : ℕ} {σ : Store} {code : Code L Rel Op k} {s : T'}
    {later : List (Segment L Rel Op k T')} {frames : List (ClauseFrame L Rel Op T)}
    (frame : Fin k → Term) (agree : ∀ i ∈ code.support L ∪ segmentsSupport L later,
      frame i = (topFrame frames).values k i) :
    Stands L S T' ⟨.run k σ code s later, frames.map (rename f)⟩
      [.inr ⟨k, frame, σ, code, s, later, (returnsBelow L frames).map (rename f)⟩] := by
  have there := Stands.run (L := L) (S := S) (σ := σ) (code := code) (s := s) (later := later)
    (frames := frames.map (rename f)) frame (by rw [topFrame_rename]; exact agree)
  rwa [returnsBelow_rename] at there

theorem receive_matches {k : ℕ} {frame : Fin k → Term} {σ : Store} {value : Term}
    (g : Segment L Rel Op k T) {later : List (Segment L Rel Op k T)}
    {rest : List (ClauseFrame L Rel Op T)}
    (agree : ∀ i ∈ segmentsSupport L (g :: later), frame i = (topFrame rest).values k i) :
    ((g.receiveInPlace (ε := ε) L S ((topFrame rest).values k) σ value later).onto rest).Matches
      (Stands L S) (g.receive L S frame σ value later (returnsBelow L rest)) := by
  cases g with
  | bind p next s =>
      have pattern : L.inst p frame = L.inst p ((topFrame rest).values k) :=
        L.inst_congr p _ _ fun i member => agree i (by
          simp only [segmentsSupport, Segment.support, Finset.mem_union]
          exact .inl (.inl member))
      simp only [Segment.receiveInPlace, Segment.receive, pattern]
      cases S.unify (L.inst p ((topFrame rest).values k)) value σ with
      | some σ' =>
          exact .next (.run frame fun i member => agree i (by
            simp only [segmentsSupport, Segment.support, Finset.mem_union] at member ⊢
            tauto))
      | none => exact .split .nil
  | commit scope next s =>
      exact .commit (.run frame fun i member => agree i (by
        simpa only [segmentsSupport, Segment.support, Finset.mem_union] using member))

variable [DecidableEq Rel]

/-- **Code makes the same move with its frame in place**, whatever the other machine knows of
variables that are not read any more. -/
theorem runInPlace_matches {pick : Index L Rel Op Store} (complete : pick.Complete S)
    (E : Program L Rel (Code L Rel Op)) (R : Errors Term Store Rel Op ε) {k : ℕ}
    {frame : Fin k → Term} (σ : Store) (frames : List (ClauseFrame L Rel Op T))
    (code : Code L Rel Op k) (s : T) (later : List (Segment L Rel Op k T))
    (agree : ∀ i ∈ code.support L ∪ segmentsSupport L later,
      frame i = (topFrame frames).values k i) :
    ((runInPlace L S pick E R σ frames code s later).2.onto
        (frames.drop (runInPlace L S pick E R σ frames code s later).1)).Matches (Stands L S)
      (runCode L S E R frame σ (returnsBelow L frames) code s later) := by
  induction code generalizing s later with
  | ret v =>
      have value : L.inst v frame = L.inst v ((topFrame frames).values k) :=
        L.inst_congr v _ _ fun i member => agree i (by simp [Code.support, member])
      cases later with
      | cons g later =>
          simp only [runInPlace, runCode, giveBack, value]
          exact receive_matches g fun i member => agree i (Finset.mem_union_right _ member)
      | nil =>
          simp only [runInPlace, runCode, value]
          cases back : (topFrame frames).back with
          | nil =>
              have none : returnsBelow L frames = [] := by
                rw [returnsBelow, back, returnsOf_nil]
              simp only [none, giveBack]
              exact .answer _
          | cons g later =>
              have one : returnsBelow L frames = push L
                  ((topFrame frames.tail).values (topFrame frames).caller) (g :: later)
                  (returnsBelow L frames.tail) := by
                rw [returnsBelow, back, returnsOf_cons]
              simp only [one, push, giveBack]
              have there := receive_matches (S := S) (ε := ε) (σ := σ) (rest := frames.tail)
                (frame := reconstruct (capture
                  ((topFrame frames.tail).values (topFrame frames).caller)
                  (segmentsSupport L (g :: later))))
                (value := L.inst v ((topFrame frames).values k)) g fun i member =>
                  reconstruct_capture _ _ i member
              cases frames <;> exact there
  | fail => exact .split .nil
  | call rel args =>
      have sameArgs : instArgs L args frame = instArgs L args ((topFrame frames).values k) :=
        instArgs_congr L args _ _ fun i member => agree i (by simp [Code.support, member])
      simp only [runInPlace, runCode, sameArgs]
      cases R.unknown rel with
      | some e => exact .raise e
      | none =>
          cases later with
          | nil =>
              have there := Stands.attempt (S := S)
                (pick E rel (instArgs L args ((topFrame frames).values k)) σ)
                (instArgs L args ((topFrame frames).values k)) σ none (topFrame frames).caller
                ((topFrame frames).back.map (rename some)) (frames.tail.map (rename some))
              rw [complete, returnsOf_rename] at there
              cases frames <;> exact .split (.one there)
          | cons g later =>
              have there := Stands.attempt (S := S)
                (pick E rel (instArgs L args ((topFrame frames).values k)) σ)
                (instArgs L args ((topFrame frames).values k)) σ none k
                ((g :: later).map (rename some)) (frames.map (rename some))
              rw [complete, returnsOf_rename, returnsOf_cons,
                ← push_congr L (g :: later) fun i member =>
                  agree i (Finset.mem_union_right _ member)] at there
              exact .split (.one there)
  | run goal rest _ =>
      have same := goal.inst_congr L (frame := frame) (frame' := (topFrame frames).values k)
        fun i member => agree i (by simp [Code.support, member])
      simp only [runInPlace, runCode, same]
      cases perform S R (goal.map fun t => L.inst t ((topFrame frames).values k)) σ with
      | yes σ' =>
          exact .next (.run frame fun i member => agree i (by
            simp only [Code.support, Finset.mem_union] at member ⊢
            tauto))
      | no => exact .split .nil
      | raise e => exact .raise e
  | branch goals yes no _ _ =>
      have same := locals_inst_congr L (frame := frame) (frame' := (topFrame frames).values k) goals
        fun i member => agree i (by simp [Code.support, member])
      simp only [runInPlace, runCode, same]
      cases performAll S R
          (goals.map (Local.map fun t => L.inst t ((topFrame frames).values k))) σ with
      | yes σ' =>
          exact .next (.run frame fun i member => agree i (by
            simp only [Code.support, Finset.mem_union] at member ⊢
            tauto))
      | no =>
          exact .next (.run frame fun i member => agree i (by
            simp only [Code.support, Finset.mem_union] at member ⊢
            tauto))
      | raise e => exact .raise e
  | letE p bound rest ih _ =>
      exact ih s (.bind p rest s :: later) fun i member => agree i (by
        simp only [Code.support, segmentsSupport, Segment.support, Finset.mem_union] at member ⊢
        tauto)
  | cut rest _ => exact .commit (.run frame agree)
  | disj l r _ _ =>
      refine .split (.branch (zs := [_]) (.over some frame fun i member => agree i ?_)
        (.one (.over some frame fun i member => agree i ?_)))
      all_goals
        simp only [segmentsSupport_rename, Code.support, Finset.mem_union] at member ⊢
        tauto
  | ifThen t y _ _ =>
      refine .split (.one (.over some frame fun i member => agree i ?_))
      simp only [segmentsSupport, Segment.support, segmentsSupport_rename, Code.support,
        Finset.mem_union] at member ⊢
      tauto
  | ifThenElse t y n _ _ _ =>
      refine .fork (.over Inside.outer frame fun i member => agree i ?_)
        (.run frame fun i member => agree i ?_)
      all_goals
        simp only [segmentsSupport, Segment.support, segmentsSupport_rename, Code.support,
          Finset.mem_union] at member ⊢
        tauto
  | softIfThenElse t y n _ _ _ =>
      refine .fork (.over Inside.outer frame fun i member => agree i ?_)
        (.run frame fun i member => agree i ?_)
      all_goals
        simp only [segmentsSupport, Segment.support, segmentsSupport_rename, Code.support,
          Finset.mem_union] at member ⊢
        tauto

/-- The steps that a branch may still make which only change how it is written: one for each rule
that is left to try, and one more. -/
def triesLeft (T : Type) (b : InFrames L Rel Op Store T) : ℕ :=
  match b.state with
  | .run _ _ _ _ _ => 0
  | .attempt rules _ _ _ _ _ => rules.length + 1

omit [Inhabited Term] [DecidableEq Rel] in
/-- The frames below play no part in it. -/
theorem triesLeft_onto (move : Move (InFrames L Rel Op Store) (Term × Store) ε T)
    (rest : List (ClauseFrame L Rel Op T)) :
    (move.onto rest).credit (triesLeft (L := L)) = move.credit (triesLeft (L := L)) := by
  cases move with
  | split xs =>
      simp only [Move.onto, Move.credit, credits, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      cases x <;> rfl
  | _ => rfl

omit [DecidableEq Rel] in
theorem triesLeft_run (pick : Index L Rel Op Store) (E : Program L Rel (Code L Rel Op))
    (R : Errors Term Store Rel Op ε) {most : ℕ}
    (bounded : ∀ rel args σ, (pick E rel args σ).length ≤ most) {k : ℕ} (σ : Store)
    (frames : List (ClauseFrame L Rel Op T)) (code : Code L Rel Op k) (s : T)
    (later : List (Segment L Rel Op k T)) :
    (runInPlace L S pick E R σ frames code s later).2.credit (triesLeft (L := L)) ≤ most + 1 := by
  have receive : ∀ {k : ℕ} (values : Fin k → Term) (value : Term) (g : Segment L Rel Op k T)
      (later : List (Segment L Rel Op k T)),
      (g.receiveInPlace (ε := ε) L S values σ value later).credit (triesLeft (L := L)) = 0 := by
    intro k values value g later
    cases g with
    | bind p rest s =>
        simp only [Segment.receiveInPlace]
        split <;> rfl
    | commit scope rest s => rfl
  induction code generalizing s later with
  | ret v =>
      cases later with
      | cons g later => simp only [runInPlace, receive, Nat.zero_le]
      | nil =>
          simp only [runInPlace]
          split
          · exact Nat.zero_le _
          · simp only [receive, Nat.zero_le]
  | call rel args =>
      simp only [runInPlace]
      cases R.unknown rel with
      | some e => exact Nat.zero_le _
      | none => cases later <;> exact Nat.succ_le_succ (bounded _ _ _)
  | run goal rest _ =>
      simp only [runInPlace]
      split <;> exact Nat.zero_le _
  | branch goals yes no _ _ =>
      simp only [runInPlace]
      split <;> exact Nat.zero_le _
  | letE p bound rest ih _ => exact ih s _
  | _ => exact Nat.zero_le _

/-- **The machine with the frames of clauses in place is the machine with captured return frames.**
It tries the rules of a call one after the other, where the other opens all that are entered at
once; so it makes a call in up to `most + 2` steps, if a call has at most `most` rules to try. -/
theorem frames_simulate {pick : Index L Rel Op Store} (complete : pick.Complete S)
    (W : World L Store Rel Op ε (Code L Rel Op)) {most : ℕ}
    (bounded : ∀ answers rel args σ, (pick (W.program answers) rel args σ).length ≤ most) :
    BranchSimulation (fun found => (frameRules L S pick W found).own) (equationRules L S W)
      (Stands L S) (triesLeft (L := L)) (most + 2) where
  renamed f _ _ here := here.renamed f
  credit_renamed := by
    rintro _ _ f ⟨⟨k, σ, code, s, later⟩ | ⟨rules, args, σ, s, caller, back⟩, frames⟩ <;> rfl
  move := by
    intro found b xs here
    cases here with
    | @run k σ code s later frames frame agree =>
        refine ⟨1, .same (equationRules_natural W found)
          (runInPlace_matches complete _ _ σ frames code s later agree), ?_⟩
        have cost := triesLeft_run (S := S) pick (W.program (found.map Prod.snd))
          (W.errors (found.map Prod.snd)) (bounded _) σ frames code s later
        simp only [StackRules.own, triesLeft_onto, frameRules]
        omega
    | attempt rules args σ s caller back frames =>
        refine ⟨0, ?_⟩
        simp only [StackRules.own, triesLeft_onto, frameRules, List.drop_zero]
        cases rules with
        | nil => exact ⟨.unfold .nil, by simp [tryRules, Move.credit, credits, triesLeft]⟩
        | cons rule rules =>
            simp only [tryRules, List.filterMap_cons]
            cases enterOne S args σ rule with
            | none =>
                exact ⟨.rewrite (.attempt rules args σ s caller back frames),
                  by simp [Move.credit, triesLeft]⟩
            | some a =>
                have entered {T : Type} (s : T) (back : List (Segment L Rel Op caller T))
                    (frames : List (ClauseFrame L Rel Op T)) :
                    Stands L S T ⟨.run a.slots a.store a.body s [],
                        ⟨a.slots, a.frame, caller, back⟩ :: frames⟩
                      [.inr ⟨a.slots, a.frame, a.store, a.body, s, [],
                        returnsOf L frames caller back⟩] :=
                  .run a.frame fun i _ => (congrFun (ClauseFrame.values_self
                    (⟨a.slots, a.frame, caller, back⟩ : ClauseFrame L Rel Op T)) i).symm
                cases rules with
                | nil =>
                    exact ⟨.rewrite (entered s back frames), by simp [Move.credit, triesLeft]⟩
                | cons next rules =>
                    refine ⟨.unfold ?_, by simp [Move.credit, credits, triesLeft]⟩
                    have first := entered (some s) (back.map (rename some))
                      (frames.map (rename some))
                    have others := Stands.attempt (S := S) (next :: rules) args σ (some s) caller
                      (back.map (rename some)) (frames.map (rename some))
                    rw [returnsOf_rename] at first others
                    have both := Blocks.branch first (.one others)
                    simp only [List.map_cons, List.map_map]
                    exact both

end Captured

/-! ## Where the frames lie -/

section Places

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [Inhabited Term]
  {pick : Index L Rel Op Store} {W : World L Store Rel Op ε (Code L Rel Op)}
  {found : List (Term × Store)} {raised : Option ε}
  {below : List (Option ((Term × Store) ⊕ Doing L Rel Op Store Height × ℕ))}
  {arena : Arena (ClauseFrame L Rel Op Height)} {root parent : ℕ}

/-- **A last call takes the frame of its clause off the stack**, before any rule is tried and after
the arguments are read. The branch that will try the rules has the stack of the caller, from
`parent` down. So the alternatives of the call do not keep the frame. -/
theorem last_call_step (keep : ℕ → ℕ → ℕ) (valid : arena.Valid)
    {frame : ClauseFrame L Rel Op Height} (own : arena.read root = some (frame, parent)) {k : ℕ}
    {σ : Store} {rel : Rel} {args : List (L.Tmpl k)} {s : Height}
    (known : (W.errors (found.map Prod.snd)).unknown rel = none) :
    sharedStep keep (frameRules L S pick W)
        ⟨found, some (.inr (.run k σ (.call rel args) s [], root)) :: below, arena, raised⟩ =
      ⟨found, some (.inr (.attempt
          (pick (W.program (found.map Prod.snd)) rel (instArgs L args (frame.values k)) σ)
          (instArgs L args (frame.values k)) σ (.upFrom below.length) frame.caller frame.back,
          parent)) :: below, makeRoom keep below parent arena, raised⟩ := by
  have rule : frameRules L S pick W found Height (.run k σ (.call rel args) s [])
        (frame :: arena.expand parent) =
      (1, .split [.inr ⟨.attempt
        (pick (W.program (found.map Prod.snd)) rel (instArgs L args (frame.values k)) σ)
        (instArgs L args (frame.values k)) σ none frame.caller (frame.back.map (rename some)),
        []⟩]) := by
    simp only [frameRules, runInPlace, known]
    rfl
  simp only [sharedStep, arena.expand_read valid own, rule, Arena.pop, own, sharedAct, placeShared,
    List.map_nil, Arena.put, List.cons_append, List.nil_append]
  exact congrArg (fun back : List (Segment L Rel Op frame.caller Height) =>
    (⟨found, some (.inr (.attempt
        (pick (W.program (found.map Prod.snd)) rel (instArgs L args (frame.values k)) σ)
        (instArgs L args (frame.values k)) σ (.upFrom below.length) frame.caller back,
        parent)) :: below, makeRoom keep below parent arena, raised⟩ :
      SharedStack (Doing L Rel Op Store) (ClauseFrame L Rel Op) (Term × Store) ε))
    (inSplit_some below.length frame.back)

/-- **A call that is not the last thing its clause does leaves the frame**: the branch that will try
the rules holds on to it. -/
theorem call_step (keep : ℕ → ℕ → ℕ) {k : ℕ} {σ : Store} {rel : Rel} {args : List (L.Tmpl k)}
    {s : Height} {g : Segment L Rel Op k Height} {later : List (Segment L Rel Op k Height)}
    (known : (W.errors (found.map Prod.snd)).unknown rel = none) :
    sharedStep keep (frameRules L S pick W)
        ⟨found, some (.inr (.run k σ (.call rel args) s (g :: later), root)) :: below, arena,
          raised⟩ =
      ⟨found, some (.inr (.attempt
          (pick (W.program (found.map Prod.snd)) rel
            (instArgs L args ((topFrame (arena.expand root)).values k)) σ)
          (instArgs L args ((topFrame (arena.expand root)).values k)) σ (.upFrom below.length) k
          (g :: later), root)) :: below, makeRoom keep below root arena, raised⟩ := by
  have names := inSplit_some below.length (g :: later)
  simp only [sharedStep, frameRules, runInPlace, known, Arena.pop, sharedAct, placeShared,
    List.map_nil, Arena.put, List.cons_append, List.nil_append]
  change (⟨found, some (.inr (.attempt _ _ σ _ k
    (((g :: later).map (rename some)).map (rename (heights.inSplit below.length))), root)) :: below,
    _, raised⟩ : SharedStack _ _ _ _) = _
  rw [names]
  rfl

/-- **The last rule that is left to try leaves no branch behind.** Its frame lies right above the
highest root that is wanted. -/
theorem enter_last (belowIn : reach below ≤ arena.length) (parentIn : parent ≤ arena.length)
    {rule : Rule L (Code L Rel Op)} {args : List Term} {σ : Store} {s : Height} {caller : ℕ}
    {back : List (Segment L Rel Op caller Height)} {a : Activation Term Store (Code L Rel Op)}
    (entered : enterOne S args σ rule = some a) :
    sharedStep keepWanted (frameRules L S pick W)
        ⟨found, some (.inr (.attempt [rule] args σ s caller back, parent)) :: below, arena,
          raised⟩ =
      ⟨found, some (.inr (.run a.slots a.store a.body s [], max (reach below) parent + 1)) :: below,
        (⟨a.slots, a.frame, caller, back⟩, parent) :: makeRoom keepWanted below parent arena,
        raised⟩ := by
  simp only [sharedStep, frameRules, tryRules, entered, Arena.pop, sharedAct, Arena.put,
    length_makeRoom belowIn parentIn]

/-- **While rules are left, a branch waits that will try them.** It holds on to the stack of the
caller, and not to the frame of the rule that is entered. -/
theorem enter_one_of_several (belowIn : reach below ≤ arena.length)
    (parentIn : parent ≤ arena.length) {rule next : Rule L (Code L Rel Op)}
    {rules : List (Rule L (Code L Rel Op))} {args : List Term} {σ : Store} {s : Height}
    {caller : ℕ} {back : List (Segment L Rel Op caller Height)}
    {a : Activation Term Store (Code L Rel Op)} (entered : enterOne S args σ rule = some a) :
    sharedStep keepWanted (frameRules L S pick W)
        ⟨found, some (.inr (.attempt (rule :: next :: rules) args σ s caller back, parent)) ::
          below, arena, raised⟩ =
      ⟨found, some (.inr (.run a.slots a.store a.body s [], max (reach below) parent + 1)) ::
          some (.inr (.attempt (next :: rules) args σ s caller back, parent)) :: below,
        (⟨a.slots, a.frame, caller, back⟩, parent) :: makeRoom keepWanted below parent arena,
        raised⟩ := by
  simp only [sharedStep, frameRules, tryRules, entered, Arena.pop, sharedAct, placeShared,
    List.map_nil, List.map_cons, Arena.put, length_makeRoom belowIn parentIn, List.cons_append,
    List.nil_append]
  exact congrArg (fun back : List (Segment L Rel Op caller Height) =>
    (⟨found, some (.inr (.run a.slots a.store a.body s [], max (reach below) parent + 1)) ::
        some (.inr (.attempt (next :: rules) args σ s caller back, parent)) :: below,
      ((⟨a.slots, a.frame, caller, back⟩ : ClauseFrame L Rel Op Height), parent) ::
        makeRoom keepWanted below parent arena, raised⟩ :
      SharedStack (Doing L Rel Op Store) (ClauseFrame L Rel Op) (Term × Store) ε))
    (inSplit_some below.length back)

/-- **A last call is a jump.** The clause has its frame at `root`, no branch waits that has a root
as high, and one rule is tried. Then two steps later the branch runs the code of that rule, with the
same branches below it and the same stack below its frame. The new frame is not higher than the old
one, and the arena ends with it. So a clause that calls itself like this runs as long as it likes in
the same room. -/
theorem last_call_is_a_jump (valid : arena.Valid) (belowIn : reach below ≤ arena.length)
    {frame : ClauseFrame L Rel Op Height} (own : arena.read root = some (frame, parent))
    (free : reach below < root) {k : ℕ} {σ : Store} {rel : Rel} {args : List (L.Tmpl k)} {s : Height}
    (known : (W.errors (found.map Prod.snd)).unknown rel = none) {rule : Rule L (Code L Rel Op)}
    (single : pick (W.program (found.map Prod.snd)) rel (instArgs L args (frame.values k)) σ =
      [rule]) {a : Activation Term Store (Code L Rel Op)}
    (entered : enterOne S (instArgs L args (frame.values k)) σ rule = some a) :
    ∃ arena' : Arena (ClauseFrame L Rel Op Height), ∃ root' ≤ root,
      (sharedStep keepWanted (frameRules L S pick W))^[2]
          ⟨found, some (.inr (.run k σ (.call rel args) s [], root)) :: below, arena, raised⟩ =
        ⟨found, some (.inr (.run a.slots a.store a.body (.upFrom below.length) [], root')) :: below,
          arena', raised⟩ ∧
      arena'.Valid ∧ arena'.length = root' ∧
      arena'.read root' = some (⟨a.slots, a.frame, frame.caller, frame.back⟩, parent) ∧
      root' = max (reach below) parent + 1 := by
  obtain ⟨-, rootIn, lower⟩ := arena.read_bounds valid own
  have parentIn : parent ≤ arena.length := by omega
  obtain ⟨valid₁, room₁, -⟩ := makeRoom_spec (keep := keepWanted) (fun _ _ _ => le_rfl) valid
    belowIn parentIn
  obtain ⟨valid₂, room₂, -⟩ := makeRoom_spec (keep := keepWanted) (fun _ _ _ => le_rfl) valid₁
    ((le_max_left _ _).trans room₁) ((le_max_right _ _).trans room₁)
  have length₂ := length_makeRoom ((le_max_left _ _).trans room₁) ((le_max_right _ _).trans room₁)
  refine ⟨(⟨a.slots, a.frame, frame.caller, frame.back⟩, parent) ::
      makeRoom keepWanted below parent (makeRoom keepWanted below parent arena),
    max (reach below) parent + 1, last_call_reuses valid own free, ?_,
    ⟨valid₂, (le_max_right _ _).trans room₂⟩, ?_, ?_, rfl⟩
  · rw [Function.iterate_succ_apply, Function.iterate_one, last_call_step keepWanted valid own known,
      single, enter_last ((le_max_left _ _).trans room₁) ((le_max_right _ _).trans room₁) entered]
  · rw [List.length_cons, length₂]
  · rw [Arena.read, length₂]
    exact ite_eq_left rfl

end Places

/-! ## Down to Prolog's search -/

section Whole

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [Inhabited Term]

/-- The start of the machine on a query: the frame of the query is the only one, and nothing waits
for a value. -/
def framesStart (q : Query Term Store (Code L Rel Op)) :
    SharedStack (Doing L Rel Op Store) (ClauseFrame L Rel Op) (Term × Store) ε :=
  ⟨[], [some (.inr (.run q.slots q.store q.body (.upFrom 0) [], 1))],
    [(⟨q.slots, q.frame, 0, []⟩, 0)], none⟩

variable [DecidableEq Rel]

/-- **Clauses that keep their frames in one arena, and give them up before their last call, go on
for Prolog's search**, from the start of every query. The arena is cut back as far as `keep` says,
which has to spare what lies up to the highest root that is wanted. An index may choose the rules
that are tried. -/
theorem frames_go_on_for_prolog (T : Truth L S) {W : World L Store Rel Op ε (Code L Rel Op)}
    (program : W.All (Code.HereClausal T)) {pick : Index L Rel Op Store}
    (complete : pick.Complete S) {most : ℕ}
    (bounded : ∀ answers rel args σ, (pick (W.program answers) rel args σ).length ≤ most)
    {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    {q : Query Term Store (Code L Rel Op)} (query : q.body.Clausal T) :
    GoesOnFor ((sharedMachine keep (frameRules L S pick W)).watch storesOnly)
      (progressMachine addresses (prologRules L S W.clauses)) (4 * (most + 2)) (2 * (most + 2))
      (framesStart q) (prologStart q.clauses) := by
  have arena : GoesOnFor (sharedMachine keep (frameRules L S pick W))
      (stackMachine fun found => (frameRules L S pick W found).own) 1 0 (framesStart q)
      (framesStart q : SharedStack (Doing L Rel Op Store) _ _ ε).own :=
    (shared_simulates enough (frameRules L S pick W)).goesOnFor
      ⟨⟨⟨trivial, Nat.zero_le _⟩, le_rfl⟩, rfl⟩
  have stack : GoesOnFor (stackMachine fun found => (frameRules L S pick W found).own)
      (searchMachine fun found => (frameRules L S pick W found).own) 2 0
      (framesStart q : SharedStack (Doing L Rel Op Store) _ _ ε).own
      (heights.view (framesStart q : SharedStack (Doing L Rel Op Store) _ _ ε).own.search) := by
    refine (stack_simulates (fun found => (frameRules_natural pick W found).own)
      (frameRules_nesting pick W)).goesOnFor
      ⟨stacked_cons.mpr ⟨by simp [tagged], ?_, List.Pairwise.nil, by simp [tagged]⟩, rfl, le_rfl⟩
    rintro _ ⟨rfl⟩
    exact ⟨0, le_rfl, rfl, trivial⟩
  have branches : GoesOnFor (searchMachine fun found => (frameRules L S pick W found).own)
      (searchMachine (equationRules L S W)) (most + 2) 0
      (heights.view (framesStart q : SharedStack (Doing L Rel Op Store) _ _ ε).own.search)
      (heights.view (equationStart q : EquationState L Rel Op Store ε).search) := by
    have here : Stands L S Height ⟨.run q.slots q.store q.body (.upFrom 0) [],
        [(⟨q.slots, q.frame, 0, []⟩ : ClauseFrame L Rel Op Height)]⟩
        [.inr ⟨q.slots, q.frame, q.store, q.body, .upFrom 0, [], []⟩] :=
      .run q.frame fun i _ => (congrFun (ClauseFrame.values_self
        (⟨q.slots, q.frame, 0, []⟩ : ClauseFrame L Rel Op Height)) i).symm
    exact ((frames_simulate complete W bounded).simulates (Nat.succ_pos _)).goesOnFor
      ⟨rfl, rfl, ⟨[1], .alone (fun s => heights.covers s 0) (here.renamed _)⟩, le_rfl⟩
  exact (((arena.trans (stack.trans branches)).watch storesOnly).trans
    (tasks_go_on_for_prolog T program query)).mono (by omega) (by omega)

end Whole

/-! ## Axioms -/

#print axioms enter_eq
#print axioms frameRules_natural
#print axioms frameRules_nesting
#print axioms runInPlace_matches
#print axioms frames_simulate
#print axioms last_call_step
#print axioms call_step
#print axioms enter_last
#print axioms enter_one_of_several
#print axioms last_call_is_a_jump
#print axioms frames_go_on_for_prolog

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
