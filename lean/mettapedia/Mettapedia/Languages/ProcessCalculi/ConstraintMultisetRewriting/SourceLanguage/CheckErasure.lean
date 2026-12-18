module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Outcomes
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration

/-!
# Erasing checks only adds answers

A `check` asks the discipline about every reading of a value: it is admitted when all readings
are admitted, refused when none is, and otherwise the alternative waits. Erasing every check of a
program (`Program.eraseChecks`) removes those three moves and nothing else.

* **Erasure is a forward simulation** (`runs_eraseChecks`). Every run of a program is matched by a
  run of the program without checks over the same world. Each alternative that is not refused has
  a twin, its own erasure (`Branch.eraseChecks?`). Starting or passing a check is a silent step of
  the twin. A refused alternative's twin is kept and never moved.
* **Answers can only be added** (`answers_le_of_twins`): a finished live alternative has a
  finished live twin with the same readings.
* **Answers only accumulate along a run** (`answers_le_of_runs`): finished alternatives never move.
* **Outcomes** (`outcome_le_eraseChecks`): for every bag of answers of a quiescent run of a
  program, the program without checks reaches a configuration with at least those answers, and
  every continuation of that run keeps them.

This is the answer part of the dynamic gradual guarantee (Siek, Vitousek, Cimini and Boyland,
SNAPL 2015) for the core calculus: dropping checks never loses an answer. It does not say that
the run without checks reaches quiescence. The twin of a refused alternative continues, and it may
run forever where the checked alternative stopped with a refusal.

**On the surface.** A declaration gives each parameter and the result a type. A value type is
checked; the unknown type `%Undefined%` leaves the position to the strategy. Making every declared
value type unknown (`Elaboration.SProgram.imprecise`) is the less precise program of gradual
typing.

* **The fragment** (`Elaboration.ValueTypesByValue`): every position to which a declaration gives a
  value type is one the strategy passes by value.
* **On the fragment, the less precise program elaborates to the program without checks**
  (`Elaboration.elaborate_imprecise`, `Elaboration.elabQuery_imprecise`). Only checks change: the
  passing of every argument, the binding mode of every parameter, and the reading of text at run
  time stay the same.
* **So making value types unknown never loses an answer** (`Elaboration.gradual_guarantee`).

When every check a run reaches admits, erasure is exact: the two programs have the same outcomes
(`ExactErasure`, `Elaboration.exact_erasure`). Outside the fragment the guarantee fails
(`ExampleImprecision`); inside it, without certified checks, equality fails
(`ExampleCertification.bad_not_exact`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily

variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {star : S.Srt} {Ty : Type}

/-! ## Erasure -/

/-- **Erase every check of a computation.** -/
def Comp.eraseChecks : Comp κ Γ star Ty → Comp κ Γ star Ty
  | .ret t => .ret t
  | .apply t => .apply t
  | .run t => .run t
  | .let_ s p c k => .let_ s p c.eraseChecks k.eraseChecks
  | .choice c d => .choice c.eraseChecks d.eraseChecks
  | .fail => .fail
  | .query sp p k => .query sp p k.eraseChecks
  | .add sp t k => .add sp t k.eraseChecks
  | .remove sp t k => .remove sp t k.eraseChecks
  | .new s x k => .new s x k.eraseChecks
  | .check _ k => k.eraseChecks
  | .delay s x c k => .delay s x c.eraseChecks k.eraseChecks
  | .force x => .force x

/-- Erasing checks commutes with every map on data, instantiation in particular. -/
theorem Comp.eraseChecks_mapData (f : Data κ Γ star → Data κ Γ star) (c : Comp κ Γ star Ty) :
    (c.mapData f).eraseChecks = c.eraseChecks.mapData f := by
  induction c <;> simp_all [Comp.mapData, Comp.eraseChecks]

theorem Comp.eraseChecks_inst (σ : Assignment (fam κ) (fam κ)) (c : Comp κ Γ star Ty) :
    (c.inst σ).eraseChecks = c.eraseChecks.inst σ :=
  Comp.eraseChecks_mapData _ c

/-- **Frames without their checks**, with the checks of the bodies they hold erased. -/
def eraseFrames : List (Frame κ Γ star Ty) → List (Frame κ Γ star Ty)
  | [] => []
  | .bindTo s p k :: fs => .bindTo s p k.eraseChecks :: eraseFrames fs
  | .checkAt _ :: fs => eraseFrames fs
  | .memo x :: fs => .memo x :: eraseFrames fs

/-- Pending cells with the checks of their suspended computations erased. -/
def erasePending (ps : List (Data κ Γ star × Comp κ Γ star Ty)) :
    List (Data κ Γ star × Comp κ Γ star Ty) :=
  ps.map fun e => (e.1, e.2.eraseChecks)

theorem erasePending_append (ps qs : List (Data κ Γ star × Comp κ Γ star Ty)) :
    erasePending (ps ++ qs) = erasePending ps ++ erasePending qs := List.map_append

/-- **The twin of an alternative**: its erasure, unless it was refused. -/
def Branch.eraseChecks? (b : Branch κ Γ star Ty) : Option (Branch κ Γ star Ty) :=
  match b.focus with
  | .eval c => some ⟨b.store, .eval c.eraseChecks, eraseFrames b.frames, erasePending b.pending⟩
  | .value v => some ⟨b.store, .value v, eraseFrames b.frames, erasePending b.pending⟩
  | .refused _ _ => none

/-- An equation with the checks of its right-hand side erased. -/
def Equation.eraseChecks (e : Equation κ Γ star Ty) : Equation κ Γ star Ty :=
  ⟨e.site, e.lhs, e.rhs.eraseChecks⟩

/-- **A program without checks**: its equations erased, and its reading of text erased after
reading. -/
def Program.eraseChecks (P : Program κ Γ star Ty) : Program κ Γ star Ty :=
  ⟨P.equations.map Equation.eraseChecks, fun t => (P.reflect t).eraseChecks⟩

/-! ## The simulation -/

/-- **Twins**: the same world, and the bag of the second configuration holds the twins of the
alternatives of the first that are not refused, and further alternatives. -/
def Twins (C C' : Config κ Γ star Ty) : Prop :=
  C'.world = C.world ∧ ∃ extra, C'.branches = C.branches.filterMap Branch.eraseChecks? + extra

namespace CheckErasure

/-! ## Check debt -/

/-- Checks at the head of a computation. -/
def leadingChecks : Comp κ Γ star Ty → ℕ
  | .check _ c => leadingChecks c + 1
  | _ => 0

/-- Check frames on top of a stack. -/
def leadingCheckFrames : List (Frame κ Γ star Ty) → ℕ
  | .checkAt _ :: fs => leadingCheckFrames fs + 1
  | _ => 0

/-- **The check moves an alternative makes before its next other move.** -/
def debt (b : Branch κ Γ star Ty) : ℕ :=
  match b.focus with
  | .eval c => leadingChecks c
  | .value _ => leadingCheckFrames b.frames
  | .refused _ _ => 0

variable {D : Discipline S Γ star} {P : Program κ Γ star D.Ty} {supply : ℕ → Term S Γ star}

theorem filterMap_singleton (b : Branch κ Γ star Ty) :
    ({b} : Multiset (Branch κ Γ star Ty)).filterMap Branch.eraseChecks? =
      match b.eraseChecks? with
      | some b' => {b'}
      | none => 0 := by
  cases h : b.eraseChecks? with
  | none => simp [← Multiset.cons_zero, Multiset.filterMap_cons_none _ _ h]
  | some b' => simp [← Multiset.cons_zero, Multiset.filterMap_cons_some _ _ _ h]

theorem callBranch_eraseChecks (n : ℕ) (K : List (Constraint κ Γ star)) (t : Data κ Γ star)
    (fs : List (Frame κ Γ star D.Ty)) (ps : List (Data κ Γ star × Comp κ Γ star D.Ty))
    (e : Equation κ Γ star D.Ty) :
    (callBranch D n K t fs ps e).eraseChecks? =
      some (callBranch D n K t (eraseFrames fs) (erasePending ps) e.eraseChecks) := by
  simp [callBranch, Branch.eraseChecks?, Equation.eraseChecks, Comp.eraseChecks_inst]

/-- **One move, seen from the twin**: the twin stays put (a check starts or passes), or stays put
while the alternative is refused, or makes the corresponding move. -/
theorem move_twin {w w' : World κ Γ star} {b : Branch κ Γ star D.Ty}
    {bs : Multiset (Branch κ Γ star D.Ty)} (moved : Move D P supply w b w' bs) :
    ∃ b', b.eraseChecks? = some b' ∧
      ((0 < debt b ∧ w' = w ∧ bs.filterMap Branch.eraseChecks? = {b'}) ∨
        ((∃ K v T fs ps, b = ⟨K, .value v, .checkAt T :: fs, ps⟩ ∧ ∀ g, Reads K v g → ¬ D.admits T g) ∧
          w' = w ∧ bs.filterMap Branch.eraseChecks? = 0) ∨
        Move D P.eraseChecks supply w b' w' (bs.filterMap Branch.eraseChecks?)) := by
  cases moved with
  | ret K t fs ps =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      exact .ret w K t _ _
  | apply K t fs ps matched =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      have : (((P.equations.map (callBranch D w.scope K t fs ps) : List (Branch κ Γ star D.Ty)) :
          Multiset (Branch κ Γ star D.Ty)).filterMap Branch.eraseChecks?) =
          (((P.eraseChecks.equations.map
            (callBranch D w.scope K t (eraseFrames fs) (erasePending ps)) :
              List (Branch κ Γ star D.Ty)) : Multiset (Branch κ Γ star D.Ty))) := by
        rw [Multiset.filterMap_coe]
        congr 1
        simp only [Program.eraseChecks, List.map_map, List.filterMap_map]
        rw [← List.filterMap_eq_map]
        congr 1
        funext e
        simp [callBranch_eraseChecks]
      rw [this]
      refine .apply w K t _ _ ?_
      obtain ⟨e, member, live⟩ := matched
      exact ⟨e.eraseChecks, List.mem_map_of_mem member, live⟩
  | unmatched K t fs ps none =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      refine .unmatched w K t _ _ ?_
      intro e member
      obtain ⟨e₀, member₀, rfl⟩ := List.mem_map.mp member
      exact none e₀ member₀
  | run K t fs ps θ principal =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      exact .run w K t _ _ θ principal
  | letStart K s p c k fs ps =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      exact .letStart w K s p _ _ _ _
  | letBind K v s p k fs ps =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      simp only [Branch.eraseChecks?, Comp.eraseChecks_inst]
      exact .letBind w K v s p _ _ _
  | choice K c d fs ps =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      have : ({⟨K, .eval c, fs, ps⟩, ⟨K, .eval d, fs, ps⟩} : Multiset (Branch κ Γ star D.Ty)).filterMap
          Branch.eraseChecks? =
          {⟨K, .eval c.eraseChecks, eraseFrames fs, erasePending ps⟩,
            ⟨K, .eval d.eraseChecks, eraseFrames fs, erasePending ps⟩} := by
        rw [Multiset.insert_eq_cons, Multiset.filterMap_cons_some Branch.eraseChecks? _ _ rfl,
          filterMap_singleton]
        rfl
      rw [this]
      exact .choice w K _ _ _ _
  | fail K fs ps =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [Multiset.filterMap_zero]
      exact .fail w K _ _
  | query K sp p k fs ps h addressed =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      have twin : (Branch.eraseChecks? ∘ fun r : Row κ Γ star =>
          (⟨K ++ rowUse w.scope r p, .eval k, fs, ps⟩ : Branch κ Γ star D.Ty)) =
          some ∘ fun r => ⟨K ++ rowUse w.scope r p, .eval k.eraseChecks, eraseFrames fs,
            erasePending ps⟩ := by
        funext r
        rfl
      rw [Multiset.filterMap_map, twin, Multiset.filterMap_eq_map]
      exact .query w K sp p _ _ _ h addressed
  | add K sp t k fs ps h addressed =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      exact .add w K sp t _ _ _ h addressed
  | remove K sp t k fs ps h addressed r rest split fits =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      exact .remove w K sp t _ _ _ h addressed r rest split fits
  | removeAbsent K sp t k fs ps h addressed none =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      exact .removeAbsent w K sp t _ _ _ h addressed none
  | new K s x k fs ps =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      simp only [Branch.eraseChecks?, Comp.eraseChecks_inst]
      exact .new w K s x _ _ _
  | checkStart K T c fs ps =>
      refine ⟨_, rfl, Or.inl ⟨by simp [debt, leadingChecks], rfl, ?_⟩⟩
      rw [filterMap_singleton]
      rfl
  | admitted K v T fs ps all =>
      refine ⟨_, rfl, Or.inl ⟨by simp [debt, leadingCheckFrames], rfl, ?_⟩⟩
      rw [filterMap_singleton]
      rfl
  | refused K v T fs ps none =>
      refine ⟨_, rfl, Or.inr (Or.inl ⟨⟨K, v, T, fs, ps, rfl, none⟩, rfl, ?_⟩)⟩
      rw [filterMap_singleton]
      rfl
  | delay K s x c k fs ps =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      simp only [Branch.eraseChecks?, Comp.eraseChecks_inst]
      exact .delay w K s x _ _ _ _
  | forcePending K x cell c fs before after bound =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      simp only [Branch.eraseChecks?, erasePending_append]
      exact .forcePending w K x cell _ _ _ _ bound
  | forceDone K x fs ps none =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      refine .forceDone w K x _ _ ?_
      intro e member
      obtain ⟨e₀, member₀, rfl⟩ := List.mem_map.mp member
      exact none e₀ member₀
  | memo K v x fs ps =>
      refine ⟨_, rfl, Or.inr (Or.inr ?_)⟩
      rw [filterMap_singleton]
      exact .memo w K v x _ _

theorem eraseChecks?_store {b b' : Branch κ Γ star Ty} (h : b.eraseChecks? = some b') :
    b'.store = b.store := by
  rcases b with ⟨K, f, fs, ps⟩
  cases f <;> simp [Branch.eraseChecks?] at h <;> subst h <;> rfl

/-- **One step is matched by at most one step of the program without checks.** -/
theorem step_twins {C C₁ C' : Config κ Γ star D.Ty} (step : Step D P supply C C₁)
    (twins : Twins C C') :
    ∃ C₁', Relation.ReflTransGen (Step D P.eraseChecks supply) C' C₁' ∧ Twins C₁ C₁' := by
  obtain ⟨w, w', b, rest, bs, live, moved⟩ := step
  obtain ⟨world, extra, branches⟩ := twins
  obtain ⟨b', twin, cases⟩ := move_twin moved
  have split : C'.branches = b' ::ₘ (rest.filterMap Branch.eraseChecks? + extra) := by
    rw [branches, Multiset.filterMap_cons_some _ _ _ twin, Multiset.cons_add]
  rcases cases with ⟨_, rfl, stays⟩ | ⟨_, rfl, gone⟩ | step'
  · refine ⟨C', .refl, world, extra, ?_⟩
    rw [split, Multiset.filterMap_add, stays, Multiset.singleton_add, Multiset.cons_add]
  · refine ⟨C', .refl, world, b' ::ₘ extra, ?_⟩
    rw [split, Multiset.filterMap_add, gone, zero_add, Multiset.add_cons]
  · refine ⟨⟨w', bs.filterMap Branch.eraseChecks? + (rest.filterMap Branch.eraseChecks? + extra)⟩,
      .single ?_, rfl, extra, ?_⟩
    · rcases C' with ⟨w₀, B⟩
      simp only at world split
      subst world split
      exact .move _ w' b' _ _ (by rw [eraseChecks?_store twin]; exact live) step'
    · simp only [Multiset.filterMap_add, Multiset.add_assoc]

/-- **Erasure is a forward simulation**: every run is matched by a run of the program without
checks. -/
theorem runs_eraseChecks {C₀ C C₀' : Config κ Γ star D.Ty} (runs : Runs D P supply C₀ C)
    (twins : Twins C₀ C₀') :
    ∃ C', Runs D P.eraseChecks supply C₀' C' ∧ Twins C C' := by
  induction runs with
  | refl => exact ⟨C₀', .refl, twins⟩
  | tail _ step ih =>
      obtain ⟨C', runs', twins'⟩ := ih
      obtain ⟨C₁', runs₁, twins₁⟩ := step_twins step twins'
      exact ⟨C₁', runs'.trans runs₁, twins₁⟩

/-- The initial configurations of a query and of its erasure are twins. -/
theorem initial_twins (spaces : Term S Γ star → Multiset (Row κ Γ star))
    (query : Comp κ Γ star Ty) :
    Twins (Config.initial spaces query) (Config.initial spaces query.eraseChecks) := by
  refine ⟨rfl, 0, ?_⟩
  simp only [Config.initial, add_zero]
  rw [filterMap_singleton]
  rfl

/-! ## Answers -/

theorem eraseChecks?_finished {b b' : Branch κ Γ star D.Ty} (h : b.eraseChecks? = some b')
    (finished : b.Finished) : b'.Finished ∧ b'.answer = b.answer := by
  rcases b with ⟨K, f, fs, ps⟩
  obtain ⟨frames, t, focus⟩ := finished
  simp only at frames focus
  subst frames focus
  simp [Branch.eraseChecks?] at h
  subst h
  exact ⟨⟨rfl, t, rfl⟩, rfl⟩

open Classical in
theorem answers_filterMap_le (B : Multiset (Branch κ Γ star D.Ty)) :
    (B.filter fun b => b.Finished ∧ Solvable b.store).map Branch.answer ≤
      ((B.filterMap Branch.eraseChecks?).filter fun b => b.Finished ∧ Solvable b.store).map
        Branch.answer := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
      by_cases keep : b.Finished ∧ Solvable b.store
      · obtain ⟨finished, live⟩ := keep
        have twin : b.eraseChecks? = some ⟨b.store, b.focus, eraseFrames b.frames,
            erasePending b.pending⟩ := by
          rcases b with ⟨K, f, fs, ps⟩
          obtain ⟨_, t, focus⟩ := finished
          simp only at focus
          subst focus
          rfl
        obtain ⟨finished', same⟩ := eraseChecks?_finished twin finished
        rw [Multiset.filterMap_cons_some _ _ _ twin,
          Multiset.filter_cons_of_pos (p := fun b : Branch κ Γ star D.Ty => b.Finished ∧ Solvable b.store) _
            ⟨finished, live⟩,
          Multiset.filter_cons_of_pos (p := fun b : Branch κ Γ star D.Ty => b.Finished ∧ Solvable b.store) _
            ⟨finished', by rw [eraseChecks?_store twin]; exact live⟩,
          Multiset.map_cons, Multiset.map_cons, same]
        exact Multiset.cons_le_cons _ ih
      · rw [Multiset.filter_cons_of_neg (p := fun b : Branch κ Γ star D.Ty => b.Finished ∧ Solvable b.store) _ keep]
        cases twin : b.eraseChecks? with
        | none => rwa [Multiset.filterMap_cons_none _ _ twin]
        | some b' =>
            rw [Multiset.filterMap_cons_some _ _ _ twin, Multiset.filter_cons]
            split_ifs
            · rw [Multiset.singleton_add, Multiset.map_cons]
              exact ih.trans (Multiset.le_cons_self _ _)
            · rw [zero_add]
              exact ih

open Classical in
/-- **Twins have at least the answers.** -/
theorem answers_le_of_twins {C C' : Config κ Γ star D.Ty} (twins : Twins C C') :
    C.answers ≤ C'.answers := by
  obtain ⟨_, extra, branches⟩ := twins
  unfold Config.answers
  rw [branches, Multiset.filter_add, Multiset.map_add]
  exact (answers_filterMap_le C.branches).trans (Multiset.le_add_right _ _)

open Classical in
/-- **Answers accumulate along a step**: the alternative that moves was not finished. -/
theorem answers_le_of_step {C C' : Config κ Γ star D.Ty} (step : Step D P supply C C') :
    C.answers ≤ C'.answers := by
  obtain ⟨w, w', b, rest, bs, live, moved⟩ := step
  have unfinished : ¬ (b.Finished ∧ Solvable b.store) := by
    rintro ⟨⟨frames, t, focus⟩, _⟩
    rcases b with ⟨K, f, fs, ps⟩
    simp only at frames focus
    subst frames focus
    exact Move.value_still moved
  unfold Config.answers
  simp only
  rw [Multiset.filter_cons_of_neg (p := fun b : Branch κ Γ star D.Ty => b.Finished ∧ Solvable b.store) _ unfinished,
    Multiset.filter_add, Multiset.map_add]
  exact Multiset.le_add_left _ _

/-- **Answers accumulate along a run.** -/
theorem answers_le_of_runs {C C' : Config κ Γ star D.Ty} (runs : Runs D P supply C C') :
    C.answers ≤ C'.answers := by
  induction runs with
  | refl => exact le_rfl
  | tail _ step ih => exact ih.trans (answers_le_of_step step)

/-- **Erasing checks never loses an answer.** For every bag of answers of a quiescent run of a
query, the query without checks reaches a configuration with at least those answers, over the same
world, and every continuation of that run keeps them. -/
theorem outcome_le_eraseChecks (spaces : Term S Γ star → Multiset (Row κ Γ star))
    (query : Comp κ Γ star D.Ty) {A : Multiset (Set (Term S Γ star))}
    (outcome : A ∈ SharedWorld.Outcomes D P supply (Config.initial spaces query)) :
    ∃ C', Runs D P.eraseChecks supply (Config.initial spaces query.eraseChecks) C' ∧ A ≤ C'.answers ∧
      ∀ C'', Runs D P.eraseChecks supply C' C'' → A ≤ C''.answers := by
  obtain ⟨C, runs, _, rfl⟩ := outcome
  obtain ⟨C', runs', twins⟩ := runs_eraseChecks runs (initial_twins spaces query)
  exact ⟨C', runs', answers_le_of_twins twins,
    fun C'' more => (answers_le_of_twins twins).trans (answers_le_of_runs more)⟩

end CheckErasure

/-! ## The surface: making declared value types unknown -/

namespace Elaboration

/-- **A less precise type**: a value type becomes the unknown type; the unknown type and the held
types stay. -/
def MTy.imprecise : MTy → MTy
  | .value _ => .undefined
  | T => T

theorem MTy.held_imprecise (T : MTy) : T.imprecise.held = T.held := by
  cases T <;> rfl

/-- A declaration with every value type made unknown. -/
def Decl.imprecise (d : Decl) : Decl :=
  ⟨d.head, d.params.map MTy.imprecise, d.result.imprecise⟩

/-- **The less precise program**: every declared value type made unknown. -/
def SProgram.imprecise (P : SProgram) : SProgram :=
  ⟨P.decls.map Decl.imprecise, P.equations⟩

/-- **The fragment**: every position to which a declaration gives a value type is one the
strategy passes by value. -/
def ValueTypesByValue (π : Params) (decls : List Decl) : Prop :=
  ∀ d ∈ decls, ∀ (i : ℕ) (name : String), d.params[i]? = some (.value name) →
    π.strategy d.head i = .value

/-- A passing with its check dropped. -/
def Pass.imprecise : Pass → Pass
  | .evaluate (some _) => .evaluate none
  | p => p

theorem declOf_imprecise (decls : List Decl) (f : String) :
    declOf (decls.map Decl.imprecise) f = (declOf decls f).map Decl.imprecise := by
  unfold declOf
  rw [List.find?_map]
  rfl

variable {π : Params} {decls : List Decl}

theorem passOf_imprecise (fragment : ValueTypesByValue π decls) (f : String) (i : ℕ) (a : View) :
    passOf π (decls.map Decl.imprecise) f i a = (passOf π decls f i a).imprecise := by
  unfold passOf
  cases a
  case holdMark => rfl
  case runMark => rfl
  all_goals
    rw [declOf_imprecise]
    cases h : declOf decls f with
    | none => simp only [Option.map]; cases π.strategy f i <;> rfl
    | some d =>
        simp only [Option.map, Decl.imprecise, List.getElem?_map]
        cases hp : d.params[i]? with
        | none => cases π.strategy f i <;> rfl
        | some T =>
            cases T with
            | undefined => simp only [MTy.imprecise]; cases π.strategy f i <;> rfl
            | atom => rfl
            | code n => rfl
            | value n =>
                have head : d.head = f := by simpa using List.find?_some h
                have byValue := fragment d (List.mem_of_find?_eq_some h) i n hp
                rw [head] at byValue
                simp only [MTy.imprecise, byValue]
                rfl

theorem eraseChecks_varAt (m : VarMode) (x : MData) : (varAt π m x).eraseChecks = varAt π m x := by
  cases m <;> simp only [varAt] <;> (try split) <;> rfl

theorem finish_imprecise (f : String) (args : List MData) :
    finish (decls.map Decl.imprecise) f args = (finish decls f args).eraseChecks := by
  unfold finish
  rw [declOf_imprecise]
  cases declOf decls f with
  | none => rfl
  | some d =>
      rcases d with ⟨head, params, result⟩
      cases result <;> rfl

mutual
theorem elabText_imprecise (fragment : ValueTypesByValue π decls) (modes : Name mkeys → VarMode)
    (path : List ℕ) : (v : View) →
      elabText π (decls.map Decl.imprecise) modes path v = (elabText π decls modes path v).eraseChecks
  | .holdMark _ _ => rfl
  | .runMark o inner => by
      have ih := elabText_imprecise fragment modes path inner
      cases inner with
      | var o' x => rfl
      | _ => simpa only [elabText] using ih
  | .var o x => by simp only [elabText]; exact (eraseChecks_varAt _ _).symm
  | .symbol _ _ => rfl
  | .call _ f args => by
      simp only [elabText]
      exact elabArgs_imprecise fragment modes path f 0 args []
  | .inert _ => rfl
  | .other _ => rfl

theorem elabArgs_imprecise (fragment : ValueTypesByValue π decls) (modes : Name mkeys → VarMode)
    (path : List ℕ) (f : String) : (i : ℕ) → (args : List View) → (done : List MData) →
      elabArgs π (decls.map Decl.imprecise) modes path f i args done =
        (elabArgs π decls modes path f i args done).eraseChecks
  | i, [], done => by
      simp only [elabArgs]
      exact finish_imprecise f done.reverse
  | i, a :: rest, done => by
      have ihA := elabText_imprecise fragment modes (path ++ [i]) a
      have ihRest := fun done' => elabArgs_imprecise fragment modes path f (i + 1) rest done'
      simp only [elabArgs]
      rw [passOf_imprecise fragment]
      cases passOf π decls f i a with
      | text u => exact ihRest _
      | byName => exact ihRest _
      | evaluate check =>
          cases check <;> simp only [Pass.imprecise, Comp.eraseChecks, ihA, ihRest]
      | byNeed => simp only [Pass.imprecise, Comp.eraseChecks, ihA, ihRest]
end

theorem paramMode_imprecise (fragment : ValueTypesByValue π decls) (f : String) (i : ℕ) :
    paramMode π (decls.map Decl.imprecise) f i = paramMode π decls f i := by
  unfold paramMode
  rw [passOf_imprecise fragment]
  cases passOf π decls f i (.inert (sym "")) with
  | evaluate check => cases check <;> rfl
  | _ => rfl

theorem paramModes_imprecise (fragment : ValueTypesByValue π decls) (e : SEquation) :
    paramModes π (decls.map Decl.imprecise) e = paramModes π decls e := by
  funext x
  unfold paramModes
  split <;> simp only [paramMode_imprecise fragment]

theorem elabComp_imprecise (fragment : ValueTypesByValue π decls) (modes : Name mkeys → VarMode)
    (path : List ℕ) (source : SComp) (readText : MData → View) :
    elabComp π (decls.map Decl.imprecise) modes path source readText =
      (elabComp π decls modes path source readText).eraseChecks := by
  induction source generalizing path with
  | text t => exact elabText_imprecise fragment modes path _
  | let_ s p c k ihc ihk => simp only [elabComp, Comp.eraseChecks, ihc, ihk]
  | choice c d ihc ihd => simp only [elabComp, Comp.eraseChecks, ihc, ihd]
  | fail => rfl
  | query sp p k ih => simp only [elabComp, Comp.eraseChecks, ih]
  | add sp t k ih => simp only [elabComp, Comp.eraseChecks, ih]
  | remove sp t k ih => simp only [elabComp, Comp.eraseChecks, ih]
  | new s x k ih => simp only [elabComp, Comp.eraseChecks, ih]

theorem elabBody_imprecise (fragment : ValueTypesByValue π decls) (e : SEquation) :
    elabBody π (decls.map Decl.imprecise) e = (elabBody π decls e).eraseChecks := by
  unfold elabBody
  rw [paramModes_imprecise fragment]
  split
  · split
    · rfl
    · exact elabText_imprecise fragment _ _ _
    · rw [declOf_imprecise]
      cases declOf decls e.head with
      | none => exact elabText_imprecise fragment _ _ _
      | some d =>
          simp only [Option.map, Decl.imprecise, MTy.held_imprecise]
          split
          · rfl
          · exact elabText_imprecise fragment _ _ _
  · exact elabComp_imprecise fragment _ _ _ _

theorem elabEquation_imprecise (fragment : ValueTypesByValue π decls) (e : SEquation) :
    elabEquation π (decls.map Decl.imprecise) e = (elabEquation π decls e).eraseChecks := by
  simp only [elabEquation, Equation.eraseChecks, elabBody_imprecise fragment]

theorem reading_imprecise (fragment : ValueTypesByValue π decls) (t : MData) :
    reading π (decls.map Decl.imprecise) t = (reading π decls t).eraseChecks :=
  elabText_imprecise fragment _ _ _

/-- **The less precise program elaborates to the program without checks**, on the fragment where
every position given a value type is passed by value. -/
theorem elaborate_imprecise (P : SProgram) (fragment : ValueTypesByValue π P.decls) :
    elaborate π P.imprecise = (elaborate π P).eraseChecks := by
  simp only [elaborate, SProgram.imprecise, Program.eraseChecks, List.map_map]
  congr 1
  · exact List.map_congr_left fun e _ => elabEquation_imprecise fragment e
  · funext t
    exact reading_imprecise fragment t

theorem elabQuery_imprecise (P : SProgram) (fragment : ValueTypesByValue π P.decls) (q : SComp) :
    elabQuery π P.imprecise q = (elabQuery π P q).eraseChecks :=
  elabComp_imprecise fragment _ _ q _

/-- **The answer part of the dynamic gradual guarantee.** On the fragment where every position a
declaration gives a value type is passed by value, making the declared value types unknown never
loses an answer: for every bag of answers of a quiescent run of a query, the less precise program
reaches a configuration with at least those answers, and every continuation keeps them. -/
theorem gradual_guarantee (τ : Typing) (P : SProgram) (fragment : ValueTypesByValue π P.decls)
    (supply : ℕ → MClosed) (spaces : MClosed → Multiset (Row mkeys [] ())) (q : SComp)
    {A : Multiset (Set MClosed)}
    (outcome : A ∈ SharedWorld.Outcomes τ.discipline (elaborate π P) supply
      (Config.initial spaces (elabQuery π P q))) :
    ∃ C', Runs τ.discipline (elaborate π P.imprecise) supply
        (Config.initial spaces (elabQuery π P.imprecise q)) C' ∧ A ≤ C'.answers ∧
      ∀ C'', Runs τ.discipline (elaborate π P.imprecise) supply C' C'' → A ≤ C''.answers := by
  rw [elaborate_imprecise P fragment, elabQuery_imprecise P fragment q]
  exact CheckErasure.outcome_le_eraseChecks spaces _ outcome

end Elaboration

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
