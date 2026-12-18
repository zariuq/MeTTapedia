module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExactErasure
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleImprecision

/-!
# Exact erasure needs its checks to admit: one instance each way, inside the fragment

The surface program

```
(: f (-> T %Undefined%))
!(f 7)
```

with no equations, read by value everywhere, under the discipline `numbers`. Every position given
a value type is passed by value, so the program is inside the fragment of
`Elaboration.gradual_guarantee` for either `T` (`inside`).

* **`T = Number`: the check admits.** Every configuration the declared program reaches is one of
  seven (`good_runs`), and the one pending check, of `7` at `Number`, admits it (`good_certified`).
  So making the type unknown leaves the outcomes unchanged (`good_exact`), by
  `Elaboration.exact_erasure`.
* **`T = Bool`: the check refuses.** Every configuration the declared program reaches has no answer
  (`bad_no_answer`), while the less precise program answers `(f 7)` (`bad_imprecise_answers`). So
  the outcomes differ (`bad_not_exact`): inside the fragment, answers survive erasure, but equality
  needs certified checks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleCertification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Elaboration Toolkit CheckErasure
open ExampleImprecision (supply sp frameF Q0)

/-- By value at every position. -/
def params : Params := ⟨fun _ _ => .value, false, false⟩

/-- The program declaring `f` at a type `T`, with no equations. -/
def src (T : MTy) : SProgram := ⟨[⟨"f", [T], .undefined⟩], []⟩

def goal : SComp := .text (tuple [sym "f", num 7])

abbrev D : Discipline MSig [] () := ⟨MTy, numbers.admits⟩

abbrev results (s : SProgram) :=
  SharedWorld.Outcomes D (elaborate params s) supply (Config.initial sp (elabQuery params s goal))

def good : MTy := .value "Number"
def bad : MTy := .value "Bool"

/-- **Inside the fragment** for every type. -/
theorem inside (T : MTy) : ValueTypesByValue params (src T).decls := fun _ _ _ _ _ => rfl

def x : MData := foD [0] [3, 0] 0
def k : List (Constraint mkeys [] ()) := [(x, num 7)]
def v : MData := tuple [sym "f", x]
def answer : MClosed := ctuple [csym "f", cnum 7]

theorem live_k : Solvable k :=
  ⟨Empty, noNames, ExampleLet.constant (cnum 7), fun e member => by
    rw [List.mem_singleton.mp member]; rfl⟩

theorem v_determines : Determines k v answer := by
  refine ⟨live_k, fun target σ solved => ?_⟩
  have same : instantiate σ x = instantiate σ (num 7) := solved (x, num 7) (List.mem_singleton_self _)
  change tupleAt [symAt "f", instantiate σ x] = _
  rw [same]
  rfl

theorem seven_determines : Determines ([] : List (Constraint mkeys [] ())) (num 7) (cnum 7) :=
  ⟨live_nil, fun _ _ _ => rfl⟩

/-! ## Moves of one alternative -/

section Moves

variable {d : Discipline MSig [] ()} {p : Program mkeys [] () d.Ty} {s : ℕ → MClosed}
  {w w' : World mkeys [] ()} {bs : Multiset (Branch mkeys [] () d.Ty)}
  {c r : Comp mkeys [] () d.Ty} {fs : List (Frame mkeys [] () d.Ty)} {T : d.Ty}
  {u z : MData} {site : List ℕ}

theorem step_cases {C₀ C : Config mkeys [] () d.Ty} (step : Step d p s C₀ C) :
    ∃ w w' b rest bs, C₀ = ⟨w, b ::ₘ rest⟩ ∧ C = ⟨w', bs + rest⟩ ∧ Move d p s w b w' bs := by
  cases step with
  | move w w' b rest bs _ moved => exact ⟨w, w', b, rest, bs, rfl, rfl, moved⟩

theorem bind_move (moved : Move d p s w ⟨[], .eval (.let_ site z c r), [], []⟩ w' bs) :
    w' = w ∧ bs = {⟨[], .eval c, [.bindTo site z r], []⟩} := by
  cases moved
  exact ⟨rfl, rfl⟩

theorem check_move (moved : Move d p s w ⟨[], .eval (.check T c), fs, []⟩ w' bs) :
    w' = w ∧ bs = {⟨[], .eval c, .checkAt T :: fs, []⟩} := by
  cases moved
  exact ⟨rfl, rfl⟩

theorem ret_move (moved : Move d p s w ⟨[], .eval (.ret u), fs, []⟩ w' bs) :
    w' = w ∧ bs = {⟨[], .value u, fs, []⟩} := by
  cases moved
  exact ⟨rfl, rfl⟩

theorem admitted_move (moved : Move d p s w ⟨[], .value u, .checkAt T :: fs, []⟩ w' bs)
    (yes : ∃ g, Reads ([] : List (Constraint mkeys [] ())) u g ∧ d.admits T g) :
    w' = w ∧ bs = {⟨[], .value u, fs, []⟩} := by
  cases moved with
  | admitted => exact ⟨rfl, rfl⟩
  | refused _ _ _ _ _ none =>
      obtain ⟨g, reads, admits⟩ := yes
      exact (none g reads admits).elim

theorem refused_move (moved : Move d p s w ⟨[], .value u, .checkAt T :: fs, []⟩ w' bs)
    (no : ∃ g, Reads ([] : List (Constraint mkeys [] ())) u g ∧ ¬ d.admits T g) :
    w' = w ∧ bs = {⟨[], .refused u T, [], []⟩} := by
  cases moved with
  | admitted _ _ _ _ _ all =>
      obtain ⟨g, reads, denied⟩ := no
      exact (denied (all g reads)).elim
  | refused => exact ⟨rfl, rfl⟩

theorem letbind_move {K : List (Constraint mkeys [] ())}
    (moved : Move d p s w ⟨K, .value u, [.bindTo site z r], []⟩ w' bs) :
    w' = w.fresh ∧ bs = {⟨K ++ [(instantiate (openAt mkeys site w.scope) z, u)],
      .eval (r.inst (openAt mkeys site w.scope)), [], []⟩} := by
  cases moved
  exact ⟨rfl, rfl⟩

theorem unmatched_move {K : List (Constraint mkeys [] ())} (none : p.equations = [])
    (moved : Move d p s w ⟨K, .eval (.apply u), [], []⟩ w' bs) :
    w' = w ∧ bs = {⟨K, .value u, [], []⟩} := by
  cases moved with
  | apply _ _ _ _ matched =>
      obtain ⟨e, member, _⟩ := matched
      rw [none] at member
      cases member
  | unmatched => exact ⟨rfl, rfl⟩

end Moves

/-! ## `Number`: the check admits, and erasure is exact -/

def W0 : World mkeys [] () := ⟨0, 0, sp⟩
def W1 : World mkeys [] () := ⟨1, 0, sp⟩

def g0 : Branch mkeys [] () MTy :=
  ⟨[], .eval (.let_ [3, 0] Q0 (.check good (.ret (num 7))) (.apply (tuple [sym "f", Q0]))), [], []⟩
def g1 : Branch mkeys [] () MTy := ⟨[], .eval (.check good (.ret (num 7))), [frameF], []⟩
def g2 : Branch mkeys [] () MTy := ⟨[], .eval (.ret (num 7)), [.checkAt good, frameF], []⟩
def g3 : Branch mkeys [] () MTy := ⟨[], .value (num 7), [.checkAt good, frameF], []⟩
def g4 : Branch mkeys [] () MTy := ⟨[], .value (num 7), [frameF], []⟩
def g5 : Branch mkeys [] () MTy := ⟨k, .eval (.apply v), [], []⟩
def g6 : Branch mkeys [] () MTy := ⟨k, .value v, [], []⟩

theorem seven_admitted : ∃ g, Reads ([] : List (Constraint mkeys [] ())) (num 7) g ∧ D.admits good g :=
  ⟨cnum 7, (seven_determines.reads_iff _).mpr rfl, ⟨7, rfl⟩⟩

/-- **The declared program at `Number` reaches exactly these seven configurations.** -/
theorem good_runs {C : Config mkeys [] () MTy}
    (runs : Runs D (elaborate params (src good)) supply (Config.initial sp (elabQuery params (src good) goal)) C) :
    C = ⟨W0, {g0}⟩ ∨ C = ⟨W0, {g1}⟩ ∨ C = ⟨W0, {g2}⟩ ∨ C = ⟨W0, {g3}⟩ ∨ C = ⟨W0, {g4}⟩ ∨
      C = ⟨W1, {g5}⟩ ∨ C = ⟨W1, {g6}⟩ := by
  induction runs with
  | refl => exact .inl rfl
  | tail _ step ih =>
      obtain ⟨w, w', b, rest, bs, rfl, rfl, moved⟩ := step_cases step
      rcases ih with same | same | same | same | same | same | same <;>
        injection same with hw hb <;>
        obtain ⟨rfl, rfl⟩ := (Multiset.singleton_eq_cons_iff _).mp hb.symm <;>
        subst hw
      · obtain ⟨rfl, rfl⟩ := bind_move moved
        rw [add_zero]
        exact .inr (.inl rfl)
      · obtain ⟨rfl, rfl⟩ := check_move moved
        rw [add_zero]
        exact .inr (.inr (.inl rfl))
      · obtain ⟨rfl, rfl⟩ := ret_move moved
        rw [add_zero]
        exact .inr (.inr (.inr (.inl rfl)))
      · obtain ⟨rfl, rfl⟩ := admitted_move moved seven_admitted
        rw [add_zero]
        exact .inr (.inr (.inr (.inr (.inl rfl))))
      · obtain ⟨rfl, rfl⟩ := letbind_move moved
        rw [add_zero]
        exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · obtain ⟨rfl, rfl⟩ := unmatched_move rfl moved
        rw [add_zero]
        exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
      · exact absurd moved Move.value_still

/-- **Every check the declared program reaches at `Number` admits.** -/
theorem good_certified :
    Certified (D := D) (elaborate params (src good)) supply
      (Config.initial sp (elabQuery params (src good) goal)) := by
  intro C runs b member _ u T fs focus frames
  rcases good_runs runs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain rfl := Multiset.mem_singleton.mp member <;>
    simp [g0, g1, g2, g3, g4, g5, g6, frameF] at focus frames
  obtain ⟨rfl, -⟩ := frames
  subst focus
  refine ⟨fun g reads => ?_, cnum 7, (seven_determines.reads_iff _).mpr rfl⟩
  rw [(seven_determines.reads_iff g).mp reads]
  exact ⟨7, rfl⟩

/-- **At `Number`, making the type unknown leaves the outcomes unchanged.** -/
theorem good_exact : results (src good).imprecise = results (src good) :=
  exact_erasure numbers (src good) (inside good) supply sp goal good_certified

/-! ## `Bool`: the check refuses, and erasure is not exact -/

def b0 : Branch mkeys [] () MTy :=
  ⟨[], .eval (.let_ [3, 0] Q0 (.check bad (.ret (num 7))) (.apply (tuple [sym "f", Q0]))), [], []⟩
def b1 : Branch mkeys [] () MTy := ⟨[], .eval (.check bad (.ret (num 7))), [frameF], []⟩
def b2 : Branch mkeys [] () MTy := ⟨[], .eval (.ret (num 7)), [.checkAt bad, frameF], []⟩
def b3 : Branch mkeys [] () MTy := ⟨[], .value (num 7), [.checkAt bad, frameF], []⟩
def b4 : Branch mkeys [] () MTy := ⟨[], .refused (num 7) bad, [], []⟩

/-- **Every configuration the declared program reaches at `Bool` has no answer.** -/
theorem bad_no_answer {C : Config mkeys [] () MTy}
    (runs : Runs D (elaborate params (src bad)) supply (Config.initial sp (elabQuery params (src bad) goal)) C) :
    Config.answers (D := D) C = 0 := by
  have reached : C = ⟨W0, {b0}⟩ ∨ C = ⟨W0, {b1}⟩ ∨ C = ⟨W0, {b2}⟩ ∨ C = ⟨W0, {b3}⟩ ∨ C = ⟨W0, {b4}⟩ := by
    induction runs with
    | refl => exact .inl rfl
    | tail _ step ih =>
        obtain ⟨w, w', b, rest, bs, rfl, rfl, moved⟩ := step_cases step
        rcases ih with same | same | same | same | same <;>
          injection same with hw hb <;>
          obtain ⟨rfl, rfl⟩ := (Multiset.singleton_eq_cons_iff _).mp hb.symm <;>
          subst hw
        · obtain ⟨rfl, rfl⟩ := bind_move moved
          rw [add_zero]
          exact .inr (.inl rfl)
        · obtain ⟨rfl, rfl⟩ := check_move moved
          rw [add_zero]
          exact .inr (.inr (.inl rfl))
        · obtain ⟨rfl, rfl⟩ := ret_move moved
          rw [add_zero]
          exact .inr (.inr (.inr (.inl rfl)))
        · obtain ⟨rfl, rfl⟩ := refused_move moved ⟨cnum 7, (seven_determines.reads_iff _).mpr rfl,
            by rintro (same | same) <;> cases same⟩
          rw [add_zero]
          exact .inr (.inr (.inr (.inr rfl)))
        · exact absurd moved Move.refused_still
  classical
  rcases reached with rfl | rfl | rfl | rfl | rfl <;>
    apply Multiset.eq_zero_of_forall_notMem <;>
    intro z member <;>
    simp only [Config.answers, Multiset.mem_map, Multiset.mem_filter, Multiset.mem_singleton] at member <;>
    obtain ⟨_, ⟨rfl, ⟨⟨frames, _, same⟩, _⟩⟩, _⟩ := member <;>
    simp [b0, b1, b2, b3, b4] at frames same

/-- **The less precise program at `Bool` answers `(f 7)`.** -/
theorem bad_imprecise_answers : {{answer}} ∈ results (src bad).imprecise := by
  let b : Branch mkeys [] () MTy := ⟨k, .value v, [], []⟩
  refine ⟨⟨W1, {b}⟩, ?_, Config.quiescent_single, ?_⟩
  · refine Relation.ReflTransGen.tail (b := ⟨W1, {⟨k, .eval (.apply v), [], []⟩}⟩) ?_
      (step_one live_k (.unmatched _ _ _ _ _ (by intro _ member; cases member)))
    refine Relation.ReflTransGen.tail (b := ⟨W0, {⟨[], .value (num 7), [frameF], []⟩}⟩) ?_
      (step_one live_nil (.letBind _ _ _ _ _ _ _ _))
    refine Relation.ReflTransGen.tail (b := ⟨W0, {⟨[], .eval (.ret (num 7)), [frameF], []⟩}⟩) ?_
      (step_one live_nil (.ret _ _ _ _ _))
    exact Relation.ReflTransGen.single (step_one live_nil (.letStart _ _ _ _ _ _ _ _))
  · rw [answers_singleton (D := D) (b := b) ⟨rfl, _, rfl⟩ live_k, answer_of_determines rfl v_determines]

/-- **At `Bool` the outcomes differ**: inside the fragment, without certified checks, erasure keeps
the answers but is not exact. -/
theorem bad_not_exact : results (src bad).imprecise ≠ results (src bad) := by
  intro equal
  have answers := bad_imprecise_answers
  rw [equal] at answers
  obtain ⟨_, runs, _, same⟩ := answers
  rw [bad_no_answer runs] at same
  exact Multiset.singleton_ne_zero _ same.symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleCertification
