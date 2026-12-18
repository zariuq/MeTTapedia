module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.CheckErasure
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Toolkit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleLet

/-!
# Outside the fragment, making a value type unknown loses an answer

The surface program

```
(: f (-> Number %Undefined%))
(= (g) 7)
!(f (g))
```

read with a strategy that passes the argument of `f` as data. The declaration gives that position a
value type, so the strategy is not consulted there: `(g)` is computed and checked, and `f` is called
on its value. The run ends with the one answer `(f 7)` (`precise_example`).

Making the value type unknown (`SProgram.imprecise`) leaves the position to the strategy, which
passes `(g)` as text. Every run of the less precise program stays at its start or ends with the one
answer `(f (g))` (`lessPrecise_runs`). So the answer `(f 7)` is lost on every run
(`gradual_guarantee_fails`). The program lies outside the fragment of
`Elaboration.gradual_guarantee`: a position with a value type is not passed by value
(`not_valueTypesByValue`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleImprecision

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Elaboration Toolkit

/-- The discipline that admits every value at every type. -/
def τ : Typing := ⟨fun _ _ => True, fun _ => trivial, fun _ _ _ => trivial⟩

/-- The discipline of `τ`, with its type language on the nose (`τ.discipline` by definition). -/
abbrev D : Discipline MSig [] () := ⟨MTy, τ.admits⟩

theorem discipline_eq : τ.discipline = D := rfl

def supply : ℕ → MClosed := fun _ => csym "h"

abbrev sp : MClosed → Multiset (Row mkeys [] ()) := fun _ => 0

/-! ## The surface program and its two elaborations -/

def fDecl : Decl := ⟨"f", [.value "Number"], .undefined⟩
def gS : SEquation := ⟨[100], "g", [], .text (num 7)⟩
def surface : SProgram := ⟨[fDecl], [gS]⟩

def g : MData := tuple [sym "g"]
def querySurface : SComp := .text (tuple [sym "f", g])

/-- The strategy passes the argument of `f` as data, and every other position by value. -/
def params : Params := ⟨fun f _ => if f = "f" then .data else .value, false, false⟩

/-- **Outside the fragment**: `f`'s argument has a value type and is not passed by value. -/
theorem not_valueTypesByValue : ¬ ValueTypesByValue params surface.decls := by
  intro byValue
  have := byValue fDecl (List.mem_singleton_self _) 0 "Number" rfl
  simp [params, fDecl] at this

def gE : Equation mkeys [] () MTy := ⟨[100], g, .ret (num 7)⟩

def precise : Program mkeys [] () MTy := ⟨[gE], (elaborate params surface).reflect⟩
def lessPrecise : Program mkeys [] () MTy := ⟨[gE], (elaborate params surface.imprecise).reflect⟩

theorem elaborate_precise : elaborate params surface = precise := rfl
theorem elaborate_lessPrecise : elaborate params surface.imprecise = lessPrecise := rfl

def Q0 : MData := foD [] [3, 0] 0
def T : MTy := .value "Number"
def frameF : Frame mkeys [] () MTy := .bindTo [3, 0] Q0 (.apply (tuple [sym "f", Q0]))

/-- **The query, declared**: `(g)` is computed and checked, then `f` is called on its value. -/
def preciseQuery : Comp mkeys [] () MTy := .let_ [3, 0] Q0 (.check T (.apply g)) (.apply (tuple [sym "f", Q0]))

/-- **The query, less precise**: `(g)` is passed as text. -/
def impreciseQuery : Comp mkeys [] () MTy := .apply (tuple [sym "f", g])

theorem query_precise : elabQuery params surface querySurface = preciseQuery := rfl
theorem query_lessPrecise : elabQuery params surface.imprecise querySurface = impreciseQuery := rfl

/-! ## The declared program answers `(f 7)` -/

def K1 : List (Constraint mkeys [] ()) := [(g, g)]
def Q1 : MData := foD [1] [3, 0] 0
def K2 : List (Constraint mkeys [] ()) := K1 ++ [(Q1, num 7)]
def finalB : Branch mkeys [] () MTy := ⟨K2, .value (tuple [sym "f", Q1]), [], []⟩

theorem liveK2 : Solvable K2 :=
  ⟨Empty, noNames, ExampleLet.constant (cnum 7), fun e member => by
    simp only [K2, K1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;> rfl⟩

theorem final_determines : Determines K2 (tuple [sym "f", Q1]) (ctuple [csym "f", cnum 7]) := by
  refine ⟨liveK2, fun target σ solved => ?_⟩
  have q := solved (Q1, num 7) (by simp [K2])
  show tupleAt [symAt "f", instantiate σ Q1] = _
  rw [q]
  rfl

theorem precise_runs :
    Runs D precise supply (Config.initial sp preciseQuery) ⟨⟨2, 0, sp⟩, {finalB}⟩ := by
  have liveK1 : Solvable K1 := solvable_of_append liveK2
  have matched : ∃ e ∈ precise.equations, Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, g)]) :=
    ⟨gE, List.mem_singleton_self _, liveK1⟩
  have unmatched : ∀ e ∈ precise.equations,
      ¬ Solvable (K2 ++ [(instantiate (copyAt mkeys 2) e.lhs, tuple [sym "f", Q1])]) := by
    intro e member
    rw [List.mem_singleton.mp member]
    exact dead_of_length (ts := [sym "g"]) (ts' := [sym "f", Q1])
      (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  -- the call of `f` is unmatched: its text is the answer
  refine Relation.ReflTransGen.tail (b := ⟨⟨2, 0, sp⟩,
      {⟨K2, .eval (.apply (tuple [sym "f", Q1])), [], []⟩}⟩) ?_
    (step_one liveK2 (.unmatched _ _ _ _ _ unmatched))
  -- the value of `(g)` is bound
  refine Relation.ReflTransGen.tail (b := ⟨⟨1, 0, sp⟩, {⟨K1, .value (num 7), [frameF], []⟩}⟩) ?_
    (step_one liveK1 (.letBind _ _ _ _ _ _ _ _))
  -- the check admits it
  refine Relation.ReflTransGen.tail (b := ⟨⟨1, 0, sp⟩, {⟨K1, .value (num 7), [.checkAt T, frameF], []⟩}⟩) ?_
    (step_one liveK1 (.admitted _ _ _ _ _ _ fun _ _ => trivial))
  refine Relation.ReflTransGen.tail (b := ⟨⟨1, 0, sp⟩, {⟨K1, .eval (.ret (num 7)), [.checkAt T, frameF], []⟩}⟩) ?_
    (step_one liveK1 (.ret _ _ _ _ _))
  -- the call of `(g)`
  refine Relation.ReflTransGen.tail (b := ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply g), [.checkAt T, frameF], []⟩}⟩) ?_
    (Step.of_eq (D := D) (P := precise) (supply := supply) (rest := 0) rfl (by rw [add_zero]; rfl)
      live_nil (.apply ⟨0, 0, sp⟩ [] g [.checkAt T, frameF] [] matched))
  refine Relation.ReflTransGen.tail (b := ⟨⟨0, 0, sp⟩, {⟨[], .eval (.check T (.apply g)), [frameF], []⟩}⟩) ?_
    (step_one live_nil (.checkStart _ _ _ _ _ _))
  exact Relation.ReflTransGen.single (step_one live_nil (.letStart _ _ _ _ _ _ _ _))

theorem precise_quiescent : Config.Quiescent (D := D) precise supply
    (⟨⟨2, 0, sp⟩, {finalB}⟩ : Config mkeys [] () MTy) :=
  Config.quiescent_of_finished fun b member _ => by
    rw [Multiset.mem_singleton.mp member]
    exact ⟨rfl, _, rfl⟩

theorem precise_answers : Config.answers (D := D) (⟨⟨2, 0, sp⟩, {finalB}⟩ : Config mkeys [] () MTy) =
    {{ctuple [csym "f", cnum 7]}} := by
  rw [answers_singleton (D := D) (b := finalB) ⟨rfl, _, rfl⟩ liveK2,
    answer_of_determines rfl final_determines]

/-- **The declared program answers `(f 7)`.** -/
theorem precise_example :
    {{ctuple [csym "f", cnum 7]}} ∈ SharedWorld.Outcomes D (elaborate params surface) supply
      (Config.initial sp (elabQuery params surface querySurface)) := by
  rw [elaborate_precise, query_precise]
  exact ⟨_, precise_runs, precise_quiescent, precise_answers⟩

/-! ## The less precise program answers only `(f (g))` -/

def W0 : World mkeys [] () := ⟨0, 0, sp⟩
def b0 : Branch mkeys [] () MTy := ⟨[], .eval impreciseQuery, [], []⟩
def b1 : Branch mkeys [] () MTy := ⟨[], .value (tuple [sym "f", g]), [], []⟩

/-- A step, unfolded. -/
theorem step_cases {D' : Discipline MSig [] ()} {P' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
    {C₀ C : Config mkeys [] () D'.Ty} (step : Step D' P' supply' C₀ C) :
    ∃ w w' b rest bs, C₀ = ⟨w, b ::ₘ rest⟩ ∧ C = ⟨w', bs + rest⟩ ∧ Move D' P' supply' w b w' bs := by
  cases step with
  | move w w' b rest bs _ moved => exact ⟨w, w', b, rest, bs, rfl, rfl, moved⟩

/-- A call moves by one alternative per equation, which needs an equation to match, or returns
itself. -/
theorem apply_move {D' : Discipline MSig [] ()} {P' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
    {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {t : MData}
    {fs : List (Frame mkeys [] () D'.Ty)} {ps : List (MData × Comp mkeys [] () D'.Ty)}
    {bs : Multiset (Branch mkeys [] () D'.Ty)}
    (moved : Move D' P' supply' w ⟨K, .eval (.apply t), fs, ps⟩ w' bs) :
    (∃ e ∈ P'.equations, Solvable (K ++ [(instantiate (copyAt mkeys w.scope) e.lhs, t)])) ∨
      (w' = w ∧ bs = {⟨K, .value t, fs, ps⟩}) := by
  cases moved with
  | apply _ _ _ _ matched => exact .inl matched
  | unmatched => exact .inr ⟨rfl, rfl⟩

/-- **Every run of the less precise program** stays at its start or ends after its one call. -/
theorem lessPrecise_runs {C : Config mkeys [] () MTy}
    (runs : Runs D lessPrecise supply (Config.initial sp impreciseQuery) C) :
    C = ⟨W0, {b0}⟩ ∨ C = ⟨W0, {b1}⟩ := by
  induction runs with
  | refl => exact .inl rfl
  | tail _ step ih =>
      obtain ⟨w, w', b, rest, bs, rfl, rfl, moved⟩ := step_cases step
      rcases ih with same | same
      · injection same with hw hb
        obtain ⟨rfl, rfl⟩ := (Multiset.singleton_eq_cons_iff _).mp hb.symm
        subst hw
        rcases apply_move (D' := D) (P' := lessPrecise) (supply' := supply) moved with
          ⟨e, member, live⟩ | ⟨rfl, rfl⟩
        · rw [List.mem_singleton.mp member] at live
          exact absurd live (dead_of_length (ts := [sym "g"]) (ts' := [sym "f", g])
            (List.mem_singleton_self _) (by simp))
        · exact .inr rfl
      · injection same with hw hb
        obtain ⟨rfl, rfl⟩ := (Multiset.singleton_eq_cons_iff _).mp hb.symm
        exact absurd moved Move.value_still

theorem b1_determines : Determines ([] : List (Constraint mkeys [] ())) (tuple [sym "f", g])
    (ctuple [csym "f", ctuple [csym "g"]]) :=
  ⟨live_nil, fun _ _ _ => rfl⟩

theorem lessPrecise_answers {C : Config mkeys [] () MTy}
    (runs : Runs D lessPrecise supply (Config.initial sp impreciseQuery) C) :
    Config.answers (D := D) C = 0 ∨ Config.answers (D := D) C = {{ctuple [csym "f", ctuple [csym "g"]]}} := by
  rcases lessPrecise_runs runs with rfl | rfl
  · left
    unfold Config.answers
    apply Multiset.eq_zero_of_forall_notMem
    intro x member
    simp only [Multiset.mem_map, Multiset.mem_filter, Multiset.mem_singleton] at member
    obtain ⟨b, ⟨rfl, ⟨_, t, focus⟩, _⟩, _⟩ := member
    simp [b0, impreciseQuery] at focus
  · right
    rw [answers_singleton (D := D) (b := b1) ⟨rfl, _, rfl⟩ live_nil,
      answer_of_determines rfl b1_determines]

theorem answers_differ : ctuple [csym "f", cnum 7] ≠ ctuple [csym "f", ctuple [csym "g"]] := by
  decide

/-- **The guarantee fails outside the fragment.** The declared program has the outcome `{(f 7)}`;
no configuration that the less precise program reaches has the answer `(f 7)`. -/
theorem gradual_guarantee_fails :
    ¬ ValueTypesByValue params surface.decls ∧
      ∃ A ∈ SharedWorld.Outcomes D (elaborate params surface) supply
          (Config.initial sp (elabQuery params surface querySurface)),
        ∀ C, Runs D (elaborate params surface.imprecise) supply
            (Config.initial sp (elabQuery params surface.imprecise querySurface)) C →
          ¬ A ≤ C.answers := by
  refine ⟨not_valueTypesByValue, _, precise_example, fun C runs le => ?_⟩
  rw [elaborate_lessPrecise, query_lessPrecise] at runs
  rcases lessPrecise_answers runs with zero | one
  · rw [zero] at le
    simp at le
  · rw [one, Multiset.singleton_le, Multiset.mem_singleton] at le
    have : ctuple [csym "f", cnum 7] ∈ ({ctuple [csym "f", ctuple [csym "g"]]} : Set MClosed) := by
      rw [← le]
      rfl
    exact answers_differ this

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleImprecision
