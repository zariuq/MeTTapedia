module

public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Set.Finite.Basic
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

/-! # The least model of scoped inference

The consequence operator instantiates a rule and interprets its body using
an assumed answer relation. A premise can use a previous reply to choose
its next request. A fresh premise is interpreted cofinally when the
presentation permits fresh names. Its body has no conclusions otherwise.
The least fixed point is exactly the derivable answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

open OmegaCompletePartialOrder

universe u
variable {Request Value Test RuleId : Type u}

abbrev Answers (Request Value : Type u) := Request → Value → Prop

variable (P : Program Request Value Test RuleId)

def Program.scopedBody (body : Body Request Value Test) : Body Request Value Test :=
  if P.opensNames then body else withoutFresh body

theorem Body.holdsIn_mono {tests : Test → Prop} {A B : Answers Request Value} (more : A ≤ B)
    (body : Body Request Value Test) (v : Value) : body.holdsIn tests A v → body.holdsIn tests B v := by
  induction body generalizing v with
  | refuse | yield => exact id
  | check _ _ ih => rintro ⟨guard, tail⟩; exact ⟨guard, ih _ tail⟩
  | invoke req _ ih => rintro ⟨reply, answer, tail⟩; exact ⟨reply, more req reply answer, ih reply _ tail⟩
  | fresh _ _ child rest =>
    rintro ⟨⟨avoid, all⟩, tail⟩
    exact ⟨⟨avoid, fun n outside =>
      let ⟨w, branch⟩ := all n outside
      ⟨w, child n w branch⟩⟩, rest _ tail⟩

def Program.consequence : Answers Request Value →o Answers Request Value where
  toFun answers q v := ∃ r b, P.entry q r b ∧ (P.scopedBody b).holdsIn P.holds answers v
  monotone' := by
    rintro A B more q v ⟨r, b, entry, holds⟩
    exact ⟨r, b, entry, Body.holdsIn_mono more _ _ holds⟩

def Program.leastModel : Answers Request Value := P.consequence.lfp

def Program.derivable : Answers Request Value := fun q v => ∃ trace, Evaluation P (.call q) v trace

@[simp] theorem Program.consequence_leastModel : P.consequence P.leastModel = P.leastModel :=
  P.consequence.map_lfp

theorem Program.leastModel_le {answers : Answers Request Value} (closed : P.consequence answers ≤ answers) :
    P.leastModel ≤ answers := P.consequence.lfp_le closed

private def scopedControl : Control Request Value Test → Control Request Value Test
  | .run body => .run (P.scopedBody body)
  | focus => focus

private theorem evaluation_in_model {answers : Answers Request Value} (closed : P.consequence answers ≤ answers)
    {focus result trace} (eval : Evaluation P focus result trace) :
    (scopedControl P focus).holdsIn P.holds answers result := by
  induction eval with
  | @enter q r b v trace rule _ ih => exact closed q v ⟨r, b, rule, ih⟩
  | check holds _ ih =>
    cases on : P.opensNames <;>
      simpa [scopedControl, Program.scopedBody, on, withoutFresh, Control.holdsIn, Body.holdsIn] using And.intro holds ih
  | @invoke q resume reply v xs ys _ _ first rest =>
    cases on : P.opensNames <;>
      simpa [scopedControl, Program.scopedBody, on, withoutFresh, Control.holdsIn, Body.holdsIn] using
        (show ∃ r, answers q r ∧ (P.scopedBody (resume r)).holdsIn P.holds answers v from ⟨reply, first, rest⟩)
  | @fresh branch rest v trace name avoid values logs on _ _ _ all next =>
    have branches : ∀ x, x ∉ avoid → ∃ w, (branch x).holdsIn P.holds answers w := by
      intro x outside
      exact ⟨values x, by simpa [scopedControl, Program.scopedBody, on, Control.holdsIn] using all x outside⟩
    simpa [scopedControl, Program.scopedBody, on, Control.holdsIn, Body.holdsIn] using
      And.intro (show ∃ support : List Nat, ∀ x, x ∉ support → ∃ w, (branch x).holdsIn P.holds answers w from
        ⟨avoid, branches⟩) next
  | yield v => cases on : P.opensNames <;> simp [scopedControl, Program.scopedBody, on, withoutFresh, Control.holdsIn, Body.holdsIn]
  | returned v => rfl

private theorem body_evaluates {body : Body Request Value Test} {value : Value}
    (h : (P.scopedBody body).holdsIn P.holds P.derivable value) :
    ∃ log, Evaluation P (.run body) value log := by
  by_cases on : P.opensNames = true
  · simp only [Program.scopedBody, on, ite_true] at h
    induction body generalizing value with
    | refuse => cases h
    | yield output => obtain rfl : output = value := h; exact ⟨_, .yield _⟩
    | check _ _ ih =>
      obtain ⟨holds, tail⟩ := h
      obtain ⟨_, later⟩ := ih tail
      exact ⟨_, .check holds later⟩
    | invoke _ _ ih =>
      obtain ⟨reply, ⟨_, first⟩, tail⟩ := h
      obtain ⟨_, later⟩ := ih reply tail
      exact ⟨_, .invoke first later⟩
    | fresh branch rest ihBranch ihRest =>
      obtain ⟨⟨avoid, all⟩, tail⟩ := h
      obtain ⟨_, later⟩ := ihRest tail
      classical
      have each (x : Nat) (outside : x ∉ avoid) :
          ∃ w : Value × List (Event Request Value Test RuleId), Evaluation P (.run (branch x)) w.1 w.2 := by
        obtain ⟨reply, allowed⟩ := all x outside
        obtain ⟨log, evaluation⟩ := ihBranch x allowed
        exact ⟨⟨reply, log⟩, evaluation⟩
      let chosen := fun x => if outside : x ∉ avoid then (each x outside).choose else (value, [])
      have evaluates (x : Nat) (outside : x ∉ avoid) :
          Evaluation P (.run (branch x)) (chosen x).1 (chosen x).2 := by
        simpa [chosen, outside] using (each x outside).choose_spec
      obtain ⟨name, fresh⟩ := Finset.exists_notMem avoid.toFinset
      exact ⟨_, .fresh on (by simpa using fresh) evaluates later⟩
  · exact evaluation_of_withoutFresh P P.derivable (fun _ _ answer => answer) (by simpa [Program.scopedBody, on] using h)

/-- The order-theoretic and derivation meanings of a call agree. -/
theorem Program.leastModel_iff_derivable (request : Request) (value : Value) :
    P.leastModel request value ↔ P.derivable request value := by
  have closed : P.consequence P.derivable ≤ P.derivable := by
    rintro q v ⟨r, b, rule, body⟩
    obtain ⟨_, evaluation⟩ := body_evaluates P body
    exact ⟨_, .enter rule evaluation⟩
  refine ⟨P.leastModel_le closed request value, ?_⟩
  rintro ⟨_, evaluation⟩
  exact evaluation_in_model P P.consequence_leastModel.le evaluation

private theorem Body.withoutFresh_holds_at {tests : Test → Prop}
    {stages : Nat → Answers Request Value} (increasing : Monotone stages)
    (body : Body Request Value Test) {value : Value}
    (held : (withoutFresh body).holdsIn tests (⨆ depth, stages depth) value) :
    ∃ depth, (withoutFresh body).holdsIn tests (stages depth) value := by
  induction body generalizing value with
  | refuse | fresh => simp [withoutFresh, Body.holdsIn] at held
  | yield => exact ⟨0, held⟩
  | check test rest ih =>
    obtain ⟨guard, tail⟩ := held
    obtain ⟨depth, found⟩ := ih tail
    exact ⟨depth, guard, found⟩
  | invoke request resume ih =>
    obtain ⟨reply, found, tail⟩ := held
    obtain ⟨first, answered⟩ : ∃ depth, stages depth request reply := by
      simpa only [iSup_apply, iSup_Prop_eq] using found
    obtain ⟨second, resumed⟩ := ih reply tail
    exact ⟨max first second, reply, increasing (Nat.le_max_left ..) _ _ answered,
      Body.holdsIn_mono (increasing (Nat.le_max_right ..)) _ _ resumed⟩

/-- A call presentation with fresh-name premises disabled has an
ω-continuous consequence operator. Every successful body uses answers from
one common stage of a chain. -/
theorem Program.consequence_continuous_of_no_fresh (closed : P.opensNames = false) :
    ωScottContinuous (P.consequence : Answers Request Value → Answers Request Value) := by
  apply ωScottContinuous.of_map_ωSup_of_orderHom (f := P.consequence)
  intro chain
  have sup_eq (c : OmegaCompletePartialOrder.Chain (Answers Request Value)) :
      OmegaCompletePartialOrder.ωSup c = ⨆ depth, c depth :=
    (OmegaCompletePartialOrder.ωSup_eq_of_isLUB (c := c) isLUB_iSup).symm
  rw [sup_eq chain, sup_eq (chain.map P.consequence)]
  ext request value
  simp only [iSup_apply, iSup_Prop_eq, OmegaCompletePartialOrder.Chain.coe_map,
    Function.comp_apply]
  constructor
  · rintro ⟨rule, body, entered, held⟩
    obtain ⟨depth, found⟩ := Body.withoutFresh_holds_at (stages := fun depth => chain depth) chain.monotone body
      (by simpa only [Program.scopedBody, closed, Bool.false_eq_true, ite_false] using held)
    exact ⟨depth, rule, body, entered,
      by simpa only [Program.scopedBody, closed, Bool.false_eq_true, ite_false] using found⟩
  · rintro ⟨depth, found⟩
    exact P.consequence.monotone (le_iSup (fun depth => chain depth) depth) request value found

/-- These call presentations have no answers beyond their finite rounds. -/
theorem Program.leastModel_eq_iSup_iterate_of_no_fresh (closed : P.opensNames = false) :
    P.leastModel = ⨆ depth, P.consequence^[depth] ⊥ :=
  fixedPoints.lfp_eq_sSup_iterate P.consequence (P.consequence_continuous_of_no_fresh closed)

/- A cofinite premise can need arbitrarily many rounds in its branches.
The call at n joins in round n+1, so no finite round supports the
fresh request, even though it holds at the fixed point. -/
private def cofiniteBody : Option Nat → Body (Option Nat) Unit Empty
  | none => .fresh (fun x => .invoke (some x) (fun _ => .yield ())) (.yield ())
  | some 0 => .yield ()
  | some (n + 1) => .invoke (some n) (fun _ => .yield ())

private def cofiniteProgram : Program (Option Nat) Unit Empty Unit where
  entry q _ body := body = cofiniteBody q
  holds := Empty.elim
  opensNames := true

private theorem cofinite_consequence (answers : Answers (Option Nat) Unit) (q : Option Nat) :
    cofiniteProgram.consequence answers q () ↔
      (cofiniteBody q).holdsIn Empty.elim answers () := by
  change (∃ (_ : Unit) (body : Body (Option Nat) Unit Empty), body = cofiniteBody q ∧
    (cofiniteProgram.scopedBody body).holdsIn cofiniteProgram.holds answers ()) ↔ _
  constructor
  · rintro ⟨_, _, rfl, held⟩
    exact held
  · intro held
    exact ⟨(), _, rfl, held⟩

private theorem some_at_round (depth n : Nat) :
    (cofiniteProgram.consequence^[depth] ⊥) (some n) () ↔ n < depth := by
  induction depth generalizing n with
  | zero => simp
  | succ depth ih =>
    rw [Function.iterate_succ_apply', cofinite_consequence]
    cases n <;> simp [cofiniteBody, Body.holdsIn, ih]

private theorem none_in_least_model : cofiniteProgram.leastModel none () := by
  have someHolds (n : Nat) : cofiniteProgram.leastModel (some n) () := by
    induction n with
    | zero =>
      rw [← cofiniteProgram.consequence_leastModel, cofinite_consequence]
      simp [cofiniteBody, Body.holdsIn]
    | succ n ih =>
      rw [← cofiniteProgram.consequence_leastModel, cofinite_consequence]
      exact ⟨(), ih, rfl⟩
  rw [← cofiniteProgram.consequence_leastModel, cofinite_consequence]
  exact ⟨⟨[], fun n _ => ⟨(), (), someHolds n, rfl⟩⟩, rfl⟩

private theorem none_at_no_round (depth : Nat) :
    ¬ (cofiniteProgram.consequence^[depth] ⊥) none () := by
  cases depth with
  | zero => simp
  | succ depth =>
    rw [Function.iterate_succ_apply', cofinite_consequence]
    rintro ⟨⟨avoid, all⟩, _⟩
    obtain ⟨n, fresh⟩ := Finset.exists_notMem (avoid.toFinset ∪ Finset.range depth)
    have outside : n ∉ avoid := by
      intro taken
      exact fresh (Finset.mem_union.mpr (Or.inl (by simpa using taken)))
    obtain ⟨⟨⟩, ⟨⟨⟩, reached, _⟩⟩ := all n outside
    exact fresh (Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr
      ((some_at_round depth n).mp reached))))

private theorem cofinite_fresh_requires_more_than_finite_rounds :
    cofiniteProgram.leastModel none () ∧
      ¬ (⨆ depth : Nat, cofiniteProgram.consequence^[depth] ⊥) none () :=
  ⟨none_in_least_model, by
    simpa only [iSup_apply, iSup_Prop_eq, not_exists] using none_at_no_round⟩

private def freshGate (allowed : Bool) : Program Unit Bool Unit Unit where
  entry _ _ body := body = .fresh (fun _ => .yield false) (.yield true)
  holds := fun _ => True
  opensNames := allowed

example : (freshGate true).leastModel () true := by
  apply ((freshGate true).leastModel_iff_derivable () true).mpr
  exact ⟨_, .enter (r := ()) rfl
    (.fresh (name := 0) (avoid := []) (values := fun _ => false)
      (logs := fun _ => [.yield false]) rfl (by simp) (fun _ _ => .yield false) (.yield true))⟩

example : ¬ (freshGate false).leastModel () true := by
  intro answer
  obtain ⟨_, evaluation⟩ := ((freshGate false).leastModel_iff_derivable () true).mp answer
  cases evaluation with
  | enter rule body =>
    unfold freshGate at rule
    rw [rule] at body
    cases body with
    | fresh allowed => cases allowed

section LocalTransfer

universe v w
variable {A V T I : Type v} {B W U J : Type w}
  (P : Program A V T I) (Q : Program B W U J) (R : A → V → B → W → Prop)

/-- Each source rule is admissible in every closed target interpretation
when its recursive calls are read through `R`. -/
def LocalTransfer : Prop :=
  ∀ (D : Answers B W), Q.consequence D ≤ D →
    ∀ x a i b, P.entry x i b →
      (P.scopedBody b).holdsIn P.holds (fun y c => ∀ z d, R y c z d → D z d) a →
      ∀ y c, R x a y c → D y c

theorem transfer_least (s : LocalTransfer P Q R) {x a y c} (r : R x a y c) :
    P.leastModel x a → Q.leastModel y c := by
  let M : Answers A V := fun t w => ∀ z d, R t w z d → Q.leastModel z d
  have closed : P.consequence M ≤ M := by
    rintro t w ⟨i, b, e, h⟩
    exact s _ Q.consequence_leastModel.le t w i b e h
  exact fun h => P.leastModel_le closed x a h y c r

theorem transfer_iff (s : LocalTransfer P Q R)
    (t : LocalTransfer Q P (fun y c x a => R x a y c)) {x a y c} (r : R x a y c) :
    P.leastModel x a ↔ Q.leastModel y c :=
  ⟨transfer_least P Q R s r, transfer_least Q P _ t r⟩

/-! ### Negative control: an extra target fact breaks unrestricted reflection

Forward `LocalTransfer` alone does not imply backward reflection: adding a single
target-only fact for an existing predicate preserves forward transfer on every request
while invalidating backward transfer and least-model equivalence. -/

def baseFactProgram : Program Bool Unit Empty Unit where
  entry q _ b := q = false ∧ b = .yield ()
  holds := Empty.elim
  opensNames := false

def extraFactProgram : Program Bool Unit Empty Unit where
  entry _ _ b := b = .yield ()
  holds := Empty.elim
  opensNames := false

/-- Forward `LocalTransfer` holds from `baseFactProgram` to `extraFactProgram`, yet
`extraFactProgram` derives `true` while `baseFactProgram` does not, so backward
`LocalTransfer` is strictly necessary for `transfer_iff`. -/
theorem extra_target_fact_breaks_reflection :
    LocalTransfer baseFactProgram extraFactProgram (fun x a y c => x = y ∧ a = c) ∧
    ¬ LocalTransfer extraFactProgram baseFactProgram (fun y c x a => x = y ∧ a = c) ∧
    ¬ (baseFactProgram.leastModel true () ↔ extraFactProgram.leastModel true ()) := by
  have hFwd : LocalTransfer baseFactProgram extraFactProgram (fun x a y c => x = y ∧ a = c) := by
    intro D hClosed x a i b hEntry hBody y c ⟨hxy, hac⟩
    subst hxy; subst hac
    rcases hEntry with ⟨rfl, rfl⟩
    exact hClosed false a ⟨(), .yield (), rfl, hBody⟩
  have hBaseTrue : ¬ baseFactProgram.leastModel true () := by
    intro h
    exact baseFactProgram.leastModel_le (answers := fun q _ => q = false)
      (by rintro q ⟨⟩ ⟨_, _, ⟨hq, _⟩, _⟩; exact hq) true () h |> Bool.noConfusion
  have hExtraTrue : extraFactProgram.leastModel true () := by
    rw [← extraFactProgram.consequence_leastModel]
    exact ⟨(), .yield (), rfl, rfl⟩
  have hNotIff : ¬ (baseFactProgram.leastModel true () ↔ extraFactProgram.leastModel true ()) :=
    fun h => hBaseTrue (h.mpr hExtraTrue)
  have hNotBwd : ¬ LocalTransfer extraFactProgram baseFactProgram (fun y c x a => x = y ∧ a = c) :=
    fun hBwd => hBaseTrue (transfer_least extraFactProgram baseFactProgram _ hBwd ⟨rfl, rfl⟩ hExtraTrue)
  exact ⟨hFwd, hNotBwd, hNotIff⟩

end LocalTransfer

#print axioms transfer_least
#print axioms transfer_iff
#print axioms extra_target_fact_breaks_reflection

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
