module

public import Mettapedia.Logic.TierZero.LocalAssumptionHosting
public import Mettapedia.Logic.TierZero.ScopedJudgments
public import Mettapedia.OSLF.MeTTaIL.MatchSpec
public import Mettapedia.OSLF.Framework.PredFiniteSufficient

/-!
# Adequacy of the installed agenda program for scoped implication and conjunction

`LocalAssumptionSearch.module` is installed on Transform by the uniform compiler
(`LocalAssumptionHosting.installed`). This file proves, for every context and every proposition of
the module's language, that the compiled run started on that single goal reaches the row of `done`
exactly when the goal is derivable in an independent natural-deduction judgment `Seq`.

* **Judgment** (`Seq`). Propositions are built from the module's two atoms `p` and `q` by `⇒` and
  `∧`. A context is a list, most recent assumption first. `Seq Γ φ` has three rules: an assumption
  in `Γ`, implication introduction (the antecedent is assumed for the consequent only), and
  conjunction introduction (both conjuncts in the same context).
* **Machine** (`MStep`). The five authored rules, read on configurations of the Lean model.
  `machine_iff`: the machine started on `Γ ⊢ φ` reaches `finished` iff `Seq Γ φ`.
* **Executable steps** (`mem_reducts_iff`). For every configuration `s`, the executable reducts of
  its encoding are exactly the encodings of the machine successors of `s`. The proof reads each
  authored rule off the loaded presentation (`rules_eq`), uses the matcher's soundness to
  reconstruct the term from the bindings, and its completeness to find bindings for each machine
  step. The nonlinear `Hyp` rule fires exactly when the head assumption is the goal.
* **Every encoding is an object term** (`encConfig_wellSorted`), by replacing the arguments of a
  checked constructor application with arguments of the same sort.
* **Adequacy** (`compiled_run_adequate`): the compiler's clause program on rows, as
  `RunsAsSortedGSLT` states it, moves from the row of `Γ ⊢ φ` to the row of `done` iff `Seq Γ φ`.
* **Tier-zero kernel** (`scoped_iff`, `compiled_run_iff_kernel`). `Seq` is the derivability of a
  `Scoped.Theory` whose rules are the two introductions; so the compiled run reaches `done` iff the
  tier-zero proof-graph checker accepts a graph for `Γ ⊢ φ`.
* **Negative.** `⊢ p` is not derivable (`not_seq_atom`); `⊢ (p ⇒ p) ∧ p` is not
  (`escape_not_derivable`): the left conjunct's assumption does not reach the right conjunct; and
  `q ⊢ p` is not (`other_atom_not_derivable`): `Skip` discards assumptions but creates none. By
  adequacy the compiled run never reaches `done` from any of them (`atom_never_done`,
  `escape_never_done'`, `other_atom_never_done`).
* **Positive.** `⊢ p ⇒ (q ⇒ p)` (`weakening_reaches_done'`) and `q, p ⊢ p ∧ q`
  (`context_reaches_done`), obtained from adequacy rather than by running the machine.

**Boundary.** The statements concern the move relation of the compiler's clause program on rows,
as `RunsAsSortedGSLT` states it; the weak operational correspondence with the Transform step that
the structure also carries is not restated. The atoms are the module's two constants.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.Logic.TierZero.LocalAssumptionAdequacy

open Mettapedia.Logic.TierZero.LocalAssumptionHosting
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (matchPattern_correct)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (matchPattern_applyBindings_complete)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises rewriteAt applyRuleUsing premisesUsing)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.Compilation.Uniform
open CompiledGSLT (RunsAsSortedGSLT)
open DemandTransformation (Moves)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)

/-! ## The independent judgment -/

/-- Propositions over the module's two atoms. -/
inductive Formula
  | p
  | q
  | imp (a b : Formula)
  | conj (a b : Formula)
  deriving DecidableEq, Repr

/-- A goal: a context, most recent assumption first, and a proposition. -/
abbrev Goal := List Formula × Formula

/-- Natural deduction with premise-local contexts. -/
inductive Seq : List Formula → Formula → Prop
  | hyp {Γ : List Formula} {φ : Formula} : φ ∈ Γ → Seq Γ φ
  | impI {Γ : List Formula} {a b : Formula} : Seq (a :: Γ) b → Seq Γ (.imp a b)
  | conjI {Γ : List Formula} {a b : Formula} : Seq Γ a → Seq Γ b → Seq Γ (.conj a b)

theorem Seq.weaken {Γ : List Formula} {φ : Formula} (derived : Seq Γ φ) :
    ∀ {Δ : List Formula}, (∀ x ∈ Γ, x ∈ Δ) → Seq Δ φ := by
  induction derived with
  | hyp member => exact fun included => .hyp (included _ member)
  | impI _ ih =>
      intro Δ included
      exact .impI (ih fun x member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (included x member))
  | conjI _ _ ihA ihB => exact fun included => .conjI (ihA included) (ihB included)

/-! ## The machine the module describes -/

inductive Config
  | running (goals : List Goal)
  | finished

/-- The five authored rules on configurations. -/
inductive MStep : Config → Config → Prop
  | impIntro {Γ : List Formula} {a b : Formula} {rest : List Goal} :
      MStep (.running ((Γ, .imp a b) :: rest)) (.running ((a :: Γ, b) :: rest))
  | andSplit {Γ : List Formula} {a b : Formula} {rest : List Goal} :
      MStep (.running ((Γ, .conj a b) :: rest)) (.running ((Γ, a) :: (Γ, b) :: rest))
  | hyp {Γ : List Formula} {a : Formula} {rest : List Goal} :
      MStep (.running ((a :: Γ, a) :: rest)) (.running rest)
  | skip {Γ : List Formula} {a b : Formula} {rest : List Goal} :
      MStep (.running ((b :: Γ, a) :: rest)) (.running ((Γ, a) :: rest))
  | finish : MStep (.running []) .finished

/-- Every goal of the agenda is derivable. -/
def Good : Config → Prop
  | .running goals => ∀ goal ∈ goals, Seq goal.1 goal.2
  | .finished => True

theorem good_of_step {s s' : Config} (step : MStep s s') (good : Good s') : Good s := by
  cases step with
  | impIntro =>
      intro goal member
      rcases List.mem_cons.mp member with rfl | member
      · exact .impI (good _ List.mem_cons_self)
      · exact good goal (List.mem_cons_of_mem _ member)
  | andSplit =>
      intro goal member
      rcases List.mem_cons.mp member with rfl | member
      · exact .conjI (good _ List.mem_cons_self)
          (good _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact good goal (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
  | hyp =>
      intro goal member
      rcases List.mem_cons.mp member with rfl | member
      · exact .hyp List.mem_cons_self
      · exact good goal member
  | skip =>
      intro goal member
      rcases List.mem_cons.mp member with rfl | member
      · exact (good _ List.mem_cons_self).weaken fun x inside => List.mem_cons_of_mem _ inside
      · exact good goal (List.mem_cons_of_mem _ member)
  | finish => intro goal member; cases member

theorem good_of_reaches {s : Config} (reached : Relation.ReflTransGen MStep s .finished) : Good s := by
  induction reached using Relation.ReflTransGen.head_induction_on with
  | refl => trivial
  | head step _ ih => exact good_of_step step ih

theorem reaches_of_mem {Γ : List Formula} {φ : Formula} {rest : List Goal} (member : φ ∈ Γ) :
    Relation.ReflTransGen MStep (.running ((Γ, φ) :: rest)) (.running rest) := by
  induction Γ with
  | nil => cases member
  | cons b Γ ih =>
      by_cases same : b = φ
      · subst same
        exact .single .hyp
      · have later : φ ∈ Γ := by
          rcases List.mem_cons.mp member with head | later
          · exact absurd head.symm same
          · exact later
        exact .head .skip (ih later)

theorem reaches_of_seq {Γ : List Formula} {φ : Formula} (derived : Seq Γ φ) :
    ∀ rest : List Goal, Relation.ReflTransGen MStep (.running ((Γ, φ) :: rest)) (.running rest) := by
  induction derived with
  | hyp member => exact fun _ => reaches_of_mem member
  | impI _ ih => exact fun rest => .head .impIntro (ih rest)
  | conjI _ _ ihA ihB => exact fun rest => .head .andSplit ((ihA _).trans (ihB rest))

/-- **Machine adequacy.** -/
theorem machine_iff (Γ : List Formula) (φ : Formula) :
    Relation.ReflTransGen MStep (.running [(Γ, φ)]) .finished ↔ Seq Γ φ := by
  constructor
  · intro reached
    exact good_of_reaches reached _ List.mem_cons_self
  · intro derived
    exact (reaches_of_seq derived []).tail .finish

/-! ## Encoding configurations as terms of the module -/

def encForm : Formula → Pattern
  | .p => pAtom
  | .q => qAtom
  | .imp a b => imp (encForm a) (encForm b)
  | .conj a b => conj (encForm a) (encForm b)

def encCtx : List Formula → Pattern
  | [] => emptyCtx
  | a :: Γ => assume (encForm a) (encCtx Γ)

def encGoal (goal : Goal) : Pattern := prove (encCtx goal.1) (encForm goal.2)

def encAgenda : List Goal → Pattern
  | [] => agendaEnd
  | goal :: rest => agenda (encGoal goal) (encAgenda rest)

def encConfig : Config → Pattern
  | .running goals => LocalAssumptionHosting.run (encAgenda goals)
  | .finished => done

theorem encConfig_start (a : Pattern) (φ : Formula) (same : encForm φ = a) :
    encConfig (.running [([], φ)]) = start a := by
  simp [encConfig, encAgenda, encGoal, encCtx, start, same]

theorem encForm_injective : Function.Injective encForm := by
  intro φ
  induction φ with
  | p => intro ψ same; cases ψ <;> simp_all [encForm, pAtom, qAtom, imp, conj]
  | q => intro ψ same; cases ψ <;> simp_all [encForm, pAtom, qAtom, imp, conj]
  | imp a b ihA ihB =>
      intro ψ same
      cases ψ <;> simp only [encForm, pAtom, qAtom, imp, conj, Pattern.apply.injEq, List.cons.injEq,
        and_true, true_and, reduceCtorEq, String.reduceEq, false_and, and_false,
        Formula.imp.injEq] at same ⊢
      exact ⟨ihA same.1, ihB same.2⟩
  | conj a b ihA ihB =>
      intro ψ same
      cases ψ <;> simp only [encForm, pAtom, qAtom, imp, conj, Pattern.apply.injEq, List.cons.injEq,
        and_true, true_and, reduceCtorEq, String.reduceEq, false_and, and_false,
        Formula.conj.injEq] at same ⊢
      exact ⟨ihA same.1, ihB same.2⟩

/-! ## The authored rules, read from the loaded presentation -/

def v (name : String) : Pattern := .fvar name

/-- The module's `run` (the name `run` alone is the tier-zero kernel's). -/
local notation "runState" => LocalAssumptionHosting.run

def impLeft : Pattern := runState (agenda (prove (v "g") (imp (v "a") (v "b"))) (v "rest"))
def impRight : Pattern := runState (agenda (prove (assume (v "a") (v "g")) (v "b")) (v "rest"))
def andLeft : Pattern := runState (agenda (prove (v "g") (conj (v "a") (v "b"))) (v "rest"))
def andRight : Pattern :=
  runState (agenda (prove (v "g") (v "a")) (agenda (prove (v "g") (v "b")) (v "rest")))
def hypLeft : Pattern := runState (agenda (prove (assume (v "a") (v "g")) (v "a")) (v "rest"))
def hypRight : Pattern := runState (v "rest")
def skipLeft : Pattern := runState (agenda (prove (assume (v "b") (v "g")) (v "a")) (v "rest"))
def skipRight : Pattern := runState (agenda (prove (v "g") (v "a")) (v "rest"))
def finishLeft : Pattern := runState agendaEnd
def finishRight : Pattern := done

/-- The left and right sides of the five rules, in authored order. -/
def ruleShapes : List (Pattern × Pattern) :=
  [(impLeft, impRight), (andLeft, andRight), (hypLeft, hypRight), (skipLeft, skipRight),
   (finishLeft, finishRight)]

/-- **The rules are the authored ones.** -/
theorem rules_eq : language.rewrites.map (fun rule => (rule.left, rule.right)) = ruleShapes := by
  decide +kernel

theorem rules_plain :
    language.rewrites.all (fun rule => rule.premises.isEmpty && binderFree rule.right) = true := by
  decide +kernel

private theorem mem_applyRule_iff {rule : RewriteRule} (noPremises : rule.premises = [])
    (plain : binderFree rule.right = true) {term t : Pattern} :
    t ∈ applyRuleUsing (engineBasePremises RelationEnv.empty) language
        (rewriteAt (engineBasePremises RelationEnv.empty) language 0) rule term ↔
      ∃ bs ∈ matchPattern rule.left term, t = applyBindings bs rule.right := by
  simp only [applyRuleUsing, noPremises, premisesUsing, List.map_cons, List.map_nil, List.mem_flatMap,
    List.mem_singleton, Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule_eq_syntactic,
    Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_syntactic,
    applyRuleBindings, applyBindingsScoped_zero_of_binderFree _ _ _ plain]

/-- **The executable reducts of a term**, one authored rule at a time. -/
theorem mem_reducts_iff_shapes {term t : Pattern} :
    t ∈ rewriteAt (engineBasePremises RelationEnv.empty) language 1 term ↔
      ∃ shape ∈ ruleShapes, ∃ bs ∈ matchPattern shape.1 term, t = applyBindings bs shape.2 := by
  have facts : ∀ rule ∈ language.rewrites, rule.premises = [] ∧ binderFree rule.right = true := by
    intro rule member
    have := List.all_eq_true.mp rules_plain rule member
    simp only [Bool.and_eq_true, List.isEmpty_iff] at this
    exact this
  show t ∈ language.rewrites.flatMap (fun rule =>
      applyRuleUsing (engineBasePremises RelationEnv.empty) language
        (rewriteAt (engineBasePremises RelationEnv.empty) language 0) rule term) ↔ _
  rw [List.mem_flatMap, ← rules_eq]
  constructor
  · rintro ⟨rule, member, listed⟩
    obtain ⟨noPremises, plain⟩ := facts rule member
    obtain ⟨bs, matched, rfl⟩ := (mem_applyRule_iff noPremises plain).mp listed
    exact ⟨(rule.left, rule.right), List.mem_map.mpr ⟨rule, member, rfl⟩, bs, matched, rfl⟩
  · rintro ⟨shape, inside, bs, matched, rfl⟩
    obtain ⟨rule, member, rfl⟩ := List.mem_map.mp inside
    obtain ⟨noPremises, plain⟩ := facts rule member
    exact ⟨rule, member, (mem_applyRule_iff noPremises plain).mpr ⟨bs, matched, rfl⟩⟩

/-! ## Reading machine steps back from bindings -/

private theorem applyBindings_apply' (bs : Bindings) (c : String) (args : List Pattern) :
    applyBindings bs (.apply c args) = .apply c (args.map (applyBindings bs)) := by
  rw [applyBindings]

private theorem applyBindings_fvar' (bs : Bindings) (x : String) :
    applyBindings bs (.fvar x) = ((bs.find? (·.1 == x)).map Prod.snd).getD (.fvar x) := by
  rw [applyBindings]; cases bs.find? (·.1 == x) <;> rfl

/-- The machine step of each authored rule, as a partial function. -/
def fireImp : Config → Option Config
  | .running ((Γ, .imp a b) :: rest) => some (.running ((a :: Γ, b) :: rest))
  | _ => none

def fireAnd : Config → Option Config
  | .running ((Γ, .conj a b) :: rest) => some (.running ((Γ, a) :: (Γ, b) :: rest))
  | _ => none

def fireHyp : Config → Option Config
  | .running ((b :: _, a) :: rest) => if b = a then some (.running rest) else none
  | _ => none

def fireSkip : Config → Option Config
  | .running ((_ :: Γ, a) :: rest) => some (.running ((Γ, a) :: rest))
  | _ => none

def fireFinish : Config → Option Config
  | .running [] => some .finished
  | _ => none

/-- Each rule's sides with its machine step. -/
def ruleTable : List ((Pattern × Pattern) × (Config → Option Config)) :=
  [((impLeft, impRight), fireImp), ((andLeft, andRight), fireAnd), ((hypLeft, hypRight), fireHyp),
   ((skipLeft, skipRight), fireSkip), ((finishLeft, finishRight), fireFinish)]

theorem ruleTable_shapes : ruleTable.map Prod.fst = ruleShapes := rfl

theorem mstep_iff_fire {s s' : Config} :
    MStep s s' ↔ ∃ entry ∈ ruleTable, entry.2 s = some s' := by
  constructor
  · intro step
    cases step <;> simp [ruleTable, fireImp, fireAnd, fireHyp, fireSkip, fireFinish]
  · rintro ⟨entry, member, fired⟩
    simp only [ruleTable, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;>
      rcases s with ((_ | ⟨⟨_ | ⟨b, Γ⟩, φ⟩, rest⟩) | _) <;>
      (try cases φ) <;>
      simp [fireImp, fireAnd, fireHyp, fireSkip, fireFinish] at fired
    all_goals first
      | (subst fired; constructor)
      | (obtain ⟨rfl, rfl⟩ := fired; constructor)

local macro "unfold_enc" : tactic =>
  `(tactic| simp only [encConfig, encAgenda, encGoal, encCtx, encForm, LocalAssumptionHosting.run,
    LocalAssumptionHosting.agenda, LocalAssumptionHosting.agendaEnd, LocalAssumptionHosting.prove,
    LocalAssumptionHosting.assume, LocalAssumptionHosting.emptyCtx, LocalAssumptionHosting.imp,
    LocalAssumptionHosting.conj, LocalAssumptionHosting.pAtom, LocalAssumptionHosting.qAtom,
    LocalAssumptionHosting.done, impLeft, impRight, andLeft, andRight, hypLeft, hypRight, skipLeft,
    skipRight, finishLeft, finishRight, v, applyBindings_apply', List.map_cons, List.map_nil,
    Pattern.apply.injEq, List.cons.injEq, and_true, true_and, reduceCtorEq, String.reduceEq,
    false_and, and_false] at *)

theorem readback_imp {bs : Bindings} {s : Config} (reconstructs : applyBindings bs impLeft = encConfig s) :
    ∃ s', fireImp s = some s' ∧ applyBindings bs impRight = encConfig s' := by
  rcases s with ((_ | ⟨⟨Γ, φ⟩, rest⟩) | _) <;> (try cases φ) <;> unfold_enc
  refine ⟨_, rfl, ?_⟩
  unfold_enc
  simp [reconstructs]

theorem readback_and {bs : Bindings} {s : Config} (reconstructs : applyBindings bs andLeft = encConfig s) :
    ∃ s', fireAnd s = some s' ∧ applyBindings bs andRight = encConfig s' := by
  rcases s with ((_ | ⟨⟨Γ, φ⟩, rest⟩) | _) <;> (try cases φ) <;> unfold_enc
  refine ⟨_, rfl, ?_⟩
  unfold_enc
  simp [reconstructs]

theorem readback_hyp {bs : Bindings} {s : Config} (reconstructs : applyBindings bs hypLeft = encConfig s) :
    ∃ s', fireHyp s = some s' ∧ applyBindings bs hypRight = encConfig s' := by
  rcases s with ((_ | ⟨⟨_ | ⟨b, Γ⟩, φ⟩, rest⟩) | _) <;> unfold_enc
  have same : b = φ := encForm_injective (reconstructs.1.1.1.symm.trans reconstructs.1.2)
  subst same
  refine ⟨.running rest, by simp [fireHyp], ?_⟩
  unfold_enc
  simp [reconstructs]

theorem readback_skip {bs : Bindings} {s : Config} (reconstructs : applyBindings bs skipLeft = encConfig s) :
    ∃ s', fireSkip s = some s' ∧ applyBindings bs skipRight = encConfig s' := by
  rcases s with ((_ | ⟨⟨_ | ⟨b, Γ⟩, φ⟩, rest⟩) | _) <;> unfold_enc
  refine ⟨_, rfl, ?_⟩
  unfold_enc
  simp [reconstructs]

theorem readback_finish {bs : Bindings} {s : Config}
    (reconstructs : applyBindings bs finishLeft = encConfig s) :
    ∃ s', fireFinish s = some s' ∧ applyBindings bs finishRight = encConfig s' := by
  rcases s with ((_ | ⟨⟨Γ, φ⟩, rest⟩) | _) <;> unfold_enc
  exact ⟨_, rfl, rfl⟩

theorem matchable_imp {s s' : Config} (fired : fireImp s = some s') :
    ∃ bs, applyBindings bs impLeft = encConfig s := by
  rcases s with ((_ | ⟨⟨Γ, _ | _ | ⟨a, b⟩ | ⟨a, b⟩⟩, rest⟩) | _) <;> simp [fireImp] at fired
  refine ⟨[("g", encCtx Γ), ("a", encForm a), ("b", encForm b), ("rest", encAgenda rest)], ?_⟩
  unfold_enc
  simp [applyBindings_fvar']

theorem matchable_and {s s' : Config} (fired : fireAnd s = some s') :
    ∃ bs, applyBindings bs andLeft = encConfig s := by
  rcases s with ((_ | ⟨⟨Γ, _ | _ | ⟨a, b⟩ | ⟨a, b⟩⟩, rest⟩) | _) <;> simp [fireAnd] at fired
  refine ⟨[("g", encCtx Γ), ("a", encForm a), ("b", encForm b), ("rest", encAgenda rest)], ?_⟩
  unfold_enc
  simp [applyBindings_fvar']

theorem matchable_hyp {s s' : Config} (fired : fireHyp s = some s') :
    ∃ bs, applyBindings bs hypLeft = encConfig s := by
  rcases s with ((_ | ⟨⟨_ | ⟨b, Γ⟩, φ⟩, rest⟩) | _) <;> simp [fireHyp] at fired
  obtain ⟨rfl, -⟩ := fired
  refine ⟨[("a", encForm b), ("g", encCtx Γ), ("rest", encAgenda rest)], ?_⟩
  unfold_enc
  simp [applyBindings_fvar']

theorem matchable_skip {s s' : Config} (fired : fireSkip s = some s') :
    ∃ bs, applyBindings bs skipLeft = encConfig s := by
  rcases s with ((_ | ⟨⟨_ | ⟨b, Γ⟩, φ⟩, rest⟩) | _) <;> simp [fireSkip] at fired
  refine ⟨[("b", encForm b), ("g", encCtx Γ), ("a", encForm φ), ("rest", encAgenda rest)], ?_⟩
  unfold_enc
  simp [applyBindings_fvar']

theorem matchable_finish {s s' : Config} (fired : fireFinish s = some s') :
    ∃ bs, applyBindings bs finishLeft = encConfig s := by
  rcases s with ((_ | ⟨⟨Γ, φ⟩, rest⟩) | _) <;> simp [fireFinish] at fired
  refine ⟨[], ?_⟩
  unfold_enc

/-- Each entry of the table: its left side matches exactly where its machine step fires, and its
right side is then the encoding of the successor. -/
theorem entry_spec : ∀ entry ∈ ruleTable,
    isMatchCorrectAux entry.1.1 = true ∧
    (∀ bs s, applyBindings bs entry.1.1 = encConfig s →
      ∃ s', entry.2 s = some s' ∧ applyBindings bs entry.1.2 = encConfig s') ∧
    (∀ s s', entry.2 s = some s' → ∃ bs, applyBindings bs entry.1.1 = encConfig s) := by
  intro entry member
  simp only [ruleTable, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, fun _ _ h => readback_imp h, fun _ _ h => matchable_imp h⟩
  · exact ⟨by decide +kernel, fun _ _ h => readback_and h, fun _ _ h => matchable_and h⟩
  · exact ⟨by decide +kernel, fun _ _ h => readback_hyp h, fun _ _ h => matchable_hyp h⟩
  · exact ⟨by decide +kernel, fun _ _ h => readback_skip h, fun _ _ h => matchable_skip h⟩
  · exact ⟨by decide +kernel, fun _ _ h => readback_finish h, fun _ _ h => matchable_finish h⟩

/-- **The executable reducts of an encoded configuration are the encodings of its machine
successors.** -/
theorem mem_reducts_iff {s : Config} {t : Pattern} :
    t ∈ rewriteAt (engineBasePremises RelationEnv.empty) language 1 (encConfig s) ↔
      ∃ s', MStep s s' ∧ t = encConfig s' := by
  rw [mem_reducts_iff_shapes, ← ruleTable_shapes]
  constructor
  · rintro ⟨shape, inside, bs, matched, rfl⟩
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    obtain ⟨correct, readback, -⟩ := entry_spec entry member
    obtain ⟨s', fired, result⟩ := readback bs s (matchPattern_correct matched correct)
    exact ⟨s', mstep_iff_fire.mpr ⟨entry, member, fired⟩, result⟩
  · rintro ⟨s', step, rfl⟩
    obtain ⟨entry, member, fired⟩ := mstep_iff_fire.mp step
    obtain ⟨correct, readback, matchable⟩ := entry_spec entry member
    obtain ⟨bs, reconstructs⟩ := matchable s s' fired
    obtain ⟨bs', matched, -⟩ := matchPattern_applyBindings_complete (bs := bs) correct
    rw [reconstructs] at matched
    obtain ⟨s'', fired', result⟩ := readback bs' s (matchPattern_correct matched correct)
    rw [fired, Option.some.injEq] at fired'
    subst fired'
    exact ⟨entry.1, List.mem_map.mpr ⟨entry, member, rfl⟩, bs', matched, result.symm⟩

/-! ## Every encoding is an object term -/

private abbrev Typed (x : Pattern) (type : TypeExpr) : Prop :=
  HasType language FreeTypeContext.empty [] x type

/-- `a'` may stand wherever `a` stood as a constructor argument. -/
private def Replaces (a a' : Pattern) : Prop :=
  (∀ type, Typed a type → Typed a' type) ∧
    ∀ parameter, MatchesParameterRepresentation parameter a → MatchesParameterRepresentation parameter a'

private theorem arguments_replace :
    ∀ {args args' : List Pattern} {parameters : List TermParam}, List.Forall₂ Replaces args args' →
      ArgumentsHaveTypes language FreeTypeContext.empty [] args parameters →
        ArgumentsHaveTypes language FreeTypeContext.empty [] args' parameters
  | _, _, _, .nil, typed => typed
  | _, _, _, .cons replaced rest, typed => by
      cases typed with
      | cons represented parameterTyped argumentTyped others =>
          exact .cons (replaced.2 _ represented) parameterTyped (replaced.1 _ argumentTyped)
            (arguments_replace rest others)

private theorem hasType_replace {c : String} {args args' : List Pattern} {type : TypeExpr}
    (typed : Typed (.apply c args) type) (replaced : List.Forall₂ Replaces args args') :
    Typed (.apply c args') type := by
  cases typed with
  | constructor member notBare argumentsTyped =>
      exact .constructor member notBare (arguments_replace replaced argumentsTyped)

private theorem replaces_of {u x : Pattern} {type : TypeExpr}
    (uChecked : checkOpenPatternWellSorted language FreeTypeContext.empty [] type u = true)
    (uApply : ∃ c us, u = .apply c us) (xApply : ∃ d xs, x = .apply d xs) (xTyped : Typed x type) :
    Replaces u x := by
  have uTyped : Typed u type := (checkOpenPatternWellSorted_sound uChecked).1
  obtain ⟨c, us, rfl⟩ := uApply
  obtain ⟨d, xs, rfl⟩ := xApply
  refine ⟨fun other typed => ?_, fun parameter represented => ?_⟩
  · rw [← HasType.apply_type_unique_of_validate_eq_nil language_valid uTyped typed]
    exact xTyped
  · cases parameter <;> simp_all [MatchesParameterRepresentation]

private theorem typed_of_check {x : Pattern} {type : TypeExpr}
    (checked : checkOpenPatternWellSorted language FreeTypeContext.empty [] type x = true) :
    Typed x type :=
  (checkOpenPatternWellSorted_sound checked).1

theorem encForm_apply (φ : Formula) : ∃ c xs, encForm φ = .apply c xs := by
  cases φ <;> exact ⟨_, _, rfl⟩

theorem encCtx_apply (Γ : List Formula) : ∃ c xs, encCtx Γ = .apply c xs := by
  cases Γ <;> exact ⟨_, _, rfl⟩

theorem encGoal_apply (goal : Goal) : ∃ c xs, encGoal goal = .apply c xs := ⟨_, _, rfl⟩

theorem encAgenda_apply (goals : List Goal) : ∃ c xs, encAgenda goals = .apply c xs := by
  cases goals <;> exact ⟨_, _, rfl⟩

private theorem encForm_typed : ∀ φ : Formula, Typed (encForm φ) (.base "SaProp")
  | .p => typed_of_check (by decide +kernel)
  | .q => typed_of_check (by decide +kernel)
  | .imp a b => hasType_replace (args := [pAtom, pAtom])
      (typed_of_check (x := LocalAssumptionHosting.imp pAtom pAtom) (by decide +kernel))
      (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encForm_apply a) (encForm_typed a))
        (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encForm_apply b) (encForm_typed b)) .nil))
  | .conj a b => hasType_replace (args := [pAtom, pAtom])
      (typed_of_check (x := LocalAssumptionHosting.conj pAtom pAtom) (by decide +kernel))
      (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encForm_apply a) (encForm_typed a))
        (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encForm_apply b) (encForm_typed b)) .nil))

private theorem encCtx_typed : ∀ Γ : List Formula, Typed (encCtx Γ) (.base "SaCtx")
  | [] => typed_of_check (by decide +kernel)
  | a :: Γ => hasType_replace (args := [pAtom, emptyCtx])
      (typed_of_check (x := LocalAssumptionHosting.assume pAtom emptyCtx) (by decide +kernel))
      (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encForm_apply a) (encForm_typed a))
        (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encCtx_apply Γ) (encCtx_typed Γ)) .nil))

private theorem encGoal_typed (goal : Goal) : Typed (encGoal goal) (.base "SaGoal") :=
  hasType_replace (args := [emptyCtx, pAtom])
    (typed_of_check (x := LocalAssumptionHosting.prove emptyCtx pAtom) (by decide +kernel))
    (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encCtx_apply goal.1) (encCtx_typed goal.1))
      (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encForm_apply goal.2) (encForm_typed goal.2))
        .nil))

private theorem encAgenda_typed : ∀ goals : List Goal, Typed (encAgenda goals) (.base "SaGoals")
  | [] => typed_of_check (by decide +kernel)
  | goal :: rest => hasType_replace (args := [LocalAssumptionHosting.prove emptyCtx pAtom, agendaEnd])
      (typed_of_check (x := agenda (LocalAssumptionHosting.prove emptyCtx pAtom) agendaEnd)
        (by decide +kernel))
      (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encGoal_apply goal) (encGoal_typed goal))
        (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encAgenda_apply rest) (encAgenda_typed rest))
          .nil))

private theorem encConfig_typed : ∀ s : Config, Typed (encConfig s) stateSort
  | .finished => typed_of_check (by decide +kernel)
  | .running goals => hasType_replace (args := [agendaEnd])
      (typed_of_check (x := LocalAssumptionHosting.run agendaEnd) (by decide +kernel))
      (.cons (replaces_of (by decide +kernel) ⟨_, _, rfl⟩ (encAgenda_apply goals) (encAgenda_typed goals))
        .nil)

/-- No binders, no pending substitution, no open collection tail, nothing out of scope. -/
private def Plain (x : Pattern) : Prop :=
  x.hasCanonicalBinderMetadata = true ∧ isObjectPattern x = true ∧ x.isWellScopedAt 0 = true

private theorem plain_list : ∀ {xs : List Pattern}, (∀ x ∈ xs, Plain x) →
    Pattern.hasCanonicalBinderMetadataList xs = true ∧ isObjectPatternList xs = true ∧
      Pattern.isWellScopedListAt 0 xs = true
  | [], _ => by simp [Pattern.hasCanonicalBinderMetadataList, isObjectPatternList,
      Pattern.isWellScopedListAt]
  | x :: xs, plain => by
      obtain ⟨h₁, h₂, h₃⟩ := plain x List.mem_cons_self
      obtain ⟨t₁, t₂, t₃⟩ := plain_list fun y member => plain y (List.mem_cons_of_mem _ member)
      simp [Pattern.hasCanonicalBinderMetadataList, isObjectPatternList, Pattern.isWellScopedListAt,
        h₁, h₂, h₃, t₁, t₂, t₃]

private theorem plain_apply {c : String} {xs : List Pattern} (plain : ∀ x ∈ xs, Plain x) :
    Plain (.apply c xs) := by
  obtain ⟨t₁, t₂, t₃⟩ := plain_list plain
  simp [Plain, Pattern.hasCanonicalBinderMetadata, isObjectPattern, Pattern.isWellScopedAt, t₁, t₂, t₃]

private theorem encForm_plain : ∀ φ : Formula, Plain (encForm φ)
  | .p => plain_apply (by simp)
  | .q => plain_apply (by simp)
  | .imp a b => plain_apply (by simp [encForm_plain a, encForm_plain b])
  | .conj a b => plain_apply (by simp [encForm_plain a, encForm_plain b])

private theorem encCtx_plain : ∀ Γ : List Formula, Plain (encCtx Γ)
  | [] => plain_apply (by simp)
  | a :: Γ => plain_apply (by simp [encForm_plain a, encCtx_plain Γ])

private theorem encAgenda_plain : ∀ goals : List Goal, Plain (encAgenda goals)
  | [] => plain_apply (by simp)
  | goal :: rest =>
      have goalPlain : Plain (encGoal goal) :=
        plain_apply (by simp [encCtx_plain goal.1, encForm_plain goal.2])
      plain_apply (by simp [goalPlain, encAgenda_plain rest])

private theorem encConfig_plain : ∀ s : Config, Plain (encConfig s)
  | .finished => plain_apply (by simp)
  | .running goals => plain_apply (by simp [encAgenda_plain goals])

/-- **Every encoded configuration is an object term of the state sort.** -/
theorem encConfig_wellSorted (s : Config) :
    OpenPatternWellSorted language FreeTypeContext.empty [] stateSort (encConfig s) :=
  ⟨encConfig_typed s, (encConfig_plain s).1, (encConfig_plain s).2.1, (encConfig_plain s).2.2⟩

def configObject (s : Config) : LocalAssumptionHosting.State := ⟨encConfig s, encConfig_wellSorted s⟩

/-! ## Adequacy of the compiled run -/

theorem objectStep_iff {s : Config} {w : LocalAssumptionHosting.State} :
    (objectGSLT (engineBasePremises RelationEnv.empty) language [] stateSort).Step (configObject s) w ↔
      ∃ s', MStep s s' ∧ w = configObject s' := by
  constructor
  · intro step
    obtain ⟨s', moved, same⟩ := mem_reducts_iff.mp (reduct_of_objectStep step)
    exact ⟨s', moved, Subtype.ext same⟩
  · rintro ⟨s', moved, rfl⟩
    exact objectStep_of_reduct (mem_reducts_iff.mpr ⟨s', moved, rfl⟩)

theorem objectReach_iff {s : Config} :
    Relation.ReflTransGen (objectGSLT (engineBasePremises RelationEnv.empty) language [] stateSort).Step
        (configObject s) (configObject .finished) ↔
      Relation.ReflTransGen MStep s .finished := by
  constructor
  · intro path
    have stays : ∀ w, Relation.ReflTransGen
        (objectGSLT (engineBasePremises RelationEnv.empty) language [] stateSort).Step (configObject s) w →
          ∃ m, Relation.ReflTransGen MStep s m ∧ w = configObject m := by
      intro w path
      induction path with
      | refl => exact ⟨s, .refl, rfl⟩
      | tail _ step ih =>
          obtain ⟨m, reached, rfl⟩ := ih
          obtain ⟨m', moved, rfl⟩ := objectStep_iff.mp step
          exact ⟨m', reached.tail moved, rfl⟩
    obtain ⟨m, reached, same⟩ := stays _ path
    cases m with
    | finished => exact reached
    | running goals =>
        have values := congrArg Subtype.val same
        simp [configObject, encConfig, LocalAssumptionHosting.run, LocalAssumptionHosting.done] at values
  · intro reached
    suffices lifted : ∀ m, Relation.ReflTransGen MStep s m → Relation.ReflTransGen
        (objectGSLT (engineBasePremises RelationEnv.empty) language [] stateSort).Step
          (configObject s) (configObject m) from lifted _ reached
    intro m reached
    induction reached with
    | refl => exact .refl
    | tail _ moved ih => exact ih.tail (objectStep_iff.mpr ⟨_, moved, rfl⟩)

/-- **Adequacy.** For every context `Γ` and proposition `φ`, the compiler's clause program moves
from the row of `Γ ⊢ φ` to the row of `done` iff `Seq Γ φ`. -/
theorem compiled_run_adequate (Γ : List Formula) (φ : Formula) :
    ∃ program, clausesOf language [] = .ok program ∧
      (Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
          (placeRow [] stateSort (encConfig (.running [(Γ, φ)]))) (placeRow [] stateSort done) ↔
        Seq Γ φ) := by
  obtain ⟨program, computed, -, compiled⟩ := installed_at_state
  obtain ⟨-, reach, -⟩ := compiled nil_mem_collectionFreeContexts_empty
  refine ⟨program, computed, ?_⟩
  rw [← machine_iff, ← objectReach_iff]
  refine (reach (configObject (.running [(Γ, φ)])) (configObject .finished)).trans ⟨?_, ?_⟩
  · rintro ⟨u, path, related⟩
    obtain rfl := objectEquations_eq related
    exact path
  · intro path
    exact ⟨_, path, Relation.EqvGen.refl _⟩

/-! ## The same judgment as a scoped tier-zero theory -/

/-- The two introduction rules, with their propositions as rule arguments. -/
inductive Intro
  | impI (a b : Formula)
  | conjI (a b : Formula)
  deriving DecidableEq

/-- Implication introduction extends its premise's context by the antecedent; conjunction
introduction keeps the context for both premises. -/
def scopedTheory : Scoped.Theory where
  Decl := Formula
  J := Formula
  Rule := Intro
  lookupLocal Γ i := Γ[i]?
  instanceAt _ rule := match rule with
    | .impI a b => some ([([a], b)], .imp a b)
    | .conjI a b => some ([([], a), ([], b)], .conj a b)

instance : DecidableEq scopedTheory.Decl := inferInstanceAs (DecidableEq Formula)
instance : DecidableEq scopedTheory.J := inferInstanceAs (DecidableEq Formula)

theorem scoped_iff (Γ : List Formula) (φ : Formula) :
    Scoped.Derives scopedTheory [] (Γ, φ) ↔ Seq Γ φ := by
  constructor
  · intro derived
    suffices general : ∀ sequent, Scoped.Derives scopedTheory [] sequent →
        Seq sequent.1 sequent.2 from general _ derived
    intro sequent derived
    induction derived with
    | imported member => cases member
    | localAt found => exact .hyp (List.mem_of_getElem? found)
    | @applyRule Γ rule premises j instantiated _ ih =>
        cases rule with
        | impI a b =>
            simp only [scopedTheory, Option.some.injEq] at instantiated
            obtain ⟨rfl, rfl⟩ := instantiated
            exact .impI (ih _ List.mem_cons_self)
        | conjI a b =>
            simp only [scopedTheory, Option.some.injEq] at instantiated
            obtain ⟨rfl, rfl⟩ := instantiated
            exact .conjI (ih _ List.mem_cons_self) (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro derived
    induction derived with
    | hyp member =>
        obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
        exact .localAt (T := scopedTheory) found
    | @impI Γ a b _ ih =>
        refine .applyRule (T := scopedTheory) (r := Intro.impI a b) (ps := [([a], b)]) rfl ?_
        intro premise member
        rw [List.mem_singleton] at member
        subst member
        exact ih
    | @conjI Γ a b _ _ ihA ihB =>
        refine .applyRule (T := scopedTheory) (r := Intro.conjI a b) (ps := [([], a), ([], b)]) rfl ?_
        intro premise member
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact ihA
        · exact ihB

/-- **The compiled run and the tier-zero kernel agree**: the run reaches `done` from `Γ ⊢ φ` iff
the tier-zero proof-graph checker accepts some graph for the sequent `Γ ⊢ φ`. -/
theorem compiled_run_iff_kernel (Γ : List Formula) (φ : Formula) :
    ∃ program, clausesOf language [] = .ok program ∧
      (Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
          (placeRow [] stateSort (encConfig (.running [(Γ, φ)]))) (placeRow [] stateSort done) ↔
        ∃ (graph : Scoped.Graph scopedTheory) (root : Kid),
          Scoped.checkGraph [] graph root ((Γ, φ) : Scoped.Sequent scopedTheory) = true) := by
  obtain ⟨program, computed, adequate⟩ := compiled_run_adequate Γ φ
  exact ⟨program, computed, adequate.trans ((scoped_iff Γ φ).symm.trans (Scoped.graph_iff [] _).symm)⟩

/-! ## Controls -/

theorem not_seq_atom : ¬ Seq [] .p := by
  intro derived
  cases derived with
  | hyp member => cases member

/-- An assumption made for one conjunct is not available to the other. -/
theorem escape_not_derivable : ¬ Seq [] (.conj (.imp .p .p) .p) := by
  intro derived
  cases derived with
  | hyp member => cases member
  | conjI _ right => exact not_seq_atom right

/-- `Skip` discards assumptions but never creates one. -/
theorem other_atom_not_derivable : ¬ Seq [.q] .p := by
  intro derived
  cases derived with
  | hyp member => simp at member

theorem atom_never_done : ∃ program, clausesOf language [] = .ok program ∧
    ¬ Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
      (placeRow [] stateSort (encConfig (.running [([], .p)]))) (placeRow [] stateSort done) := by
  obtain ⟨program, computed, adequate⟩ := compiled_run_adequate [] .p
  exact ⟨program, computed, fun reached => not_seq_atom (adequate.mp reached)⟩

theorem other_atom_never_done : ∃ program, clausesOf language [] = .ok program ∧
    ¬ Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
      (placeRow [] stateSort (encConfig (.running [([.q], .p)]))) (placeRow [] stateSort done) := by
  obtain ⟨program, computed, adequate⟩ := compiled_run_adequate [.q] .p
  exact ⟨program, computed, fun reached => other_atom_not_derivable (adequate.mp reached)⟩

/-- The negative of `LocalAssumptionHosting`, now a consequence of adequacy. -/
theorem escape_never_done' : ∃ program, clausesOf language [] = .ok program ∧
    ¬ Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
      (placeRow [] stateSort (start escape)) (placeRow [] stateSort done) := by
  obtain ⟨program, computed, adequate⟩ := compiled_run_adequate [] (.conj (.imp .p .p) .p)
  rw [encConfig_start escape _ rfl] at adequate
  exact ⟨program, computed, fun reached => escape_not_derivable (adequate.mp reached)⟩

/-- The positive of `LocalAssumptionHosting`, now a consequence of adequacy. -/
theorem weakening_reaches_done' : ∃ program, clausesOf language [] = .ok program ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
      (placeRow [] stateSort (start weakening)) (placeRow [] stateSort done) := by
  obtain ⟨program, computed, adequate⟩ := compiled_run_adequate [] (.imp .p (.imp .q .p))
  rw [encConfig_start weakening _ rfl] at adequate
  exact ⟨program, computed,
    adequate.mpr (.impI (.impI (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))⟩

/-- A goal in a nonempty context: from `q, p` the run proves `p ∧ q`. -/
theorem context_reaches_done : ∃ program, clausesOf language [] = .ok program ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
      (placeRow [] stateSort (encConfig (.running [([.q, .p], .conj .p .q)])))
      (placeRow [] stateSort done) := by
  obtain ⟨program, computed, adequate⟩ := compiled_run_adequate [.q, .p] (.conj .p .q)
  exact ⟨program, computed, adequate.mpr (.conjI (.hyp (by simp)) (.hyp (by simp)))⟩

end Mettapedia.Logic.TierZero.LocalAssumptionAdequacy
