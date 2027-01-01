module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Reference
public import Mettapedia.OSLF.MeTTaIL.InterpretedContextualStep

/-!
# Rule and premise labels for an interpreted reduction

A rule interpretation specifies matching and opening, including
higher-order substitution. The ordinary interpreted relation forgets
the rule after taking a step. Here a label can additionally select the
root rule or follow one path of premise steps. Other premises still
have to succeed with the same intermediate bindings.

The selected path is positive evidence. In particular a relation table
lookup and a freshness check cannot supply a nested reduction. An
occurrence in a quantified premise can, provided that every other
occurrence satisfies the premise too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.InterpretedLabels

open Mettapedia.OSLF.MeTTaIL
open Syntax Match InterpretedContextualStep
open ContextualStep (BasePremiseEvaluator)
open ReferenceStep (bindParameter)

variable (I : RuleInterpretation) (B : BasePremiseEvaluator) (L : LanguageDef.Source)
  (fuel : ℕ) (R : Pattern → Pattern → Prop)

/-- One chosen reduction inside a premise. The selected member of a
quantified collection has its own local parameter binding. -/
inductive Selected : Bindings → Premise → Bindings → Prop where
  | congruence {bs more final src dst t}
      (next : R (applyBindings bs src) t)
      (matched : more ∈ matchPattern dst t)
      (merged : mergeBindings bs more = some final) :
      Selected bs (.congruence src dst) final
  | scopedRoot {bs more final t} {step : ScopedStepPremise}
      (empty : step.binders = [])
      (next : R (applyBindings bs step.source) t)
      (matched : more ∈ matchPattern step.target t)
      (merged : mergeBindings bs more = some final) :
      Selected bs (.scopedStep step) final
  | member {bs : Bindings} {key param body kind items x result}
      (found : bs.lookup key = some (.collection kind items none))
      (checked : ForAllAt I B L fuel bs param body items)
      (inside : x ∈ items) (which : Selected (bindParameter bs param x) body result) :
      Selected bs (.forAll key param body) bs

/-- Only one premise is marked. All the others run as usual. -/
inductive Among : Bindings → List Premise → Bindings → Prop where
  | here {bs p mid ps final} (first : Selected I B L fuel R bs p mid)
      (rest : PremisesAt I B L fuel mid ps final) : Among bs (p :: ps) final
  | later {bs p mid ps final} (first : PremiseAt I B L fuel bs p mid)
      (rest : Among mid ps final) : Among bs (p :: ps) final

def Applies (i : ℕ) (premises : Bindings → List Premise → Bindings → Prop)
    (s t : Pattern) : Prop :=
  ∃ (rule : RewriteRule) (initial final : Bindings),
    L.rewrites[i]? = some rule ∧ initial ∈ I.matchRule L rule s ∧
    premises initial rule.premises final ∧ I.instantiateRule L rule final = t

/-- A context label is placed before testing its base, as in Placed.
A context occurring inside a premise path never names a rule. -/
def Follows : StepLabel → ℕ → Pattern → Pattern → Prop
  | .any, n => StepAt I B L n
  | .rule i, n + 1 => Applies I L i (PremisesAt I B L n)
  | .under i child, n + 1 => Applies I L i (Among I B L n (Follows child n))
  | _, _ => fun _ _ => False

variable {I B L fuel R}

theorem Selected.forget {bs p final} (h : Selected I B L fuel R bs p final)
    (sound : ∀ ⦃s t⦄, R s t → StepAt I B L fuel s t) :
    PremiseAt I B L fuel bs p final := by
  cases h with
  | congruence next matched merged => exact .congruence (sound next) matched merged
  | scopedRoot empty next matched merged => exact .scopedRoot empty (sound next) matched merged
  | member found checked => exact .forAll found checked

theorem Among.forget {bs ps final} (h : Among I B L fuel R bs ps final)
    (sound : ∀ ⦃s t⦄, R s t → StepAt I B L fuel s t) :
    PremisesAt I B L fuel bs ps final := by
  induction h with
  | here first rest => exact .cons (first.forget sound) rest
  | later first _ ih => exact .cons first ih

theorem forget {l fuel s t} (h : Follows I B L l fuel s t) : StepAt I B L fuel s t := by
  induction l generalizing fuel s t with
  | any => exact h
  | context => cases fuel <;> simp [Follows] at h
  | rule i =>
    cases fuel with
    | zero => cases h
    | succ n =>
      obtain ⟨r, _, _, atIndex, found, all, result⟩ := h
      exact .rule (List.mem_of_getElem? atIndex) found all result
  | under i l ih =>
    cases fuel with
    | zero => cases h
    | succ n =>
      obtain ⟨r, _, _, atIndex, found, all, result⟩ := h
      exact .rule (List.mem_of_getElem? atIndex) found (all.forget (fun _ _ => ih)) result

/-- A syntactic necessary condition on a path through arbitrary premises. -/
def canDescend : Premise → Bool
  | .congruence _ _ => true
  | .scopedStep step => step.binders.isEmpty
  | .forAll _ _ p => canDescend p
  | _ => false

def possible (L : LanguageDef.Source) : StepLabel → Bool
  | .any => true
  | .rule i => i < L.rewrites.length
  | .under i l => L.rewrites[i]?.any (fun r => r.premises.any canDescend) && possible L l
  | .context .. => false

/-- One step for each test in the path. Root rules with their own
required child steps can need more. -/
def depth : StepLabel → ℕ
  | .under _ l => depth l + 1
  | _ => 1

theorem Selected.child {bs p final} (h : Selected I B L fuel R bs p final) :
    canDescend p = true ∧ ∃ x y, R x y := by
  induction h with
  | congruence next => exact ⟨rfl, _, _, next⟩
  | scopedRoot empty next => exact ⟨by simp [canDescend, empty], _, _, next⟩
  | member _ _ _ _ ih => exact ih

theorem Among.child {bs ps final} (h : Among I B L fuel R bs ps final) :
    ps.any canDescend = true ∧ ∃ x y, R x y := by
  induction h with
  | here first =>
    exact ⟨List.any_eq_true.mpr ⟨_, List.mem_cons_self .., first.child.1⟩, first.child.2⟩
  | later _ _ ih => exact ⟨by simp [ih.1], ih.2⟩

theorem necessary {l fuel s t} (h : Follows I B L l fuel s t) :
    possible L l = true ∧ depth l ≤ fuel := by
  induction l generalizing fuel s t with
  | any =>
    cases fuel with
    | zero => cases forget h
    | succ => exact ⟨rfl, Nat.succ_pos _⟩
  | context => cases fuel <;> simp [Follows] at h
  | rule i =>
    cases fuel with
    | zero => cases h
    | succ n =>
      obtain ⟨r, _, _, atIndex, _⟩ := h
      exact ⟨by simpa [possible] using (List.getElem?_eq_some_iff.mp atIndex).choose, Nat.succ_pos _⟩
  | under i l ih =>
    cases fuel with
    | zero => cases h
    | succ n =>
      obtain ⟨r, _, _, atIndex, _, marked, _⟩ := h
      obtain ⟨step, x, y, next⟩ := marked.child
      obtain ⟨child, bound⟩ := ih next
      exact ⟨by simp [possible, atIndex, step, child], Nat.succ_le_succ bound⟩

open Engine (RelationEnv)

variable (env : RelationEnv) (I : RuleInterpretation) (B : BasePremiseEvaluator)
  (L : LanguageDef.Source) (equations : EquationReading)

/-- Keep the same equation classes and observations and additionally
expose the paths followed by interpreted reductions. -/
def labelled : NativeStructure Pattern :=
  let reading : LanguageReading := ⟨equations, .interpreted I B⟩
  { referenceStructure env L reading with
    step := fun x l y =>
      IsState x ∧ IsState y ∧ ∃ before after n,
        Placed env L reading l x before ∧ IsState before ∧
        Follows I B L l.base n before after ∧ IsState after ∧
        ObjectEquivalent env L reading after y }

/-- Dropping the selected path never adds a new transition. -/
theorem forget_label {x y : Pattern} {l : StepLabel} (own : l.isContext = false)
    (step : (labelled env I B L equations).step x l y) :
    (referenceStructure env L ⟨equations, .interpreted I B⟩).step x .any y := by
  obtain ⟨source, dest, p, q, n, place, redex, edge, contractum, same⟩ := step
  exact ⟨source, dest, p, q, .base [], (placed_iff own).mp place, redex,
    ⟨rfl, n, forget edge⟩, contractum, same, rfl⟩

/-- All unlabelled transitions survive, in both directions. -/
theorem any_iff {x y} :
    (labelled env I B L equations).step x .any y ↔
      (referenceStructure env L ⟨equations, .interpreted I B⟩).step x .any y := by
  refine ⟨forget_label env I B L equations rfl, ?_⟩
  rintro ⟨source, dest, p, q, _, place, redex, valid, contractum, same, _⟩
  obtain ⟨_, n, edge⟩ := valid
  exact ⟨source, dest, p, q, n, place, redex, edge, contractum, same⟩

/-- A false syntactic path test rules out every witness, independently
of any approximation to the store or search budget. -/
theorem impossible {x y : Pattern} {l : StepLabel} (absent : possible L l.base = false) :
    ¬ (labelled env I B L equations).step x l y := by
  rintro ⟨_, _, _, _, _, _, _, path, _⟩
  exact Bool.false_ne_true (absent.symm.trans (necessary path).1)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.InterpretedLabels
