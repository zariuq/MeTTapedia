module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.InterpretedLabels
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.LabelReduction
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RhoPresentations
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalStepperCompleteness

/-!
# Rule paths in ρ modulo its declared parallel algebra

Every communication of an admitted process has a representative firing
COMM at the root. A singleton parallel presentation then realizes a
ParCong around that firing, as many times as a finite path asks for.
The resulting source and target stay in their respective classes.

The theorem uses the declared singleton equation. A presentation
distinguishing a process and its singleton can observe different paths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Rho.Labels

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec InterpretedContextualStep
open Engine (RelationEnv)
open ReflectiveSubstitution (applyBindingsForRuleUsing)
open ReflectiveCanonicalSpec (matchPatternForRuleUsing_iff_matchRel_of_no_presentation)
open Mettapedia.GSLT.LanguageDef.ReflectionExtension (rhoReflectionProfile)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize canonicalize_parallel_singleton)
open CanonicalStepperCompleteness (canonicalStep_complete_of_rhoStep rhoStepAt_one_inv)
open DerivedContextualStep (RhoStepAt rhoRuleInterpretation rhoBasePremises
  rhoParCong_no_matchingPresentation rhoParCong_no_substitutionPresentation)
open InterpretedLabels

abbrev Path := Follows rhoRuleInterpretation rhoBasePremises rhoCalc

abbrev structureOf (env : RelationEnv) :=
  labelled env rhoRuleInterpretation rhoBasePremises rhoCalc reading.equations

/-- An empty remainder is just one of the possible uses of ParCong. -/
theorem parallel {s t l n} (child : Path l n s t) (rest : List Pattern) :
    Path (.under 1 l) (n+1) (.collection .hashBag (s :: rest) none)
      (.collection .hashBag (t :: rest) none) := by
  refine ⟨rhoParCongRewrite, [("rest", .collection .hashBag rest none), ("S", s)],
    [("T", t), ("rest", .collection .hashBag rest none), ("S", s)], rfl, ?_, ?_, ?_⟩
  · rw [RuleInterpretation.reflection_matchRule,
      matchPatternForRuleUsing_iff_matchRel_of_no_presentation rhoParCong_no_matchingPresentation]
    exact .collection (by decide) (.cons 0 (by simp) .fvar .nilRest rfl)
  · refine Among.here (Selected.congruence (t := t) (more := [("T", t)]) ?_ ?_ rfl) (.nil _)
    · simpa [applyBindings] using child
    · simp [matchPattern]
  · change applyBindingsForRuleUsing rhoReflectionProfile rhoParCongRewrite _ = _
    rw [applyBindingsForRuleUsing, rhoParCong_no_substitutionPresentation, applyRuleBindings,
      applyBindingsScoped_zero_of_binderFree _ _ _ (by decide)]
    simp [rhoParCongRewrite, applyBindings]

theorem root_comm {s t} (step : RhoStepAt 1 s t) : Path (.rule 0) 1 s t := by
  obtain ⟨bindings, hit, result⟩ := rhoStepAt_one_inv step
  exact ⟨rhoCommRewrite, bindings, bindings, rfl, hit, PremisesAt.nil _, result⟩

theorem root_par {s t n l} (path : Path (.under 1 l) (n+1) s t) : Path (.rule 1) (n+1) s t := by
  obtain ⟨r, initial, final, lookup, hit, selected, result⟩ := path
  exact ⟨r, initial, final, lookup, hit, selected.forget (fun _ _ => forget), result⟩

def wrap : ℕ → Pattern → Pattern
  | 0, s => s
  | n+1, s => .collection .hashBag [wrap n s] none

/-- Number of extra parallel frames in the shortest allowed path. -/
def frames : StepLabel → ℕ
  | .rule 1 => 1
  | .under _ l => frames l + 1
  | _ => 0

theorem wrapped_process {s : Pattern} (good : process s = true) (n : ℕ) :
    process (wrap n s) = true := by
  induction n with
  | zero => exact good
  | succ n ih => exact process_bag_iff.mpr (by simpa using ih)

theorem wrapped_canon (s : Pattern) (n : ℕ) :
    canonicalize (wrap n s) = canonicalize s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wrap, canonicalize_parallel_singleton, ih]

private theorem rules : rhoCalc.rewrites = [rhoCommRewrite, rhoParCongRewrite] := rfl

theorem exhibit {s t} (step : RhoStepAt 1 s t) {l} (allowed : possible rhoCalc l = true) :
    Path l (frames l + 1) (wrap (frames l) s) (wrap (frames l) t) := by
  induction l with
  | any => exact step
  | rule i =>
    have bound : i < 2 := by simpa [possible, rules] using allowed
    match i with
    | 0 => exact root_comm step
    | 1 => exact root_par (parallel (l := .any) step [])
    | _+2 => omega
  | context => cases allowed
  | under i l ih =>
    cases i with
    | zero => simp [possible, rules, rhoCommRewrite] at allowed
    | succ i =>
      cases i with
      | zero => exact parallel (ih (Bool.and_eq_true_iff.mp allowed).2) []
      | succ i => simp [possible, rules] at allowed

/-- The extra frame for a test naming just ParCong is essential. -/
theorem minimum {s t l n} (path : Path l n s t) : frames l + 1 ≤ n := by
  induction l generalizing n s t with
  | any => exact (necessary path).2
  | context => cases (necessary path).1
  | rule i =>
    have bound := (necessary path).2
    cases i with
    | zero => exact bound
    | succ i =>
      cases i with
      | succ => exact bound
      | zero =>
        cases n with
        | zero => cases path
        | succ n =>
          cases n with
          | succ n => exact Nat.succ_le_succ (Nat.succ_pos n)
          | zero =>
            obtain ⟨r, b, d, lookup, _, done, _⟩ := path
            have eq : r = rhoParCongRewrite := by simpa [rules] using lookup.symm
            subst r
            change PremisesAt _ _ _ 0 _ [.congruence (.fvar "S") (.fvar "T")] _ at done
            cases done with
            | cons first _ => cases first with
              | congruence e _ _ => cases e
  | under i l ih =>
    cases n with
    | zero => cases path
    | succ n =>
      obtain ⟨_, _, _, _, _, selected, _⟩ := path
      obtain ⟨x, y, next⟩ := selected.child.2
      exact Nat.succ_le_succ (ih next)

variable (env : RelationEnv) {s t : Pattern} {l : StepLabel}

/-- A realization of a label with the indicated depth. The actual
source and contractum may be any presentations of the two states. -/
def Realizes (s : Pattern) (l : StepLabel) (t : Pattern) (n : ℕ) : Prop :=
  ∃ p q, ObjectEquivalent env rhoCalc reading s p ∧ IsState p ∧ Path l n p q ∧
    IsState q ∧ ObjectEquivalent env rhoCalc reading q t

theorem realizes_iff (own : l.isContext = false) :
    (structureOf env).step s l t ↔ IsState s ∧ IsState t ∧ ∃ n, Realizes env s l t n := by
  constructor
  · rintro ⟨start, finish, p, q, n, before, hp, path, hq, after⟩
    rw [StepLabel.base_of_isContext own] at path
    exact ⟨start, finish, n, p, q, (placed_iff own).mp before, hp, path, hq, after⟩
  · rintro ⟨start, finish, n, p, q, before, hp, path, hq, after⟩
    refine ⟨start, finish, p, q, n, (placed_iff own).mpr before, hp, ?_, hq, after⟩
    rw [StepLabel.base_of_isContext own]
    exact path

private theorem state {x : Pattern} (inside : domain x = true) : IsState x :=
  ⟨closed_of_admitted inside, (canonical RelationEnv.empty).object inside⟩

/-- A top-level communication on the canonical bag, followed by
singleton presentations, provides the required shortest witness. -/
theorem realize (admitted : domain s = true) (allowed : possible rhoCalc l = true)
    (step : (referenceStructure env rhoCalc reading).step s .any t) :
    Realizes env s l t (frames l + 1) := by
  obtain ⟨_, _, redex, contractum, _, before, _, valid, _, after, _⟩ := step
  change ObjectEquivalent env rhoCalc reading s redex at before
  have source := process_of_rhoStep (invariant admitted before) valid.2
  have target := process_of_step source valid.2
  obtain ⟨typed, _⟩ := procWellSorted_of_process source
  obtain ⟨u, top, result⟩ := canonicalStep_complete_of_rhoStep typed valid.2
  have reduced := process_canonicalize source
  have hu := process_of_step reduced ⟨1, top⟩
  have left := domain_of_process (wrapped_process reduced (frames l))
  have right := domain_of_process (wrapped_process hu (frames l))
  refine ⟨_, _, ?_, state left, exhibit top allowed, state right, ?_⟩
  · apply Relation.EqvGen.trans _ _ _ before
    exact Relation.EqvGen.trans _ _ _ (equivalent_canonicalize (domain_of_process source))
      ((objectEquivalent_iff (domain_of_process reduced) left).mpr (wrapped_canon _ _).symm)
  · exact Relation.EqvGen.trans _ _ _
      ((objectEquivalent_iff right (domain_of_process target)).mpr ((wrapped_canon _ _).trans result)) after

/-- For admitted inputs, any possible path names exactly the ordinary
communication relation. Impossible paths have no witnesses at any depth. -/
theorem step_iff (admitted : domain s = true) (own : l.isContext = false) :
    (structureOf env).step s l t ↔
      possible rhoCalc l = true ∧ (referenceStructure env rhoCalc reading).step s .any t := by
  constructor
  · intro step
    obtain ⟨_, _, _, _, _, _, _, path, _⟩ := (realizes_iff env own).mp step
    exact ⟨(necessary path).1, forget_label env _ _ _ _ own step⟩
  · rintro ⟨allowed, step⟩
    exact (realizes_iff env own).mpr ⟨step.1, step.2.1, _, realize env admitted allowed step⟩

theorem shortest (admitted : domain s = true) (own : l.isContext = false)
    (step : (structureOf env).step s l t) :
    Realizes env s l t (frames l + 1) ∧ ∀ n, Realizes env s l t n → frames l + 1 ≤ n := by
  obtain ⟨allowed, base⟩ := (step_iff env admitted own).mp step
  refine ⟨realize env admitted allowed base, ?_⟩
  rintro n ⟨_, _, _, _, path, _⟩
  exact minimum path

/-- The spatial observations of an admitted process stay in the
region where the path characterization has been proved. -/
def region : LabelReduction.Region Pattern (possible rhoCalc) where
  base := referenceStructure env rhoCalc reading
  step := (structureOf env).step
  inside p := domain p = true
  projection := fun _ _ _ inside own => step_iff env inside own
  next := by
    rintro x y inside ⟨_, _, p, q, _, before, _, valid, _, after, _⟩
    have redex := process_of_rhoStep (invariant inside before) valid.2
    exact invariant (domain_of_process (process_of_step redex valid.2)) after
  parts := by
    rintro x k y z inside ⟨_, left, right, eq, hy, hz⟩
    have good := (lexCanonical env).admitted_canon inside
    have canon := (lexCanonical env).idempotent inside
    have start := ObjectEquivalent.equivalence.symm ((lexCanonical env).equivalent inside)
    obtain ⟨l,r,_⟩ := splits_complete (relEnv := env) (kind := k) (first := y) (second := z)
      good canon ⟨(lexCanonical env).object good,left,right,Relation.EqvGen.trans _ _ _ start eq,hy,hz⟩
    exact ⟨l,r⟩
  member := by
    intro x k y inside one
    exact domain_of_process ((single_iff (relEnv := env) inside).mp one).2.2.1
  fields := by
    rintro x c args inside ⟨_, eq⟩
    have good := (lexCanonical env).admitted_canon inside
    have canon := (lexCanonical env).idempotent inside
    have start := ObjectEquivalent.equivalence.symm ((lexCanonical env).equivalent inside)
    exact (builds_complete (relEnv := env) (constructor := c) (parts := args) good canon
      ⟨(lexCanonical env).object good, Relation.EqvGen.trans _ _ _ start eq⟩).1

/-- Only use the translation on questions containing a rule label.
The ordinary semantics and strategy for an unlabelled input stay as before. -/
def plain? (p : Formula 0) : Option (Formula 0) := do
  let compiled ← LabelReduction.compile.{0} (possible rhoCalc) p
  if compiled.named then some compiled.target else none

theorem plain_iff {p q : Formula 0} (lowered : plain? p = some q) (inside : domain s = true) :
    (structureOf env).sat Env.closed p s ↔ (referenceStructure env rhoCalc reading).sat Env.closed q s := by
  simp only [plain?, Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
  obtain ⟨compiled, _, eq⟩ := lowered
  split at eq <;> try contradiction
  cases eq
  exact LabelReduction.valid _ (region env) compiled (s := s) inside

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Rho.Labels
