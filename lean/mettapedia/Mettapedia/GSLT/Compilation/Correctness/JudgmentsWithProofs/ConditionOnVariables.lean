module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.PagesByReadings
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public import Mettapedia.Tools.KernelReflexivity

/-!
# A premise that is not a judgment

The theorem about proofs (`derivesWith_iff` in `CheckedPages`) asks that all premises of a definition are judgments. The
theory `Apart` of `PremiseShapes.module` has a premise that is not one: `x # t` says that the variable `x` does not
occur in `t`. Its one rewrite is `Drop . x:Term, t:Term | x # t |- (pair x t) ~> t`.

The check finds this (`check_fails`, `not_ofClaims`). It is needed: a page has no place for `x # t`, so the page of this
definition makes the step from `pair y y` to `y` for a variable `y` (`page_derives`). The definition does not make it
(`not_derivable`). So the theorem is false here, for every way of writing the proofs (`theorem_fails`), and there is one
(`has_proofs`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ConditionOnVariables

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Query Facts Requires supply unit empty)
open PremiseValues (Fresh)
open SortInstantiation (atContext)
open ParametricSource (objects relations arities frame)
open FamilyFormation

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#module_theory "PremiseShapes.module" Apart
end

/-! ## The definition -/

def families : List ParametricDecode.Family := [⟨.plain "Term", []⟩]

abbrev H : Sorts := ParametricDecode.heads families

variable {U V : Type}

/-- The one declared sort. -/
def term : Ty H U := .con "Term" [] rfl

/-- `pair a b` is a term if `a` and `b` are. -/
def operations : List (Scheme H Constructor) :=
  [⟨[], .nil, ⟨Pattern.literalHead "pair", [⟨"a", [], term⟩, ⟨"b", [], term⟩], term,
    [.terminal "pair", .nonTerminal "a", .nonTerminal "b"]⟩⟩]

/-- `Drop . x:Term, t:Term | x # t |- (pair x t) ~> t`. -/
def drop : Scheme H ParametricDecode.Rule where
  names := []
  distinct := .nil
  body :=
    { label := "Drop"
      context := [("x", term), ("t", term)]
      hypotheses := [.absent "x" (.fvar "t")]
      goal := .rewriting (.apply (Pattern.literalHead "pair") [.fvar "x", .fvar "t"]) (.fvar "t") }

abbrev definition : ParametricDecode.Declarations H := ⟨operations, [], [drop]⟩

/-- **This is what the file says.** -/
theorem definition_read :
    ParametricDeclarations.readNamed [] Apart.module = .ok ⟨["Apart"], ⟨families, definition⟩⟩ := by
  kernel_reflexivity

section Terms
variable {F : Frame (objects definition U)} {Γ : List (Ty H U)}

/-- Terms of the definition over the names of a frame. -/
abbrev Tm (F : Frame (objects definition U)) (Γ : List (Ty H U)) (a : Ty H U) :=
  Term (ParametricSource.ParameterTerms (ParametricSource.constructors definition) F) Γ a

/-- Its judgments. There are only the claims about computation. -/
abbrev J (F : Frame (objects definition U)) (Γ : List (Ty H U)) := JudgmentAt (arities definition U) F Γ

/-- The sort arguments of an operation without sort parameters. -/
abbrev noSorts : Parameter [] → Ty H U :=
  fun x => ([] : List (Ty H U)).get ⟨([] : List String).idxOf x.val, List.idxOf_lt_length_of_mem x.property⟩

def pairAt (τ : Parameter [] → Ty H U) (a b : Tm F Γ term) : Tm F Γ term :=
  .op (.inl ⟨.declared ⟨.inl (0 : Fin 1), τ⟩, rfl⟩) (.cons (bs := []) a (.cons (bs := []) b .nil))

def pair (a b : Tm F Γ term) : Tm F Γ term := pairAt noSorts a b

theorem pairAt_eq (τ : Parameter [] → Ty H U) (a b : Tm F Γ term) : pairAt τ a b = pair a b :=
  congrArg (pairAt · a b) (funext fun x => absurd x.property List.not_mem_nil)

/-- `l ~> r` with given sorts of its two ends. -/
def stepAt (τ : Parameter ["A", "B"] → Ty H U) (l : Tm F Γ (τ ⟨"A", by decide⟩)) (r : Tm F Γ (τ ⟨"B", by decide⟩)) :
    J F Γ :=
  ⟨⟨.inr (.holds .step), τ⟩, .cons (bs := []) l (.cons (bs := []) r .nil)⟩

/-- `l ~> r`. -/
def step (l r : Tm F Γ term) : J F Γ := stepAt (fun _ => term) l r

theorem stepAt_eq (τ : Parameter ["A", "B"] → Ty H U) (h : τ = fun _ => term)
    (l : Tm F Γ (τ ⟨"A", by decide⟩)) (r : Tm F Γ (τ ⟨"B", by decide⟩)) (l' r' : Tm F Γ term) (left : HEq l l')
    (right : HEq r r') : stepAt τ l r = step l' r' := by
  subst h; cases left; cases right; rfl

theorem step_injective {l r l' r' : Tm F Γ term} (same : step l r = step l' r') : l = l' ∧ r = r' := by
  cases same
  exact ⟨rfl, rfl⟩

theorem pair_injective {a b a' b' : Tm F Γ term} (same : pair a b = pair a' b') : a = a' ∧ b = b' := by
  cases same
  exact ⟨rfl, rfl⟩
end Terms

/-! ## Its reading -/

/-- `x` and `t` are used as they are, without arguments. -/
def scope : ParametricSource.Environment definition (Parameter []) :=
  ⟨[("x", term), ("t", term)], [], [("x", ⟨[], [], List.suffix_rfl⟩), ("t", ⟨[], [], List.suffix_rfl⟩)]⟩

/-- The premise `x # t` and the conclusion `pair x t ~> t`. -/
def reading : Reading definition :=
  let x : Tm (frame scope) [] term := .op (.inr (.mk (0 : Fin 2))) .nil
  let t : Tm (frame scope) [] term := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] scope ([.fresh [] ⟨term, x⟩ ⟨term, t⟩], stepAt (fun x => if x.val = "A" then term else term) (pair x t) t)

theorem read : readings definition = .ok [reading] := by kernel_rfl

/-- **The definition does not pass the check.** -/
theorem check_fails : fits definition = false := by kernel_rfl

/-- One of its premises is not a judgment. -/
theorem not_ofClaims : ¬ OfClaims (inferences definition) := fun of => by
  obtain ⟨_, same⟩ := (ofClaims_iff read).mp of reading (List.mem_singleton_self _) _ (List.mem_singleton_self _)
  cases same

/-! ## The rewrite at terms -/

section Derivability
variable [DecidableEq V] {B : Frame (objects definition V)} {C : GuardedPremises.Interpretation B}
  {D : Query (relations definition) B → Prop} {Ω : List (Ty H V)}

/-- Values for `x` and `t`. -/
abbrev Supplied (σ : Parameter [] → Ty H V) (B : Frame (objects definition V)) (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change (ParametricSource.constructors definition) (relations definition) σ).frame
    (frame scope)).arity B.arity Ω

omit [DecidableEq V] in
/-- The conclusion at terms. -/
theorem drop_conclusion (hs : Facts (relations definition) B Ω) (σ : Parameter [] → Ty H V) (θ : Supplied σ B Ω) :
    let x : Tm B Ω term := kernel! θ (0 : Fin 2)
    let t : Tm B Ω term := kernel! θ (1 : Fin 2)
    D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ reading.body.2)⟩ ↔ D ⟨Ω, hs, step (pair x t) t⟩ := by
  intro x t
  refine conclusion_strict σ θ hs _ ?_
  have ends : (fun y : Parameter ["A", "B"] => (if y.val = "A" then (term : Ty H (Parameter [])) else term).subst σ) =
      fun _ => term := by
    funext y
    exact (congrArg (Ty.subst σ) (ite_self (c := y.val = "A") _)).trans (by kernel_rfl)
  have found : stepAt (F := B) (Γ := Ω)
      (fun y => (if y.val = "A" then (term : Ty H (Parameter [])) else term).subst σ)
      (kernel! pairAt (fun y => (noSorts y : Ty H (Parameter [])).subst σ) (written x) (written t))
      (kernel! written t) = step (pair x t) t := by
    refine (stepAt_eq _ ends _ _ (pairAt (fun y => (noSorts y : Ty H (Parameter [])).subst σ) (written x) (written t))
      (written t) ?_ ?_).trans ?_
    · exact kernel! HEq.refl (pairAt (fun y => (noSorts y : Ty H (Parameter [])).subst σ) (written x) (written t))
    · exact kernel! HEq.refl (written t)
    · rw [pairAt_eq, written_eq, written_eq]
  exact .trans (by kernel_rfl) found

/-- The premise at terms. -/
theorem drop_premise (hs : Facts (relations definition) B Ω) (σ : Parameter [] → Ty H V) (θ : Supplied σ B Ω) :
    let x : Tm B Ω term := kernel! θ (0 : Fin 2)
    let t : Tm B Ω term := kernel! θ (1 : Fin 2)
    (∀ p ∈ reading.body.1, Requires C σ θ D p (unit B) (empty B) hs) ↔ Fresh ⟨term, x⟩ ⟨term, t⟩ := by
  intro x t
  refine forall_one.trans (iff_of_eq (Eq.trans ?_ (congrArg₂ Fresh
    (congrArg (Sigma.mk (β := fun a => Tm B Ω a) (term : Ty H V)) (written_eq x))
    (congrArg (Sigma.mk (β := fun a => Tm B Ω a) (term : Ty H V)) (written_eq t)))))
  kernel_rfl

/-! ## The step from `pair y y` to `y` -/

/-- `pair y y ~> y` for a variable `y`. -/
def repeated (B : Frame (objects definition V)) : Query (relations definition) B :=
  ⟨[term], [], step (pair (.var .zero) (.var .zero)) (.var .zero)⟩

set_option smartUnfolding false in
/-- **The page makes this step**: it does not ask whether `x` occurs in `t`. -/
theorem page_derives (C : GuardedPremises.Interpretation B) : DerivesOf (pageOf definition).logic B C (repeated B) := by
  intro D closed
  let y : Tm B [term] term := .var .zero
  let θ : Supplied noSorts B [term] := two (kernel! y) (kernel! y)
  refine (drop_conclusion [] _ θ).mp
    (page_inference read closed (List.mem_singleton_self _) _ _ θ [] fun p mem claim => ?_)
  obtain ⟨q, rfl⟩ := claim
  cases List.mem_singleton.mp mem

omit [DecidableEq V] in
/-- A variable occurs in itself. -/
theorem not_fresh_itself (v : Var Ω (term : Ty H V)) :
    ¬ Fresh (⟨term, .var v⟩ : PremiseValues.Any B Ω) ⟨term, .var v⟩ := by
  intro apart
  have none : countVar (S := ParametricSource.ParameterTerms (ParametricSource.constructors definition) B) v (.var v) =
      0 := apart
  rw [countVar, sameVar_self] at none
  exact absurd none Nat.one_ne_zero

/-- What the definition derives without hypotheses is not such a step. -/
def Excluded (q : Query (relations definition) B) : Prop :=
  q.hypotheses = [] → ¬ ∃ v : Var q.context term, q.conclusion = step (pair (.var v) (.var v)) (.var v)

/-- **The definition does not make it**, also not together with the inferences of equality. -/
theorem not_derivable (C : GuardedPremises.Interpretation B) :
    ¬ DerivesWith (reconstructed definition) B C EqualityLaw (repeated B) := by
  intro derived
  refine (derivesWith_iff_readings read B C _ _).mp derived Excluded ?_ ?_ ?_ rfl ⟨.zero, rfl⟩
  · intro Γ hs j mem none
    obtain rfl : hs = [] := none
    cases mem
  · intro r mem Ω σ θ hs premises
    obtain rfl := List.mem_singleton.mp mem
    have apart := (drop_premise hs σ θ).mp premises
    refine (drop_conclusion (D := Excluded) hs σ θ).mpr ?_
    rintro _ ⟨v, same⟩
    obtain ⟨left, second⟩ := step_injective same
    rw [(pair_injective left).1, second] at apart
    exact not_fresh_itself v apart
  · intro ps q law _ _
    rintro ⟨v, same⟩
    cases law <;> cases same

set_option smartUnfolding false in
/-- **Without the condition the theorem is false**, with and without equality. In every way of writing the proofs, the
page with proofs makes the step already without the inferences of equality, and the definition does not make it with
them. -/
theorem theorem_fails {P : ProofSort H} (W : (pageOf definition).Proofs P) (C : GuardedPremises.Interpretation B) :
    (∃ j', judged j' = (repeated B).conclusion ∧
        DerivesOf ((pageOf definition).checker W) B C ⟨(repeated B).context, [], j'⟩) ∧
      ¬ DerivesWith (reconstructed definition) B C EqualityLaw (repeated B) := by
  refine ⟨?_, not_derivable C⟩
  have found := (pageOf definition).has_proof W C (noLaws (claims H)) noLaws_stable (hs := [])
    (j := (repeated B).conclusion)
  simp only [noLaws_instances, derivesWith_none] at found
  exact found (page_derives C)

omit [DecidableEq V] in
/-- There is a way of writing the proofs, for every sort of proofs: only declared judgments need one. -/
theorem has_proofs (P : ProofSort H) : Nonempty ((pageOf definition).Proofs P) :=
  proofs_of_readings read P fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨fun proved => absurd proved Bool.false_ne_true⟩
end Derivability

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ConditionOnVariables
