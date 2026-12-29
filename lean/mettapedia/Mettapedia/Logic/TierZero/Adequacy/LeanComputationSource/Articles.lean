module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Articles
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers
public import Mettapedia.GSLT.Compilation.Correctness.ReadingsWrittenOut
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicRange
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# Files of declarations in Lean's logic

In Lean's logic a file is an article. `Publish S rest` declares what the scheme `S` says and goes on with a new name
for it, and `Also S rest` only asks that `S` may be declared. Three judgments are about files.

* `admitted(p, S)`: under the policy `p` the scheme `S` may be declared.
* `issued(c, S)`: the name `c` was declared by `S`.
* `checked(p, t)`: every declaration of the article `t` may be made, given those before it.

This file writes these judgments out for terms, with the three inferences that conclude `checked`. So the general
theorems about articles apply (`publishing`): what is derived for the declarations of a file one after the other, each
from `issued` for those before it, is a derivation of `checked` for the whole article, from nothing.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub_nil)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty)
open SortInstantiation (atContext)
open CodedDerivations (found withRules part found_part mem_of_part readings_found)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image

namespace Articles

/-! ## Sorts, terms and judgments -/

theorem name_arity : H "Name" = some 0 := by decide +kernel
theorem scheme_arity : H "Scheme" = some 0 := by decide +kernel
theorem article_arity : H "Article" = some 0 := by decide +kernel
theorem policy_arity : H "Policy" = some 0 := by decide +kernel

variable {U : Type}

/-- The names of what a file declares. -/
abbrev name : Ty H U := .con "Name" [] name_arity
/-- What a declaration says. -/
abbrev scheme : Ty H U := .con "Scheme" [] scheme_arity
/-- The files. -/
abbrev article : Ty H U := .con "Article" [] article_arity
/-- What may be declared without a value. -/
abbrev policy : Ty H U := .con "Policy" [] policy_arity

/-- The operations of the logic and of the framework. -/
abbrev Terms : Schemes H Constructor := FamilyFormation.WrittenOut.Terms logicText.constructors
/-- The judgments and claims of the logic. -/
abbrev Judged : Schemes H Relation := ParametricSource.relationTable logicText.judgments

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- The judgments and claims in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) :=
  FamilyFormation.WrittenOut.J logicText.judgments F Γ

/-- **The policies.** `sealed` admits no axiom and `open` any. Each of the others admits one of the axioms of Lean's
library, and no other. -/
inductive Policy
  | «sealed» | «open» | propext | choose | sound

section
variable (τ : Parameter [] → Ty H U)

/-- The term for a policy. -/
def policyAt : Policy → T F Γ policy
  | .sealed => .op (.inl ⟨.declared ⟨.inl (27 : Fin 94), τ⟩, rfl⟩) .nil
  | .open => .op (.inl ⟨.declared ⟨.inl (28 : Fin 94), τ⟩, rfl⟩) .nil
  | .propext => .op (.inl ⟨.declared ⟨.inl (89 : Fin 94), τ⟩, rfl⟩) .nil
  | .choose => .op (.inl ⟨.declared ⟨.inl (90 : Fin 94), τ⟩, rfl⟩) .nil
  | .sound => .op (.inl ⟨.declared ⟨.inl (91 : Fin 94), τ⟩, rfl⟩) .nil

def stopAt : T F Γ article := .op (.inl ⟨.declared ⟨.inl (29 : Fin 94), τ⟩, rfl⟩) .nil
def publishAt (S : T F Γ scheme) (rest : T F (name :: Γ) article) : T F Γ article :=
  .op (.inl ⟨.declared ⟨.inl (30 : Fin 94), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], scheme), ([name], article)] Γ from
      .cons (bs := []) S (.cons rest .nil))
def alsoAt (S : T F Γ scheme) (rest : T F Γ article) : T F Γ article :=
  .op (.inl ⟨.declared ⟨.inl (93 : Fin 94), τ⟩, rfl⟩) (.cons S (.cons rest .nil))
def admittedAt (p : T F Γ policy) (S : T F Γ scheme) : J F Γ :=
  ⟨⟨.inl (4 : Fin LogicRange.judgmentCount), τ⟩, .cons p (.cons S .nil)⟩
def issuedAt (c : T F Γ name) (S : T F Γ scheme) : J F Γ := ⟨⟨.inl (5 : Fin LogicRange.judgmentCount), τ⟩, .cons c (.cons S .nil)⟩
def checkedAt (p : T F Γ policy) (t : T F Γ article) : J F Γ :=
  ⟨⟨.inl (8 : Fin LogicRange.judgmentCount), τ⟩, .cons p (.cons t .nil)⟩
end

/-- The policy `p` as a term. -/
abbrev Policy.term (p : Policy) : T F Γ policy := policyAt noSorts p
/-- `End`: the file without declarations. -/
abbrev stop : T F Γ article := stopAt noSorts
/-- `Publish S rest`: the file that declares `S` and goes on with a new name for it. -/
abbrev publish (S : T F Γ scheme) (rest : T F (name :: Γ) article) : T F Γ article := publishAt noSorts S rest
/-- `Also S rest`: the file that only asks that `S` may be declared, and goes on. -/
abbrev also (S : T F Γ scheme) (rest : T F Γ article) : T F Γ article := alsoAt noSorts S rest
/-- `admitted(p, S)`: under the policy `p` the scheme `S` may be declared. -/
abbrev admitted (p : T F Γ policy) (S : T F Γ scheme) : J F Γ := admittedAt noSorts p S
/-- `issued(c, S)`: the name `c` was declared by the scheme `S`. -/
abbrev issued (c : T F Γ name) (S : T F Γ scheme) : J F Γ := issuedAt noSorts c S
/-- `checked(p, t)`: under the policy `p` every declaration of the file `t` may be made, given those before it. -/
abbrev checked (p : T F Γ policy) (t : T F Γ article) : J F Γ := checkedAt noSorts p t

theorem policy_read {Δ Ω : List (Ty H U)} {F' : Frame (Constructor.signature Terms U)}
    (η : OpenAssignment F.arity F'.arity Ω) (ρ κ) (p : Policy) :
    act η ρ κ (p.term : T F Γ policy) = (p.term : T F' Δ policy) := by
  cases p <;> rfl

theorem policy_weaken {s : Ty H U} (p : Policy) :
    weaken (S := ParametricSource.ParameterTerms Terms F) (p.term : T F Γ policy) = (p.term : T F (s :: Γ) policy) := by
  cases p <;> rfl

/-! ## The three inferences for `checked` -/

open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values in
/-- The places of `EmptyArticle`, `Extend` and `Require` among the inferences of the logic. -/
def places : List Nat := evaluated% (["EmptyArticle", "Extend", "Require"].map names.idxOf)

/-- The three inferences for `checked` as they are written. -/
abbrev rules : List (Scheme H ParametricDecode.Rule) := part logicText.rules places

/-- The file without declarations is right. -/
def emptyReading : Reading (withRules logicText rules) :=
  let E := scope (names := []) [("p", policy)]
  let p : T (unknowns E) [] policy := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] E ([], checked p stop)

/-- `Publish S rest` is right, if `S` may be declared and `rest` is right for a new name that was declared by `S`. -/
def extendReading : Reading (withRules logicText rules) :=
  let E := scope (names := []) [("p", policy), ("S", scheme), ("rest", .arrow name article)]
    [("rest", 1), ("rest", 1), ("p", 0), ("S", 0), ("rest", 0)]
  let p {Γ} : T (unknowns E) Γ policy := .op (.inr (.mk (0 : Fin 3))) .nil
  let S {Γ} : T (unknowns E) Γ scheme := .op (.inr (.mk (1 : Fin 3))) .nil
  let rest {Γ} (x : T (unknowns E) Γ name) : T (unknowns E) Γ article := .op (.inr (.mk (2 : Fin 3))) (.cons x .nil)
  .mk [] E ([premise [] (admitted p S),
      .claim ⟨[name], [issued (.var .zero) S], checked p (rest (.var .zero))⟩],
    checked p (publish S (rest (.var .zero))))

/-- `Also S rest` is right, if `S` may be declared and `rest` is right. -/
def requireReading : Reading (withRules logicText rules) :=
  let E := scope (names := []) [("p", policy), ("S", scheme), ("rest", article)]
  let p : T (unknowns E) [] policy := .op (.inr (.mk (0 : Fin 3))) .nil
  let S : T (unknowns E) [] scheme := .op (.inr (.mk (1 : Fin 3))) .nil
  let rest : T (unknowns E) [] article := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (admitted p S), premise [] (checked p rest)], checked p (also S rest))

/-- **They are inferences of the logic.** -/
theorem rules_read : readings (withRules logicText rules) = .ok [emptyReading, extendReading, requireReading] := by
  kernel_reflexivity

/-! ## What they say -/

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

/-- The hypothesis that a new name was declared by `S`, in front of the others. -/
def naming (S : T B Ω scheme) (hs : Facts Judged B Ω) : Facts Judged B (name :: Ω) :=
  issued (.var .zero) (weaken (S := ParametricSource.ParameterTerms Terms B) S) :: FamilyFormation.below name hs

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Supplied (r : Reading (withRules logicText rules)) (σ : Parameter r.names → Ty H V)
    (B : Frame (Constructor.signature Terms V)) (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns r.scope)).arity B.arity Ω

variable (C D) in
/-- The set `D` passes from the premises of an inference to its conclusion, at the chosen sorts and terms. -/
abbrev Passes (hs : Facts Judged B Ω) (r : Reading (withRules logicText rules)) (σ : Parameter r.names → Ty H V)
    (θ : Supplied r σ B Ω) : Prop :=
  (∀ p ∈ r.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
    D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ r.body.2)⟩

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

/-- The sort arguments of an operation after a change of sorts. -/
abbrev image : Parameter [] → Ty H V := FamilyFormation.WrittenOut.image σ [] [] rfl

theorem empty_use (θ : Supplied emptyReading σ B Ω) :
    let p : T B Ω policy := kernel! θ (0 : Fin 1)
    Passes C D hs emptyReading σ θ ↔ D ⟨Ω, hs, checked p stop⟩ := by
  intro p
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := checkedAt (image σ) (written p) (stopAt (image σ))) (by kernel_rfl)
    (by rw [sorts_none (image σ), written_eq])

theorem extend_use (θ : Supplied extendReading σ B Ω) :
    let p : T B Ω policy := kernel! θ (0 : Fin 3)
    let S : T B Ω scheme := kernel! θ (1 : Fin 3)
    let rest : T B (name :: Ω) article := kernel! θ (2 : Fin 3)
    Passes C D hs extendReading σ θ ↔ (D ⟨Ω, hs, admitted p S⟩ ∧
      D ⟨name :: Ω, naming S hs, checked (weaken (S := ParametricSource.ParameterTerms Terms B) p) rest⟩ →
      D ⟨Ω, hs, checked p (publish S rest)⟩) := by
  intro p S rest
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, admittedAt (image σ) (written p) (written S)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := ⟨name :: Ω, issuedAt (image σ) (.var .zero) (writtenBelow name S) ::
      FamilyFormation.below name hs, checkedAt (image σ) (writtenBelow name p) (writtenAtVar rest)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenBelow_eq, writtenBelow_eq, writtenAtVar_eq]; rfl)
  · exact .trans (b := checkedAt (image σ) (written p) (publishAt (image σ) (written S) (writtenAtVar rest)))
      (by kernel_rfl) (by rw [sorts_none (image σ), written_eq, written_eq, writtenAtVar_eq])

theorem require_use (θ : Supplied requireReading σ B Ω) :
    let p : T B Ω policy := kernel! θ (0 : Fin 3)
    let S : T B Ω scheme := kernel! θ (1 : Fin 3)
    let rest : T B Ω article := kernel! θ (2 : Fin 3)
    Passes C D hs requireReading σ θ ↔ (D ⟨Ω, hs, admitted p S⟩ ∧ D ⟨Ω, hs, checked p rest⟩ →
      D ⟨Ω, hs, checked p (also S rest)⟩) := by
  intro p S rest
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, admittedAt (image σ) (written p) (written S)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, checkedAt (image σ) (written p) (written rest)⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := checkedAt (image σ) (written p) (alsoAt (image σ) (written S) (written rest))) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, written_eq])
end

/-- A set that is closed under the inferences of the logic is closed under these three. -/
structure ClosedSet (D : Query Judged B → Prop) : Prop where
  empty : ∀ {Ω} (hs : Facts Judged B Ω) (p : T B Ω policy), D ⟨Ω, hs, checked p stop⟩
  extend : ∀ {Ω} (hs : Facts Judged B Ω) (p : T B Ω policy) (S rest), D ⟨Ω, hs, admitted p S⟩ →
    D ⟨name :: Ω, naming S hs, checked (weaken (S := ParametricSource.ParameterTerms Terms B) p) rest⟩ →
      D ⟨Ω, hs, checked p (publish S rest)⟩
  require : ∀ {Ω} (hs : Facts Judged B Ω) (p : T B Ω policy) (S rest), D ⟨Ω, hs, admitted p S⟩ →
    D ⟨Ω, hs, checked p rest⟩ → D ⟨Ω, hs, checked p (also S rest)⟩

theorem places_inside : ∀ p ∈ places, p < logicText.rules.length := by
  have passes : places.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
  exact fun p mem => Nat.blt_eq.mp (List.all_eq_true.mp passes p mem)

set_option smartUnfolding false in
/-- **What is closed under the logic is closed under the three inferences**, stated for terms. -/
theorem closedSet_of_closed (closed : (pageOf logicText).Closed B D) : ClosedSet D := by
  obtain ⟨C⟩ := exists_interpretation B
  have holds := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr closed))).2
  have all : ∀ r ∈ [emptyReading, extendReading, requireReading], r.Holds B C D := by
    have same : [emptyReading, extendReading, requireReading] =
        (part (found logicText) places).map (·.within rules) :=
      Except.ok.inj (rules_read.symm.trans (CodedDerivations.readings_part logic_coded.1 places_inside))
    rw [same]
    exact List.forall_mem_map.mpr fun r mem => holds r (mem_of_part mem)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at all
  obtain ⟨h1, h2, h3⟩ := all
  exact {
    empty := fun hs p => (empty_use hs noSorts (one (kernel! p))).mp (h1 _ _ _ hs)
    extend := fun hs p S rest first right =>
      (extend_use hs noSorts (three (kernel! p) (kernel! S) (kernel! rest))).mp (h2 _ _ _ hs) ⟨first, right⟩
    require := fun hs p S rest first right =>
      (require_use hs noSorts (three (kernel! p) (kernel! S) (kernel! rest))).mp (h3 _ _ _ hs) ⟨first, right⟩ }

/-! ## The logic publishes -/

variable (N : Type) (p : Policy)

set_option smartUnfolding false in
/-- **In Lean's logic a declaration is published under a new name.** So the general theorems about articles apply to the
files that are checked under the policy `p`. -/
def publishing : (pageOf logicText).Publishing N where
  name := ⟨"Name", name_arity⟩
  entry := ⟨"Scheme", scheme_arity⟩
  article := ⟨"Article", article_arity⟩
  stop := stop
  publish S rest := publish S rest
  require S rest := also S rest
  admitted S := admitted p.term S
  issued c S := issued c S
  checked t := checked p.term t
  stop_read _ _ _ := rfl
  publish_read η ρ κ S rest := congrArg (fun ρ' => publish (act η ρ' κ S) (act η (underName ρ) (pastName κ) rest))
    (weakenSub_nil ρ)
  require_read η ρ κ S rest := congrArg (fun ρ' => also (act η ρ' κ S) (act η ρ' κ rest)) (weakenSub_nil ρ)
  issued_read η ρ κ c S := congrArg (fun ρ' => issued (act η ρ' κ c) (act η ρ' κ S)) (weakenSub_nil ρ)
  checked_read η ρ κ t := (congrArg (fun ρ' => checked (act η ρ' κ p.term) (act η ρ' κ t)) (weakenSub_nil ρ)).trans
    (congrArg (checked · (act η ρ κ t)) (policy_read η ρ κ p))
  stops closed := (closedSet_of_closed closed).empty [] p.term
  publishes {D} closed S rest first right := (closedSet_of_closed closed).extend [] p.term S rest first
    (cast (congrArg (fun q => D ⟨_, _, checked q rest⟩) (policy_weaken p).symm) right)
  requires closed S rest := (closedSet_of_closed closed).require [] p.term S rest

end Articles

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
