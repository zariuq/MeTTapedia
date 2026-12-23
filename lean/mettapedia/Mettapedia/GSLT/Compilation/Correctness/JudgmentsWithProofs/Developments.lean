module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Provability
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofVariables

/-!
# A development is a list of hypotheses

In a logic that has its own quantifiers, what a user adds are closed statements: this constant has that type, this name
stands for that term, this theorem is known. `Lines A` are the inferences that conclude the closed judgments of a set
`A`, without premises, in every context and under any hypotheses.

`Page.derivesWith_lines_iff` says that a derivation with such lines is a derivation from finitely many of them, taken as
hypotheses. So nothing has to be added to a page when a library grows, and nothing to a checker of the page: it has a
variable for the proof of every hypothesis, and so it has one for every line that a proof uses.

A theorem that has been proved is a line that adds nothing at all: `Page.theorems_add_nothing`, and
`Page.library_adds_nothing` for theorems that are proved one after the other, each with the help of those before it.

A statement about all terms of some kind is a line if the logic can say it in one closed judgment. Where there is `λ`
with `β`, a rewrite rule with pattern variables is one equation between two abstractions. An axiom about all formulas,
in a logic that cannot quantify over them, is no line. A derivation can use it below a binder, for formulas that mention
the bound variable, and no closed instance says that. Such a statement is an inference, and it belongs on the page.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith Instances derivesWith_closed)

variable {H : Sorts} {U V : Type}

/-! ## Closed judgments -/

section Lines
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}

/-- A judgment without free variables. -/
abbrev ClosedJudgment (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) :=
  JudgmentAt (arities cs rs V) B []

/-- A closed judgment in the context `Γ`. -/
def everywhere (Γ : List (Ty H V)) (j : ClosedJudgment rs B) : JudgmentAt (arities cs rs V) B Γ :=
  renamed (fun _ (v : Var [] _) => nomatch v) j

/-- It does not notice further variables. -/
theorem everywhere_weaken (bs Γ : List (Ty H V)) (j : ClosedJudgment rs B) :
    (everywhere Γ j).weaken bs = everywhere (bs ++ Γ) j := by
  rw [weaken_eq]
  refine (congrArg (JudgmentAt.mk j.head) (renameArgs_comp _ _ _)).trans ?_
  exact congrArg (fun r => renamed r j) (funext fun _ => funext fun v => nomatch v)

/-- Substitution has nothing to do in a closed judgment. -/
theorem moved_closed {Γ : List (Ty H V)} (δ : Local B [] Γ) (j : ClosedJudgment rs B) :
    moved δ j = everywhere Γ j :=
  (congrArg (moved · j) (funext fun _ => funext fun v => nomatch v)).trans (renamed_eq_moved _ j).symm

theorem moved_everywhere {Γ Δ : List (Ty H V)} (δ : Local B Δ Γ) (j : ClosedJudgment rs B) :
    moved δ (everywhere Δ j) = everywhere Γ j :=
  (moved_renamed _ δ j).trans (moved_closed _ j)

/-- **The lines of a development**: the closed judgments of a set hold in every context, under any hypotheses. -/
inductive Lines (A : ClosedJudgment rs B → Prop) : Instances rs B
  | line {Γ : List (Ty H V)} (hs : Facts rs B Γ) {j : ClosedJudgment rs B} :
      A j → Lines A [] ⟨Γ, hs, everywhere Γ j⟩

/-- A premise that is asked with some lines among the hypotheses. -/
theorem premise_everywhere {A : Frame (Constructor.signature cs U)} {Ω : List (Ty H V)} (σ : U → Ty H V)
    {bs : List (Ty H U)} (hyps : List (JudgmentAt (arities cs rs U) A (bs ++ [])))
    (j : JudgmentAt (arities cs rs U) A (bs ++ []))
    (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω) (hs : Facts rs B Ω)
    (lines : List (ClosedJudgment rs B)) :
    premise σ hyps j θ (hs ++ lines.map (everywhere Ω)) =
      ⟨(premise σ hyps j θ hs).context,
        (premise σ hyps j θ hs).hypotheses ++ lines.map (everywhere (premise σ hyps j θ hs).context),
        (premise σ hyps j θ hs).conclusion⟩ := by
  refine congrArg (fun hs' => (⟨bs.map (Ty.subst σ) ++ Ω, hs', read σ θ bs j⟩ : Query rs B)) ?_
  rw [List.map_append, List.map_map, ← List.append_assoc]
  exact congrArg _ (List.map_congr_left fun a _ => everywhere_weaken _ _ a)
end Lines

/-- Finitely many lists in one. -/
theorem exists_joined {X Y : Type*} {A : Y → Prop} {P : X → List Y → Prop} : ∀ xs : List X,
    (∀ x ∈ xs, ∃ used : List Y, (∀ a ∈ used, A a) ∧ ∀ more, (∀ a ∈ used, a ∈ more) → P x more) →
      ∃ used : List Y, (∀ a ∈ used, A a) ∧ ∀ more, (∀ a ∈ used, a ∈ more) → ∀ x ∈ xs, P x more
  | [], _ => ⟨[], fun _ none => (List.not_mem_nil none).elim, fun _ _ _ none => (List.not_mem_nil none).elim⟩
  | x :: xs, each => by
      obtain ⟨first, allowed, holds⟩ := each x List.mem_cons_self
      obtain ⟨others, allowed', holds'⟩ := exists_joined xs fun y mem => each y (List.mem_cons_of_mem _ mem)
      refine ⟨first ++ others, fun a mem => (List.mem_append.mp mem).elim (allowed a) (allowed' a), ?_⟩
      intro more larger y mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact holds more fun a inside => larger a (List.mem_append_left _ inside)
      · exact holds' more (fun a inside => larger a (List.mem_append_right _ inside)) y mem

/-! ## Lines as hypotheses -/

namespace Page
variable [DecidableEq V] {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (L : Page cs decl tests)
  (C : GuardedPremises.Interpretation B) (E : Laws tests B)
  (A : ClosedJudgment (table decl tests) B → Prop)

/-- **A derivation uses finitely many lines**, and they can be its hypotheses. -/
theorem lines_assumed {q : Query (table decl tests) B}
    (derived : DerivesWith L.logic B C (E.instances decl ⊔ Lines A) q) :
    ∃ used : List (ClosedJudgment (table decl tests) B),
      (∀ a ∈ used, A a) ∧ ∀ more : List (ClosedJudgment (table decl tests) B), (∀ a ∈ used, a ∈ more) →
        DerivesWith L.logic B C (E.instances decl)
          ⟨q.context, q.hypotheses ++ more.map (everywhere q.context), q.conclusion⟩ := by
  obtain ⟨closed, further⟩ := derivesWith_closed L.logic B C (E.instances decl)
  have rules := (L.closed_logic B C _).mp closed
  refine derived (fun q => ∃ used : List (ClosedJudgment (table decl tests) B),
      (∀ a ∈ used, A a) ∧ ∀ more : List (ClosedJudgment (table decl tests) B), (∀ a ∈ used, a ∈ more) →
        DerivesWith L.logic B C (E.instances decl)
          ⟨q.context, q.hypotheses ++ more.map (everywhere q.context), q.conclusion⟩)
    ((L.closed_logic B C _).mpr ⟨?_, ?_⟩) ((Instances.holds_sup _ _ _).mpr ⟨?_, ?_⟩)
  · intro Γ hs j mem
    exact ⟨[], fun _ none => (List.not_mem_nil none).elim, fun _ _ => rules.hypothesis (List.mem_append_left _ mem)⟩
  · intro s Ω σ θ hs asks checks
    obtain ⟨first, allowed, asked⟩ := exists_joined
      (P := fun a (more : List (ClosedJudgment (table decl tests) B)) => DerivesWith L.logic B C (E.instances decl)
        (premise σ a.hypotheses (plain a.judgment) θ (hs ++ more.map (everywhere Ω)))) (L.asks s) fun a mem => by
        obtain ⟨used, allowed, holds⟩ := asks a mem
        exact ⟨used, allowed, fun more larger => (premise_everywhere ..).symm ▸ holds more larger⟩
    obtain ⟨second, allowed', checked⟩ := exists_joined
      (P := fun c (more : List (ClosedJudgment (table decl tests) B)) => DerivesWith L.logic B C (E.instances decl)
        (premise σ c.hypotheses (tested c.judgment) θ (hs ++ more.map (everywhere Ω)))) (L.checks s) fun c mem => by
        obtain ⟨used, allowed, holds⟩ := checks c mem
        exact ⟨used, allowed, fun more larger => (premise_everywhere ..).symm ▸ holds more larger⟩
    refine ⟨first ++ second, fun a mem => (List.mem_append.mp mem).elim (allowed a) (allowed' a), fun more larger => ?_⟩
    exact rules.rule s σ θ _ (asked more fun a mem => larger a (List.mem_append_left _ mem))
      (checked more fun a mem => larger a (List.mem_append_right _ mem))
  · rintro _ _ ⟨hs, law⟩ all
    rename_i Γ ps j
    obtain ⟨used, allowed, holds⟩ := exists_joined
      (P := fun (p : Σ bs, JudgmentAt (arities (CollectionSplices.extend cs) tests V) B (bs ++ Γ))
        (more : List (ClosedJudgment (table decl tests) B)) =>
        DerivesWith L.logic B C (E.instances decl)
          ⟨p.1 ++ Γ, (hs ++ more.map (everywhere Γ)).map (·.weaken p.1), tested p.2⟩) ps fun p mem => by
        obtain ⟨used, allowed, holds⟩ := all _ (List.mem_map_of_mem mem)
        refine ⟨used, allowed, fun more larger => ?_⟩
        have derived := holds more larger
        rw [List.map_append, List.map_map]
        rw [← List.map_congr_left fun a _ => everywhere_weaken p.1 Γ a] at derived
        exact derived
    refine ⟨used, allowed, fun more larger => further _ _ (.mk (hs ++ more.map (everywhere Γ)) law) fun p mem => ?_⟩
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
    exact holds more larger p inside
  · rintro _ _ ⟨hs, line⟩ -
    rename_i Γ j
    refine ⟨[j], fun a mem => List.mem_singleton.mp mem ▸ line, fun more larger => ?_⟩
    exact rules.hypothesis (List.mem_append_right _ (List.mem_map_of_mem (larger j List.mem_cons_self)))

/-- **Hypotheses that are lines can be left out**, when the lines are there. Other hypotheses can be added. -/
theorem lines_discharged {q : Query (table decl tests) B} (derived : DerivesWith L.logic B C (E.instances decl) q) :
    ∀ hs' : Facts (table decl tests) B q.context,
      (∀ h ∈ q.hypotheses, h ∈ hs' ∨ ∃ a, A a ∧ h = everywhere q.context a) →
        DerivesWith L.logic B C (E.instances decl ⊔ Lines A) ⟨q.context, hs', q.conclusion⟩ := by
  obtain ⟨closed, further⟩ := derivesWith_closed L.logic B C (E.instances decl ⊔ Lines A)
  have rules := (L.closed_logic B C _).mp closed
  obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ _).mp further
  -- what is known of the hypotheses stays known below further variables
  have below {Γ : List (Ty H V)} {hs hs' : Facts (table decl tests) B Γ}
      (known : ∀ h ∈ hs, h ∈ hs' ∨ ∃ a, A a ∧ h = everywhere Γ a) (bs : List (Ty H V)) :
      ∀ h ∈ hs.map (·.weaken bs), h ∈ hs'.map (·.weaken bs) ∨ ∃ a, A a ∧ h = everywhere (bs ++ Γ) a := by
    intro h mem
    obtain ⟨h, inside, rfl⟩ := List.mem_map.mp mem
    rcases known h inside with there | ⟨a, line, rfl⟩
    · exact .inl (List.mem_map_of_mem there)
    · exact .inr ⟨a, line, everywhere_weaken bs Γ a⟩
  refine derived (fun q => ∀ hs' : Facts (table decl tests) B q.context,
      (∀ h ∈ q.hypotheses, h ∈ hs' ∨ ∃ a, A a ∧ h = everywhere q.context a) →
        DerivesWith L.logic B C (E.instances decl ⊔ Lines A) ⟨q.context, hs', q.conclusion⟩)
    ((L.closed_logic B C _).mpr ⟨?_, ?_⟩) ?_
  · intro Γ hs j mem hs' known
    rcases known j mem with there | ⟨a, line, same⟩
    · exact rules.hypothesis there
    · exact (same : j = everywhere Γ a) ▸ lines _ _ (.line hs' line) fun _ none => (List.not_mem_nil none).elim
  · intro s Ω σ θ hs asks checks hs' known
    have one {bs : List (Ty H (L.Parameters s))}
        (hyps : List (JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) (L.Parameters s))
          (L.frame s) (bs ++ []))) (j) :
        ∀ h ∈ (premise σ hyps j θ hs).hypotheses, h ∈ (premise σ hyps j θ hs').hypotheses ∨
          ∃ a, A a ∧ h = everywhere (premise σ hyps j θ hs).context a := by
      intro h mem
      rcases List.mem_append.mp mem with asked | outer
      · exact .inl (List.mem_append_left _ asked)
      · exact (below known _ h outer).imp_left (List.mem_append_right _)
    exact rules.rule s σ θ hs' (fun a mem => asks a mem _ (one _ _)) fun c mem => checks c mem _ (one _ _)
  · rintro _ _ ⟨hs, law⟩ all hs' known
    refine laws _ _ (.mk hs' law) fun p mem => ?_
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
    exact all _ (List.mem_map_of_mem inside) _ (below known p.1)

/-- **A development is a list of hypotheses**: a page with the lines `A` derives a sequent exactly when the page alone
derives it from finitely many of these lines. -/
theorem derivesWith_lines_iff {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ} :
    DerivesWith L.logic B C (E.instances decl ⊔ Lines A) ⟨Γ, hs, j⟩ ↔
      ∃ used : List (ClosedJudgment (table decl tests) B),
        (∀ a ∈ used, A a) ∧
          DerivesWith L.logic B C (E.instances decl) ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ := by
  constructor
  · intro derived
    obtain ⟨used, allowed, holds⟩ := L.lines_assumed C E A derived
    exact ⟨used, allowed, holds used fun _ mem => mem⟩
  · rintro ⟨used, allowed, derived⟩
    refine L.lines_discharged C E A derived hs fun h mem => ?_
    rcases List.mem_append.mp mem with there | line
    · exact .inl there
    · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp line
      exact .inr ⟨a, allowed a inside, rfl⟩

/-! ## Theorems -/

variable (stable : E.Stable)
include stable

/-- **Hypotheses with accepted proofs can be left out**, for every checker that accepts what the page derives. -/
theorem accepted_cut {Accepted : Query (table decl tests) B → Prop}
    (same : ∀ q, Accepted q ↔ DerivesWith L.logic B C (E.instances decl) q) {Γ : List (Ty H V)}
    {hs hs' : Facts (table decl tests) B Γ} {j} (known : ∀ h ∈ hs', Accepted ⟨Γ, hs, h⟩)
    (used : Accepted ⟨Γ, hs', j⟩) : Accepted ⟨Γ, hs, j⟩ := by
  have result := L.derivesWith_cut C E stable ((same _).mp used) Γ (GuardedPremises.unit B) hs fun h mem => by
    rw [moved_unit]
    exact (same _).mp (known h mem)
  rw [moved_unit] at result
  exact (same _).mpr result

/-- A closed judgment that is derivable with the lines `A` is derivable with them in every context, under any
hypotheses. -/
theorem derivesWith_everywhere {t : ClosedJudgment (table decl tests) B}
    (proved : DerivesWith L.logic B C (E.instances decl ⊔ Lines A) ⟨[], [], t⟩) {Γ : List (Ty H V)}
    (hs : Facts (table decl tests) B Γ) :
    DerivesWith L.logic B C (E.instances decl ⊔ Lines A) ⟨Γ, hs, everywhere Γ t⟩ := by
  obtain ⟨used, allowed, derived⟩ := (L.derivesWith_lines_iff C E A).mp proved
  refine (L.derivesWith_lines_iff C E A).mpr ⟨used, allowed, ?_⟩
  have result := L.derivesWith_moved C E stable derived Γ (fun _ (v : Var [] _) => nomatch v)
    (hs ++ used.map (everywhere Γ)) fun h mem => by
      obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
      rw [moved_everywhere]
      exact List.mem_append_right _ (List.mem_map_of_mem inside)
  rwa [moved_closed] at result

/-- **A theorem adds nothing**: lines that are derivable with the lines `A` can be left out. -/
theorem theorems_add_nothing {T : ClosedJudgment (table decl tests) B → Prop}
    (proved : ∀ t, T t → DerivesWith L.logic B C (E.instances decl ⊔ Lines A) ⟨[], [], t⟩)
    (q : Query (table decl tests) B) :
    DerivesWith L.logic B C (E.instances decl ⊔ Lines fun j => A j ∨ T j) q ↔
      DerivesWith L.logic B C (E.instances decl ⊔ Lines A) q := by
  constructor <;> intro derived
  · obtain ⟨closed, further⟩ := derivesWith_closed L.logic B C (E.instances decl ⊔ Lines A)
    obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ _).mp further
    refine derived _ closed ((Instances.holds_sup _ _ _).mpr ⟨laws, ?_⟩)
    rintro _ _ ⟨hs, given | theorem_⟩ -
    · exact lines _ _ (.line hs given) fun _ none => (List.not_mem_nil none).elim
    · exact L.derivesWith_everywhere C E A stable (proved _ theorem_) hs
  · obtain ⟨closed, further⟩ := derivesWith_closed L.logic B C (E.instances decl ⊔ Lines fun j => A j ∨ T j)
    obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ _).mp further
    refine derived _ closed ((Instances.holds_sup _ _ _).mpr ⟨laws, ?_⟩)
    rintro _ _ ⟨hs, given⟩ -
    exact lines _ _ (.line hs (.inl given)) fun _ none => (List.not_mem_nil none).elim

omit stable in
/-- Theorems that are proved one after the other, the last one first: each with the lines `A` and the theorems before
it. -/
def Library : List (ClosedJudgment (table decl tests) B) → Prop
  | [] => True
  | t :: before =>
      DerivesWith L.logic B C (E.instances decl ⊔ Lines fun j => A j ∨ j ∈ before) ⟨[], [], t⟩ ∧ Library before

/-- **A library of theorems adds nothing.** What can be derived with its help can be derived without it. -/
theorem library_adds_nothing : ∀ {library : List (ClosedJudgment (table decl tests) B)},
    L.Library C E A library → ∀ q, DerivesWith L.logic B C (E.instances decl ⊔ Lines fun j => A j ∨ j ∈ library) q ↔
      DerivesWith L.logic B C (E.instances decl ⊔ Lines A) q
  | [], _, q => by
      have none : (fun j => A j ∨ j ∈ ([] : List (ClosedJudgment (table decl tests) B))) = A :=
        funext fun j => propext (or_iff_left (List.not_mem_nil (a := j)))
      rw [none]
  | t :: before, ⟨last, others⟩, q => by
      have split : (fun j => A j ∨ j ∈ t :: before) = fun j => (A j ∨ j ∈ before) ∨ j = t :=
        funext fun j => propext (by rw [List.mem_cons, or_assoc, or_comm (a := j = t)])
      rw [split]
      exact (L.theorems_add_nothing C E _ stable (fun _ same => same ▸ last) q).trans (library_adds_nothing others q)
end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
