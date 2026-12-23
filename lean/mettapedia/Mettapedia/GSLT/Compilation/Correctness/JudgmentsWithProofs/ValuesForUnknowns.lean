module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.OpenValues

/-!
# Values for the unknowns of a derivation

A derivation may contain unknowns: names of its frame, with variables of their own. It stays a derivation when they get
values, open or closed, in every context and under all hypotheses (`Page.derivesWith_supplied`).

The derivation may also use some premises as inferences (`Citing`). Then what these premises ask must be derivable at
the values that are given. The further inferences of the tests have to allow values too (`Laws.SuppliedBy`), and those
of equality do (`equality_suppliedBy`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs filled)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities change atContext)
open GuardedPremises (Local Facts Query unit empty liftCaller supply request)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith Instances derivesWith_closed)

variable {H : Sorts} {U V : Type}

/-! ## Sequents over the unknowns of a lemma -/

section Sequents
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {F G : Frame (Constructor.signature cs V)}
  {Ω : List (Ty H V)} (η : OpenAssignment F.arity G.arity Ω)

/-- **The sequents over the unknowns of a lemma that hold at the values `η`**, where a caller has the hypotheses `hs`:
in every context in which these hypotheses are given, whatever the variables of the sequent stand for. -/
def Supplied (hs : Facts rs G Ω) (D : Query rs G → Prop) (q : Query rs F) : Prop :=
  ∀ {Δ : List (Ty H V)} (ρ : Local G Ω Δ) (κ : Local G q.context Δ) (hs' : Facts rs G Δ),
    (∀ h ∈ q.hypotheses, supply η ρ κ h ∈ hs') → (∀ h ∈ hs, moved ρ h ∈ hs') →
      D ⟨Δ, hs', supply η ρ κ q.conclusion⟩

/-- A substitution below new variables that does not use them. -/
theorem moved_weakenSub {Δ : List (Ty H V)} (ρ : Local G Ω Δ) (bs : List (Ty H V))
    (h : JudgmentAt (arities cs rs V) G Ω) :
    moved (weakenSub (S := ParameterTerms cs G) bs ρ) h = (moved ρ h).weaken bs :=
  ((weaken_eq bs (moved ρ h)).trans (renamed_moved ρ _ h)).symm

/-- A set of sequents in which a hypothesis need not be assumed if it is derivable. -/
def Cut (D : Query rs G → Prop) : Prop :=
  ∀ {Γ Δ : List (Ty H V)} (μ : Local G Γ Δ) {hs : Facts rs G Γ} {hs' : Facts rs G Δ} {j}, D ⟨Γ, hs, j⟩ →
    (∀ h ∈ hs, D ⟨Δ, hs', moved μ h⟩) → D ⟨Δ, hs', moved μ j⟩

/-- **Premises that can be used as inferences**: at any values of its binders, a premise gives its judgment from its
hypotheses. -/
inductive Citing (P : HypotheticalPremise (arities cs rs V) F [] → Prop) : Instances rs F
  | use {p : HypotheticalPremise (arities cs rs V) F []} (mem : P p) {Γ : List (Ty H V)}
      (δ : Local F (p.binders ++ []) Γ) (hs : Facts rs F Γ) :
      Citing P (p.hypotheses.map fun h => ⟨Γ, hs, moved δ h⟩) ⟨Γ, hs, moved δ p.judgment⟩

/-- **What a lemma asks can be used in its derivation**, if it is derivable at the values that are supplied. -/
theorem citing_supplied {P : HypotheticalPremise (arities cs rs V) F [] → Prop} {hs : Facts rs G Ω}
    {D : Query rs G → Prop} (cut : Cut D)
    (hypothesis : ∀ {Γ : List (Ty H V)} {hs : Facts rs G Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩)
    (known : ∀ p, P p → D (request η (unit G) (empty G) hs p)) : (Citing P).Holds (Supplied η hs D) := by
  rintro _ _ @⟨p, mem, Γ, δ, hs₀⟩ all Δ ρ κ hs' given caller
  have result := cut (suppliedAtBinders η ρ κ δ) (hs' := hs') (known p mem) fun h inside => by
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      exact cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (moved_supplied η ρ κ δ k).symm)
        (all _ (List.mem_map_of_mem there) ρ κ hs' given caller)
    · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      exact cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (moved_supplied_weaken η ρ κ δ k).symm)
        (hypothesis (caller k there))
  exact cast (congrArg (fun j => D ⟨Δ, hs', j⟩) (moved_supplied η ρ κ δ p.judgment)) result
end Sequents

/-! ## The inferences of a page -/

section Pages
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {F G : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Ω : List (Ty H V)}
  (η : OpenAssignment F.arity G.arity Ω)

/-- **An instance of an inference stays one when the unknowns in it get values.** -/
theorem Page.closed_supplied (L : Page cs decl tests) {hs : Facts (table decl tests) G Ω}
    {D : Query (table decl tests) G → Prop} (closed : L.Closed G D) : L.Closed F (Supplied η hs D) where
  hypothesis mem := fun _ _ _ given _ => closed.hypothesis (given _ mem)
  rule s Γ σ θ hs₀ asks checks := fun {Δ} ρ κ hs' given caller => by
    have one {bs : List (Ty H (L.Parameters s))} (hyps j)
        (known : Supplied η hs D (premise (rs := table decl tests) (A := L.frame s) (bs := bs) σ hyps j θ hs₀)) :
        D (premise σ hyps j (filled η ρ κ θ) hs') := by
      have derived := known (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) G) (bs.map (Ty.subst σ)) ρ)
        (liftSub κ (bs.map (Ty.subst σ))) (premise σ hyps j (filled η ρ κ θ) hs').hypotheses
        (fun h mem => by
          rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
            exact List.mem_append_left _ (List.mem_map.mpr ⟨k, inside, (supply_read η σ θ ρ κ bs k).symm⟩)
          · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
            exact List.mem_append_right _ (List.mem_map.mpr
              ⟨_, given k inside, (supply_weaken η ρ κ (bs.map (Ty.subst σ)) k).symm⟩))
        fun h mem => List.mem_append_right _ (List.mem_map.mpr ⟨_, caller h mem, (moved_weakenSub ρ _ h).symm⟩)
      exact cast (congrArg (fun j' => D ⟨_, (premise σ hyps j (filled η ρ κ θ) hs').hypotheses, j'⟩)
        (supply_read η σ θ ρ κ bs j)) derived
    have made := closed.rule s σ (filled η ρ κ θ) hs' (fun a mem => one _ _ (asks a mem))
      fun c mem => one _ _ (checks c mem)
    exact cast (congrArg (fun j' => D ⟨Δ, hs', j'⟩) (supply_answer η σ θ ρ κ (L.conclusion s)).symm) made

/-! ## The inferences of the tests -/

/-- **The inferences `E`, read at the values `η`, follow from the inferences `E'`.** -/
def Laws.SuppliedBy (E : Laws tests F) (E' : Laws tests G) (decl : Schemes H Relation) : Prop :=
  ∀ D : Query (table decl tests) G → Prop, (E'.instances decl).Holds D → Substitutive D →
    ∀ {Γ : List (Ty H V)} {ps j}, E Γ ps j → ∀ {Δ : List (Ty H V)} (ρ : Local G Ω Δ) (κ : Local G Γ Δ)
      (hs : Facts (table decl tests) G Δ),
      (∀ p ∈ ps, D ⟨p.1 ++ Δ, hs.map (·.weaken p.1), tested (supply η
        (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) G) p.1 ρ) (liftSub κ p.1) p.2)⟩) →
        D ⟨Δ, hs, tested (supply η ρ κ j)⟩

theorem noLaws_suppliedBy : (noLaws tests).SuppliedBy η (noLaws tests) decl := fun _ _ _ _ _ _ law => law.elim

/-- An equation is read at the values of its two sides. -/
theorem supply_equal {Γ Δ : List (Ty H V)} (ρ : Local G Ω Δ) (κ : Local G Γ Δ) {s : Ty H V}
    (l r : Term (ParameterTerms (CollectionSplices.extend cs) F) Γ s) :
    supply η ρ κ (equal l r) = equal (act η ρ κ l) (act η ρ κ r) :=
  congrArg (fun ρ' => equal (act η ρ' κ l) (act η ρ' κ r)) (ContextualAssignment.weakenSub_nil ρ)

/-- Below no new variables nothing changes. -/
theorem supply_equal_nil {Γ Δ : List (Ty H V)} (ρ : Local G Ω Δ) (κ : Local G Γ Δ) {s : Ty H V}
    (l r : Term (ParameterTerms (CollectionSplices.extend cs) F) Γ s) :
    supply η (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) G) [] ρ) (liftSub κ []) (equal l r) =
      equal (act η ρ κ l) (act η ρ κ r) :=
  (congrArg (fun ρ' => supply η ρ' κ (equal l r)) (ContextualAssignment.weakenSub_nil ρ)).trans (supply_equal η ρ κ l r)

theorem places_supply {Γ Δ : List (Ty H V)} (ρ : Local G Ω Δ) (κ : Local G Γ Δ) :
    ∀ {ps : List (List (Ty H V) × Ty H V)} (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) F) ps Γ),
    places (cs := cs) (B := G) (actArgs η ρ κ xs) (actArgs η ρ κ ys) = (places xs ys).map fun p => ⟨p.1, supply η
      (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) G) p.1 ρ) (liftSub κ p.1) p.2⟩
  | _, .nil, .nil => rfl
  | _, .cons (bs := bs) x xs, .cons y ys => congrArg₂ List.cons
    (congrArg (Sigma.mk bs) (supply_equal η _ _ x y).symm) (places_supply ρ κ xs ys)

/-- Joined substitutions have equal values if their first parts have. -/
theorem joinSub_same {D : Query (table decl (claims H)) G → Prop} (equal_terms : Congruent D) {Δ : List (Ty H V)}
    {hs : Facts (table decl (claims H)) G Δ} (ρ : Local G Ω Δ) : ∀ {bs : List (Ty H V)} (f f' : Local G bs Δ),
    (∀ s v, D ⟨Δ, hs, tested (equal (f s v) (f' s v))⟩) → ∀ s v, D ⟨Δ, hs, tested (equal
      (joinSub (S := ParameterTerms (CollectionSplices.extend cs) G) f ρ s v)
      (joinSub (S := ParameterTerms (CollectionSplices.extend cs) G) f' ρ s v))⟩
  | [], _, _, _ => fun s v => equal_terms.refl hs (ρ s v)
  | _ :: _, f, f', same => fun s v => match v with
    | .zero => same _ .zero
    | .succ w => joinSub_same equal_terms ρ (fun r v => f r (.succ v)) (fun r v => f' r (.succ v))
        (fun r v => same r (.succ v)) s w

/-- **The inferences of equality are read as consequences of the inferences of equality.** For an unknown with
arguments, equal arguments are substituted in its value. -/
theorem equality_suppliedBy : (equality (cs := cs) (B := F)).SuppliedBy η (equality (B := G)) decl := by
  intro D laws substitutive Γ ps j law Δ ρ κ hs all
  have equal_terms : Congruent D := ⟨laws, substitutive⟩
  have here {u : Ty H V} (l r : Term (ParameterTerms (CollectionSplices.extend cs) F) Γ u)
      (known : D ⟨[] ++ Δ, hs.map (·.weaken []), tested (supply η
        (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) G) [] ρ) (liftSub κ []) (equal l r))⟩) :
      D ⟨[] ++ Δ, hs.map (·.weaken []), tested (equal (act η ρ κ l) (act η ρ κ r))⟩ :=
    supply_equal_nil η ρ κ l r ▸ known
  cases law with
  | refl t =>
    rw [supply_equal]
    exact equal_terms.refl hs _
  | symm l r =>
    rw [supply_equal]
    exact Laws.instances.apply laws (.symm (act η ρ κ l) (act η ρ κ r)) hs
      (List.forall_mem_singleton.mpr (here l r (all _ List.mem_cons_self)))
  | trans l m r =>
    obtain ⟨first, second⟩ := List.forall_mem_cons.mp all
    rw [supply_equal]
    exact Laws.instances.apply laws (.trans (act η ρ κ l) (act η ρ κ m) (act η ρ κ r)) hs (List.forall_mem_cons.mpr
      ⟨here l m first, List.forall_mem_singleton.mpr (here m r (second _ List.mem_cons_self))⟩)
  | congr o xs ys =>
    have asked : ∀ p ∈ places (cs := cs) (B := G) (actArgs η ρ κ xs) (actArgs η ρ κ ys),
        D ⟨p.1 ++ Δ, hs.map (·.weaken p.1), tested p.2⟩ := by
      rw [places_supply η ρ κ xs ys]
      exact List.forall_mem_map.mpr all
    rw [supply_equal]
    match o, xs, ys, asked with
    | .inl o, _, _, asked => exact equal_terms.congr (.inl o) _ _ asked
    | .inr (.mk n), _, _, asked =>
      exact bind_same equal_terms (joinSub_same equal_terms ρ _ _ (argsToSub_same _ _ asked)) (η n)

/-! ## A lemma at values of its unknowns -/

variable [DecidableEq V] (L : Page cs decl tests) (C : GuardedPremises.Interpretation F)
  (C' : GuardedPremises.Interpretation G) {E : Laws tests F} {E' : Laws tests G}

/-- Derivations with the lines of a library allow cuts. -/
theorem Page.derivesWith_cuts (stable : E'.Stable) (A : ClosedJudgment (table decl tests) G → Prop) :
    Cut (DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A)) := fun {_ _} μ {hs _ _} derived known =>
  L.derivesWith_lines_cut C' stable A (hs := hs.map (moved μ)) (List.forall_mem_map.mpr known)
    (L.derivesWith_substitutive C' stable A μ derived fun _ mem => List.mem_map_of_mem mem)

/-- **A lemma holds at all values of its unknowns.** Let `j` be derivable over the unknowns of a lemma, where its
premises can be used as inferences. If the premises are derivable at the values `η`, then so is `j`. -/
theorem Page.derivesWith_supplied (stable : E'.Stable) (laws : E.SuppliedBy η E' decl)
    {A : ClosedJudgment (table decl tests) G → Prop}
    {P : HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) V) F [] → Prop}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) F []}
    (derived : DerivesWith L.logic F C (E.instances decl ⊔ Citing P) ⟨[], [], j⟩) (hs : Facts (table decl tests) G Ω)
    (known : ∀ p, P p → DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A) (request η (unit G) (empty G) hs p)) :
    DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A) ⟨Ω, hs, supply η (unit G) (empty G) j⟩ := by
  obtain ⟨closed, further⟩ := derivesWith_closed L.logic G C' (E'.instances decl ⊔ Lines A)
  have rules := (L.closed_logic G C' _).mp closed
  refine derived (Supplied η hs (DerivesWith L.logic G C' (E'.instances decl ⊔ Lines A)))
    ((L.closed_logic F C _).mpr (L.closed_supplied η rules)) ((Instances.holds_sup _ _ _).mpr ⟨?_, ?_⟩)
    (unit G) (empty G) hs (fun _ none => (List.not_mem_nil none).elim) fun h mem => (moved_unit h).symm ▸ mem
  · rintro _ _ @⟨Γ, hs₀, ps, j, law⟩ all Δ ρ κ hs' given caller
    refine laws _ ((Instances.holds_sup _ _ _).mp further).1 (L.derivesWith_substitutive C' stable A) law ρ κ hs'
      fun p mem => ?_
    refine all _ (List.mem_map_of_mem mem) (weakenSub (S := ParameterTerms (CollectionSplices.extend cs) G) p.1 ρ)
      (liftSub κ p.1) (hs'.map (·.weaken p.1)) (fun h inside => ?_) fun h inside => ?_
    · obtain ⟨k, there, rfl⟩ := List.mem_map.mp inside
      exact List.mem_map.mpr ⟨_, given k there, (supply_weaken η ρ κ p.1 k).symm⟩
    · exact List.mem_map.mpr ⟨_, caller h inside, (moved_weakenSub ρ p.1 h).symm⟩
  · exact citing_supplied η (L.derivesWith_cuts C' stable A) rules.hypothesis known
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
