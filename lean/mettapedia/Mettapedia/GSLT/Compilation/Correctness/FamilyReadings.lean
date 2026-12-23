module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedFamilies
public import Mettapedia.Tools.KernelReflexivity

/-!
# The inferences of a definition, as they are read

A definition with sort parameters derives the least set of sequents that contains the hypotheses and is
closed under its sites, the well-formed choices of sort arguments at each inference. Each position has at
most one such choice (`reading_site`), so the sites can be computed: `readings` lists the inferences with
their unknowns, premises and conclusion. `derives_iff_readings` describes the derivable sequents by this
list. A proof about a page then concerns the inferences written on it.

The last two sections carry out an inference at chosen sorts and terms: how an unknown is used, without
arguments, at a term, at the variable of a binder and below a binder, and which sequents the premises and
the conclusion become.
-/

@[expose] public section

set_option autoImplicit false

/-! ## A judgment with its sorts changed -/

namespace Mettapedia.GSLT.Compilation.Correctness.SortInstantiation
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)

variable {H : Sorts} {V W : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}
  (σ : V → Ty H W) {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}

/-- The sorts of a judgment changed by the strict action on terms. -/
def strictAt (j : JudgmentAt (arities cs rs V) B Γ) :
    JudgmentAt (arities cs rs W) ((change cs rs σ).frame B) (Γ.map (Ty.subst σ)) :=
  ⟨j.head.subst σ, castArgsArity
    (T := ContextualFamily.signature (Constructor.signature cs W)
      ((Constructor.change cs σ).toDerived.mapDeclaration B.arity))
    (Occurrence.arity_subst Relation.fields σ j.head).symm
    (mapArgs ((Constructor.change cs σ).withFamily B.arity) (mapVar (Ty.subst σ)) j.arguments)⟩

theorem atContext_strict (j : JudgmentAt (arities cs rs V) B Γ) : atContext σ j = strictAt σ j := by
  apply contextual_injective
  exact TheoryMaps.JudgmentMap.strict_judgment (Constructor.change cs σ) (Occurrence.subst σ)
    (fun o => (Occurrence.arity_subst Relation.fields σ o).symm) (contextual j)

/-- The sorts of a premise changed by the strict action on terms. -/
def strictUnder (p : HypotheticalPremise (arities cs rs V) B Γ) :
    HypotheticalPremise (arities cs rs W) ((change cs rs σ).frame B) (Γ.map (Ty.subst σ)) :=
  let castScope := fun (j : JudgmentAt (arities cs rs V) B (p.binders ++ Γ)) =>
    (List.map_append (f := Ty.subst σ) (l₁ := p.binders) (l₂ := Γ)) ▸ strictAt σ j
  .mk (p.binders.map (Ty.subst σ)) (p.hypotheses.map castScope) (castScope p.judgment)

theorem under_strict (p : HypotheticalPremise (arities cs rs V) B Γ) : under σ p = strictUnder σ p := by
  simp only [under, strictUnder, atContext_strict]

end Mettapedia.GSLT.Compilation.Correctness.SortInstantiation

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations arities frame)
open GuardedPremises (Query Facts Requires supply unit empty)
open SortInstantiation (atContext)

variable {H : Sorts} {V : Type}

/-- An inference as it is read: its sort parameters, the scope of its unknowns, its premises and
its conclusion. -/
structure Reading (d : Declarations H) where
  names : List String
  scope : ParametricSource.Environment d (Parameter names)
  body : ParametricSource.RuleBody scope

/-- The reading of the inference at one position, with its sort arguments found by the reader. -/
def reading (d : Declarations H) (i : Position d) : Except String (Reading d) := do
  let ts ← ParametricSource.choices (← SortInference.constraints d (d.rules.get i).body)
  return ⟨_, Scope d i ts, ← validate d i ts⟩

/-- The inferences of a definition, read in their order. -/
def readings (d : Declarations H) : Except String (List (Reading d)) :=
  (List.finRange d.rules.length).mapM (reading d)

variable {d : Declarations H}

/-- **An inference holds of a predicate on sequents**: whatever sorts and terms are supplied for its
parameters and unknowns, in whatever context, the predicate passes from the premises to the
conclusion. -/
def Reading.Holds [DecidableEq V] (r : Reading d) (B : Frame (objects d V))
    (C : GuardedPremises.Interpretation B) (D : Query (relations d) B → Prop) : Prop :=
  ∀ (Ω : List (Ty H V)) (σ : Parameter r.names → Ty H V)
    (θ : OpenAssignment ((SortInstantiation.change (constructors d) (relations d) σ).frame
      (frame r.scope)).arity B.arity Ω) (hs : Facts (relations d) B Ω),
    (∀ p ∈ r.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ r.body.2)⟩

/-- What a site of the definition contributes. -/
def Site.reading (s : Site d) : Reading d := ⟨_, Scope d s.position s.arguments, s.body⟩

/-- **The reading of an inference is the only one**: each site of the definition carries the reading
found at its position. -/
theorem reading_site (s : Site d) {r : Reading d}
    (read : FamilyFormation.reading d s.position = .ok r) : s.reading = r := by
  obtain ⟨i, ts, body, checked⟩ := s
  obtain ⟨⟨p, hp, solved⟩, _⟩ := (validate_iff d i ts body).mp checked
  simp only [FamilyFormation.reading, hp, bind, Except.bind] at read
  cases proposed : ParametricSource.choices p with
  | error msg => rw [proposed] at read; contradiction
  | ok us =>
    obtain rfl := proposal_eq proposed solved
    simp only [proposed, checked] at read
    exact Except.ok.inj read

theorem site_of_reading {i : Position d} {r : Reading d}
    (read : FamilyFormation.reading d i = .ok r) : ∃ s : Site d, s.reading = r := by
  unfold FamilyFormation.reading at read
  cases hp : SortInference.constraints d (d.rules.get i).body with
  | error msg => rw [hp] at read; contradiction
  | ok p =>
    simp only [hp, bind, Except.bind] at read
    cases proposed : ParametricSource.choices p with
    | error msg => rw [proposed] at read; contradiction
    | ok ts =>
      simp only [proposed] at read
      cases checked : validate d i ts with
      | error msg => rw [checked] at read; contradiction
      | ok body =>
        simp only [checked] at read
        exact ⟨⟨i, ts, body, checked⟩, Except.ok.inj read⟩

/-- **A predicate is closed under a definition exactly when it contains the hypotheses and each
inference holds of it.** -/
theorem closed_iff_readings [DecidableEq V] {rs : List (Reading d)} (read : readings d = .ok rs)
    (B : Frame (objects d V)) (C : GuardedPremises.Interpretation B)
    (D : Query (relations d) B → Prop) :
    ClosedOf (reconstructed d) B C (fun _ _ => True) D ↔
      (∀ {Γ} {hs : Facts (relations d) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧
        ∀ r ∈ rs, r.Holds B C D := by
  have all := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp read)
  constructor
  · intro closed
    refine ⟨closed.hypothesis, fun r mem => ?_⟩
    obtain ⟨n, rfl⟩ := List.mem_iff_get.mp mem
    obtain ⟨s, found⟩ := site_of_reading (all.2 n (all.1.symm ▸ n.isLt) n.isLt)
    rw [← found]
    exact fun Ω σ θ hs => closed.rule s Ω trivial σ θ hs
  · rintro ⟨hypothesis, inferences⟩
    refine ⟨hypothesis, fun s Ω _ σ θ hs => ?_⟩
    have inside : s.position.val < (List.finRange d.rules.length).length := by simp
    have found := all.2 s.position.val inside (all.1 ▸ inside)
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at found
    have holds := inferences _ (List.getElem_mem (all.1 ▸ inside))
    rw [← reading_site s found] at holds
    exact holds Ω σ θ hs

/-- Derivability of a sequent, by the inferences as they are read. -/
theorem derives_iff_readings [DecidableEq V] {rs : List (Reading d)} (read : readings d = .ok rs)
    (B : Frame (objects d V)) (C : GuardedPremises.Interpretation B)
    (q : Query (relations d) B) :
    Derives d B C q ↔ ∀ D : Query (relations d) B → Prop,
      (∀ {Γ} {hs : Facts (relations d) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) →
        (∀ r ∈ rs, r.Holds B C D) → D q := by
  constructor
  · intro derived D hypothesis inferences
    exact derived D ((closed_iff_readings read B C D).mpr ⟨hypothesis, inferences⟩)
  · intro least D closed
    obtain ⟨hypothesis, inferences⟩ := (closed_iff_readings read B C D).mp closed
    exact least D hypothesis inferences

/-! ## Uses of an unknown -/

section
variable {cs : Schemes H Constructor} {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}
open Mettapedia.OSLF.Binding (Term Args argsToSub inst bind_id)
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)

/-- An unknown without arguments is used as it is supplied. -/
theorem used {b : Ty H V} (t : Term (ParametricSource.ParameterTerms cs B) Ω b) :
    Mettapedia.OSLF.Binding.bind (joinSub (dependencies := []) (argsToSub (S := ParametricSource.ParameterTerms cs B) .nil)
      (unit (Δ := Ω) B)) t = t :=
  bind_id t

/-- An unknown with one argument, used at a term. -/
theorem used_at {a b : Ty H V} (x : Term (ParametricSource.ParameterTerms cs B) Ω a)
    (t : Term (ParametricSource.ParameterTerms cs B) ([a] ++ Ω) b) :
    Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a])
      (argsToSub (S := ParametricSource.ParameterTerms cs B) (bs := [a]) (.cons (bs := []) x .nil))
      (unit (Δ := Ω) B)) t = inst (S := ParametricSource.ParameterTerms cs B) (Γ := Ω) t x := by
  refine congrArg (fun κ => Mettapedia.OSLF.Binding.bind κ t) ?_
  funext s v
  cases v <;> rfl

/-- An unknown with one argument, used at the variable that a binder introduces. -/
theorem used_zero {a b : Ty H V}
    (t : Term (ParametricSource.ParameterTerms cs B) ([a] ++ Ω) b) :
    Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a])
      (argsToSub (S := ParametricSource.ParameterTerms cs B) (bs := [a]) (.cons (bs := []) (.var .zero) .nil))
      (GuardedPremises.liftCaller [a] (unit (Δ := Ω) B))) t = t := by
  refine Eq.trans (congrArg (fun κ => Mettapedia.OSLF.Binding.bind κ t) ?_) (bind_id t)
  funext s v
  cases v <;> rfl

/-- An unknown without arguments, used below a binder. -/
theorem used_below {a b : Ty H V}
    (t : Term (ParametricSource.ParameterTerms cs B) Ω b) :
    Mettapedia.OSLF.Binding.bind (joinSub (dependencies := []) (argsToSub (S := ParametricSource.ParameterTerms cs B) .nil)
      (GuardedPremises.liftCaller [a] (unit (Δ := Ω) B))) t =
      Mettapedia.OSLF.Binding.rename (fun _ v => Mettapedia.OSLF.Binding.weakenVar [a] v) t := by
  exact Mettapedia.OSLF.Binding.bind_var_eq_rename _ _
end

/-! ## An inference at chosen sorts and terms

Supplying an inference is a change of sorts followed by a substitution. The kernel computes the sequent
that results. What the computation leaves is named here: an unknown under the substitution of its arguments,
and the hypotheses under an empty weakening. -/

/-- Close an equation by reflexivity; the comparison is left to the kernel. -/
elab "kernel_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => do
  let t ← Lean.instantiateMVars (← g.getType)
  let some (α, a, _) := t.eq? | throwError "not an equation"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (.const ``Eq.refl [u]) α a)
  return []

/-- A term read at another type; that the two types agree is left to the kernel. -/
elab "kernel! " t:term : term <= type => do
  let e ← Lean.Elab.Term.elabTermAndSynthesize t none
  Lean.Meta.mkExpectedTypeHint e type

/-- Values for one, two, three or four unknowns. -/
def one {P : Fin 1 → Type} (x : P 0) : ∀ i, P i := fun | 0 => x
def two {P : Fin 2 → Type} (x : P 0) (y : P 1) : ∀ i, P i := fun | 0 => x | 1 => y
def three {P : Fin 3 → Type} (x : P 0) (y : P 1) (z : P 2) : ∀ i, P i := fun | 0 => x | 1 => y | 2 => z
def four {P : Fin 4 → Type} (x : P 0) (y : P 1) (z : P 2) (u : P 3) : ∀ i, P i :=
  fun | 0 => x | 1 => y | 2 => z | 3 => u

section
variable {α : Type} {P : α → Prop} {a b c : α}
theorem forall_nil : (∀ p ∈ ([] : List α), P p) ↔ True := by simp
theorem forall_one : (∀ p ∈ [a], P p) ↔ P a := by simp
theorem forall_two : (∀ p ∈ [a, b], P p) ↔ P a ∧ P b := by simp
theorem forall_three : (∀ p ∈ [a, b, c], P p) ↔ P a ∧ P b ∧ P c := by simp
end

section
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
  {Ω : List (Ty H V)}
open Mettapedia.OSLF.Binding (Term argsToSub inst weaken)
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open ParametricSource (ParameterTerms)

/-- An unknown without arguments, as the conclusion of an inference uses it. -/
def written {b : Ty H V} (t : Term (ParameterTerms cs B) Ω b) : Term (ParameterTerms cs B) Ω b :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [])
    (argsToSub (S := ParameterTerms cs B) .nil) (unit (Δ := Ω) B)) t

@[simp] theorem written_eq {b : Ty H V} (t : Term (ParameterTerms cs B) Ω b) : written t = t := used t

/-- An unknown with one argument, applied to a term. -/
def writtenAt {a b : Ty H V} (x : Term (ParameterTerms cs B) Ω a) (t : Term (ParameterTerms cs B) (a :: Ω) b) :
    Term (ParameterTerms cs B) Ω b :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a])
    (argsToSub (S := ParameterTerms cs B) (bs := [a]) (.cons (bs := []) x .nil))
    (unit (Δ := Ω) B)) (show Term (ParameterTerms cs B) ([a] ++ Ω) b from t)

theorem writtenAt_eq {a b : Ty H V} (x : Term (ParameterTerms cs B) Ω a)
    (t : Term (ParameterTerms cs B) (a :: Ω) b) :
    writtenAt x t = inst (S := ParameterTerms cs B) t x := used_at x t

/-- An unknown with one argument, applied to the variable of the binder that it stands under. -/
def writtenAtVar {a b : Ty H V} (t : Term (ParameterTerms cs B) (a :: Ω) b) :
    Term (ParameterTerms cs B) (a :: Ω) b :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a])
    (argsToSub (S := ParameterTerms cs B) (bs := [a]) (.cons (bs := []) (.var .zero) .nil))
    (GuardedPremises.liftCaller [a] (unit (Δ := Ω) B))) (show Term (ParameterTerms cs B) ([a] ++ Ω) b from t)

theorem writtenAtVar_eq {a b : Ty H V} (t : Term (ParameterTerms cs B) (a :: Ω) b) :
    writtenAtVar t = t := used_zero t

/-- An unknown without arguments, below a binder. -/
def writtenBelow (a : Ty H V) {b : Ty H V} (t : Term (ParameterTerms cs B) Ω b) :
    Term (ParameterTerms cs B) (a :: Ω) b :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [])
    (argsToSub (S := ParameterTerms cs B) .nil)
    (GuardedPremises.liftCaller [a] (unit (Δ := Ω) B))) t

theorem writtenBelow_eq (a : Ty H V) {b : Ty H V} (t : Term (ParameterTerms cs B) Ω b) :
    writtenBelow a t = weaken (S := ParameterTerms cs B) t := used_below t

/-- The hypotheses of a premise without binders, before their empty weakening is carried out. -/
def writtenHyps (hs : Facts rs B Ω) : Facts rs B Ω := hs.map (·.weaken [])

@[simp] theorem writtenHyps_eq (hs : Facts rs B Ω) : writtenHyps hs = hs := by
  refine (List.map_congr_left fun j _ => ?_).trans (List.map_id hs)
  exact congrArg (HypotheticalJudgments.JudgmentAt.mk j.head) (Mettapedia.OSLF.Binding.renameArgs_id j.arguments)

/-- The hypotheses below a new variable. -/
def below (a : Ty H V) (hs : Facts rs B Ω) : Facts rs B (a :: Ω) :=
  hs.map fun j => show HypotheticalJudgments.JudgmentAt (SortInstantiation.arities cs rs V) B ([a] ++ Ω)
    from j.weaken [a]

theorem query {hs hs' : Facts rs B Ω} {j j' : HypotheticalJudgments.JudgmentAt (SortInstantiation.arities cs rs V) B Ω}
    (h : hs = hs') (e : j = j') : (⟨Ω, hs, j⟩ : Query rs B) = ⟨Ω, hs', j'⟩ := by rw [h, e]
end

section
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {U : Type}
  {F : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Ω : List (Ty H V)}
  {D : Query rs B → Prop} (σ : U → Ty H V)
  (θ : OpenAssignment ((SortInstantiation.change (CollectionSplices.extend cs) rs σ).frame F).arity B.arity Ω)
  (hs : Facts rs B Ω)
open SortInstantiation (strictAt strictUnder atContext_strict under_strict arities)

/-- The conclusion of an inference, once its sorts and terms are supplied. -/
theorem conclusion_strict (p : HypotheticalJudgments.JudgmentAt (arities (CollectionSplices.extend cs) rs U) F [])
    {j : HypotheticalJudgments.JudgmentAt (arities (CollectionSplices.extend cs) rs V) B Ω}
    (same : supply θ (unit B) (empty B) (strictAt σ p) = j) :
    D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ p)⟩ ↔ D ⟨Ω, hs, j⟩ := by
  subst same
  exact iff_of_eq (congrArg (fun j => D ⟨Ω, hs, supply θ (unit B) (empty B) j⟩) (atContext_strict σ p))

/-- A premise of an inference, once its sorts and terms are supplied. -/
theorem premise_strict [DecidableEq V] {C : GuardedPremises.Interpretation B}
    (q : HypotheticalJudgments.HypotheticalPremise (arities (CollectionSplices.extend cs) rs U) F [])
    {s : Query rs B} (same : GuardedPremises.request θ (unit B) (empty B) hs (strictUnder σ q) = s) :
    Requires C σ θ D (.claim q) (unit B) (empty B) hs ↔ D s := by
  subst same
  exact iff_of_eq (congrArg (fun q => D (GuardedPremises.request θ (unit B) (empty B) hs q)) (under_strict σ q))
end

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
