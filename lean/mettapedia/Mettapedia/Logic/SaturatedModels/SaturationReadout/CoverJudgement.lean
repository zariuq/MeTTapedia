module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.TemplateRoutes

/-!
# The cover judgement of `relay/Cover.module` and `relay/cover.tcalc`, interpreted

The theory has the judgements `holds b a` (from a checked branch report, closed under disjunction),
`covers bs`, `every obs bs` with an observer `obs`, a context with a hole for the branch, `entailed obs`,
`implies obs obs'` for an arbitrary branch, and `transported obs obs'`. Here they are inductive families with one
constructor per rule; the observer is a Lean function, the theory's capture-avoiding application is
application, and a premise under a fresh branch name with a local assumption is a function from a branch and
a proof.

`Holds.sound`, `Covers.sound`, `Every.sound`, `Entailed.sound` and `Transported.sound` interpret the
constructors in the models of `routes.p` (`TemplateRoutes`): a reported atom holds in every model of its
branch, the reported branches cover all models, and an observed atom true on every branch of a cover is true
in every model. The evidence printed for a question is translated into a term of these families by
`relay/evidence_to_lean.py` (`Validation/.../CoverRun*.lean`), where the kernel checks it against the
conclusion the receiver fixed. `oddz_not_entailed`: no evidence proves the stronger claim for `odd(z)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

/-- The two branches of `routes.p` that remain. -/
inductive Branch where
  | route_a
  | route_b
  deriving DecidableEq

/-- The reported atoms and their disjunctions. -/
inductive Fact where
  | fire
  | oddz
  | even1
  | or (f g : Fact)
  deriving DecidableEq

/-- An observation: a fact at a branch, as `(at b f)` in tcalc. -/
abbrev At := Branch × Fact

/-- `holds`: what the checked branch reports established. -/
inductive Holds : Branch → At → Prop where
  | a_fire : Holds .route_a (.route_a, .fire)
  | b_fire : Holds .route_b (.route_b, .fire)
  | a_oddz : Holds .route_a (.route_a, .oddz)
  | b_even1 : Holds .route_b (.route_b, .even1)
  | or_left {b : Branch} {f : Fact} (g : Fact) : Holds b (b, f) → Holds b (b, .or f g)
  | or_right {b : Branch} (f : Fact) {g : Fact} : Holds b (b, g) → Holds b (b, .or f g)

/-- `covers`: the reported cover. -/
inductive Covers : List Branch → Prop where
  | cover_routes : Covers [.route_a, .route_b]

/-- `every`: an observer holds on each branch of a list. -/
inductive Every : (Branch → At) → List Branch → Prop where
  | every_nil (obs : Branch → At) : Every obs []
  | every_cons (obs : Branch → At) (b : Branch) (rest : List Branch) :
      Holds b (obs b) → Every obs rest → Every obs (b :: rest)

/-- `entailed`: by cases over a cover. -/
inductive Entailed : (Branch → At) → Prop where
  | by_cases (obs : Branch → At) (bs : List Branch) : Covers bs → Every obs bs → Entailed obs

/-- `implies`: one observer gives another on an arbitrary branch. -/
inductive Implies : (Branch → At) → (Branch → At) → Prop where
  | under (obs obs' : Branch → At) : (∀ b, Holds b (obs b) → Holds b (obs' b)) → Implies obs obs'

/-- `transported`: an entailed observer carried along an implication, without a new case split. -/
inductive Transported : (Branch → At) → (Branch → At) → Prop where
  | transport (obs obs' : Branch → At) : Entailed obs → Implies obs obs' → Transported obs obs'

/-! ## Interpretation in the models of `routes.p` -/

/-- A branch as a class of models. -/
def Branch.models : Branch → RStr → Prop
  | .route_a => routeA
  | .route_b => routeB

/-- A fact in a model. -/
def Fact.holds : Fact → RStr → Prop
  | .fire => fun M => M.fire
  | .oddz => fun M => M.odd M.z
  | .even1 => fun M => M.even (M.s M.z)
  | .or f g => fun M => f.holds M ∨ g.holds M

/-- An observation at branch `b`: the fact holds in every model of `b`. -/
def At.Valid (o : At) : Prop := ∀ M, o.1.models M → o.2.holds M

theorem Holds.sound {b : Branch} {o : At} (h : Holds b o) : o.1 = b ∧ o.Valid := by
  induction h with
  | a_fire => exact ⟨rfl, fun M hM => fire_by_cases M hM.1⟩
  | b_fire => exact ⟨rfl, fun M hM => fire_by_cases M hM.1⟩
  | a_oddz => exact ⟨rfl, fun M hM => hM.1.2.2.2.1 hM.2⟩
  | b_even1 => exact ⟨rfl, fun M hM => hM.1.2.2.2.2 hM.2⟩
  | or_left _ _ ih => exact ⟨rfl, fun M hM => Or.inl (ih.2 M hM)⟩
  | or_right _ _ ih => exact ⟨rfl, fun M hM => Or.inr (ih.2 M hM)⟩

theorem Covers.sound {bs : List Branch} (h : Covers bs) : ∀ M : RStr, M.Models → ∃ b ∈ bs, b.models M := by
  cases h
  intro M hM
  rcases routes_cover M hM with ⟨c, hc, hcM⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨.route_a, by simp, hcM⟩
  · exact ⟨.route_b, by simp, hcM⟩

theorem Every.sound {obs : Branch → At} {bs : List Branch} (h : Every obs bs) :
    ∀ b ∈ bs, (obs b).1 = b ∧ (obs b).Valid := by
  induction h with
  | every_nil => simp
  | every_cons b rest hb _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hb.sound
    · exact ih c hc'

/-- An entailed observation: in every model, the fact observed at the branch the model satisfies. -/
theorem Entailed.sound {obs : Branch → At} (h : Entailed obs) :
    ∀ M : RStr, M.Models → ∃ b : Branch, b.models M ∧ (obs b).2.holds M := by
  cases h with
  | by_cases bs hc he =>
    intro M hM
    obtain ⟨b, hb, hbM⟩ := hc.sound M hM
    obtain ⟨h1, h2⟩ := he.sound b hb
    exact ⟨b, hbM, h2 M (by rw [h1]; exact hbM)⟩

/-- An entailed constant fact holds in every model. -/
theorem Entailed.const {f : Fact} (h : Entailed fun b => (b, f)) : ∀ M : RStr, M.Models → f.holds M :=
  fun M hM => (h.sound M hM).elim fun _ hb => hb.2

theorem Every.of_mem {obs : Branch → At} {bs : List Branch} (h : Every obs bs) :
    ∀ b ∈ bs, Holds b (obs b) := by
  induction h with
  | every_nil => simp
  | every_cons b rest hb _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hb
    · exact ih c hc'

/-- An observer carried along an implication is entailed as well. -/
theorem Transported.entailed {obs obs' : Branch → At} (h : Transported obs obs') : Entailed obs' := by
  obtain ⟨⟨bs, hc, he⟩, ⟨hi⟩⟩ := h
  refine .by_cases obs' bs hc ?_
  have key : ∀ cs : List Branch, (∀ b ∈ cs, Holds b (obs' b)) → Every obs' cs := by
    intro cs
    induction cs with
    | nil => intro _; exact .every_nil obs'
    | cons b rest ih =>
      intro hcs
      exact .every_cons obs' b rest (hcs b (by simp)) (ih fun c hc => hcs c (by simp [hc]))
  exact key bs fun b hb => hi b (he.of_mem b hb)

theorem Transported.sound {obs obs' : Branch → At} (h : Transported obs obs') :
    ∀ M : RStr, M.Models → ∃ b : Branch, b.models M ∧ (obs' b).2.holds M :=
  h.entailed.sound

/-- `odd(z) ∨ even(s(z))` is entailed although neither part is: each branch supplies its own part. -/
theorem or_entailed : Entailed fun b => (b, .or .oddz .even1) :=
  .by_cases _ _ .cover_routes (.every_cons _ _ _ (.or_left _ .a_oddz) (.every_cons _ _ _ (.or_right _ .b_even1) (.every_nil _)))

/-- Fire does not imply `odd(z)` on an arbitrary branch: route b is a counterexample. -/
theorem fire_not_implies_oddz : ¬ Implies (fun b => (b, Fact.fire)) fun b => (b, Fact.oddz) := by
  rintro ⟨h⟩
  cases h .route_b .b_fire

/-- The stronger claim for `odd(z)` has no evidence: route b reports no such atom. -/
theorem oddz_not_entailed : ¬ Entailed fun b => (b, Fact.oddz) := by
  rintro ⟨bs, hc, he⟩
  cases hc
  cases he with
  | every_cons _ _ _ he' =>
    cases he' with
    | every_cons _ _ hb _ => cases hb

end Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
