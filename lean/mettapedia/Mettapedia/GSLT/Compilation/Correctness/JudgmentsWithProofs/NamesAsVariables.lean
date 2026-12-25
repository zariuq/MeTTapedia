module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Sessions

/-!
# A new constant is a variable

The names of a frame can be read as open terms. If every line that is known is derivable in this reading, in a context
and from hypotheses, then so is everything that is derivable from these lines (`Page.derivesBy_read`).

A constant `c` that occurs in no line can therefore be read as a variable, and what is said about `c` further on becomes
a hypothesis about this variable (`Page.derivesBy_newConstant`). This is why a name for what has just been proved can be
a constant while one works, and a bound variable in the result.

`New c t` says that `c` does not occur in the closed term `t`: to read `c` as a variable changes nothing. Then it does
not matter for the reading of `t` what `c` is read as (`New.read_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub weakenSub_nil)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment instantiate_identity)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act act_act act_rename act_ofClosed)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query unit empty supply request)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Instances)

variable {H : Sorts} {K V : Type}

/-! ## Names as open terms -/

section Reading
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {F G : Frame (Constructor.signature cs V)}
  {Ω : List (Ty H V)}

/-- A closed judgment, with the names of its frame read as terms in the context `Ω`. -/
abbrev readIn (η : OpenAssignment F.arity G.arity Ω) (j : ClosedJudgment rs F) : JudgmentAt (arities cs rs V) G Ω :=
  supply η (unit G) (empty G) j

/-- The same for a closed term. -/
abbrev termIn (η : OpenAssignment F.arity G.arity Ω) {s : Ty H V} (t : Term (ParameterTerms cs F) [] s) :
    Term (ParameterTerms cs G) Ω s :=
  act η (unit G) (empty G) t
end Reading

section Derivations
variable [DecidableEq V] {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (E : CommonLaws cs decl tests)
  (L : Page cs decl tests) {F G : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Ω : List (Ty H V)}

/-- **Names can be read as open terms.** Let every line of `A`, read along `η`, be derivable in the context `Ω` from the
hypotheses `hs` and the lines `A'`. Then so is everything that is derivable from the lines `A`. -/
theorem Page.derivesBy_read (η : OpenAssignment F.arity G.arity Ω) {A : ClosedJudgment (table decl tests) F → Prop}
    {A' : ClosedJudgment (table decl tests) G → Prop} {hs : Facts (table decl tests) G Ω}
    (known : ∀ a, A a → L.DerivesBy ((E.laws G).instances decl ⊔ Lines A') ⟨Ω, hs, readIn η a⟩)
    {j : ClosedJudgment (table decl tests) F}
    (derived : L.DerivesBy ((E.laws F).instances decl ⊔ Lines A) ⟨[], [], j⟩) :
    L.DerivesBy ((E.laws G).instances decl ⊔ Lines A') ⟨Ω, hs, readIn η j⟩ := by
  classical
  let C : GuardedPremises.Interpretation F := ⟨PremiseValues.canonical _, fun _ => none⟩
  let C' : GuardedPremises.Interpretation G := ⟨PremiseValues.canonical _, fun _ => none⟩
  let P (p : HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) V) F []) : Prop :=
    ∃ a, A a ∧ p = ⟨[], [], a⟩
  have cited : L.DerivesBy ((E.laws F).instances decl ⊔ Citing P) ⟨[], [], j⟩ := by
    refine derived.mono L fun {D} further => ?_
    obtain ⟨laws, premises⟩ := (Instances.holds_sup _ _ D).mp further
    refine (Instances.holds_sup _ _ D).mpr ⟨laws, ?_⟩
    rintro _ _ @⟨Γ, hs, a, line⟩ -
    exact cast (congrArg (fun j => D ⟨Γ, hs, j⟩) (moved_closed (empty F) a))
      (premises _ _ (.use (p := ⟨[], [], a⟩) ⟨a, line, rfl⟩ (empty F) hs) fun _ none => (List.not_mem_nil none).elim)
  refine (L.derivesBy_iff C' _).mpr (L.derivesWith_supplied η C C' (E.stable G) (E.supplied η)
    ((L.derivesBy_iff C _).mp cited) hs ?_)
  rintro _ ⟨a, line, rfl⟩
  refine cast (congrArg _ ?_) ((L.derivesBy_iff C' _).mp (known a line))
  refine congrArg₂ (fun hs' ρ => (⟨Ω, hs', supply η ρ (empty G) a⟩ : Query (table decl tests) G)) ?_ ?_
  · exact (JudgmentAt.map_weaken_nil hs).symm
  · exact (weakenSub_nil (unit G)).symm
end Derivations

/-! ## Constants -/

section Constants
variable {cs : Schemes H Constructor} {k : K → ClosedSort H} {G : Frame (Constructor.signature cs V)}
  {Γ Δ Ω : List (Ty H V)}

/-- A constant, as a term. -/
abbrev constant (c : K) : Term (ParameterTerms cs (constants cs k V)) Γ ((k c).at V) := .op (.inr (.mk c)) .nil

/-- Every constant, as itself. -/
abbrev asConstants : OpenAssignment (constants cs k V).arity (constants cs k V).arity Ω := fun c => constant c

theorem act_constant (η : OpenAssignment (constants cs k V).arity G.arity Ω) (ρ : Local G Ω Δ) (κ : Local G Γ Δ)
    (c : K) : act η ρ κ (constant (k := k) c) = bind ρ (η c) := rfl

/-- To read every constant as itself is to substitute. -/
theorem act_asConstants (ρ : Local (constants cs k V) Ω Δ) (κ : Local (constants cs k V) Γ Δ) {s : Ty H V}
    (t : Term (ParameterTerms cs (constants cs k V)) Γ s) : act asConstants ρ κ t = bind κ t :=
  (act_ofClosed (ContextualFamily.generator (constants cs k V).arity) ρ κ t).trans
    (congrArg (bind κ) (instantiate_identity t))

/-- A further variable, as a reading. -/
theorem weaken_eq_act {s t : Ty H V} (ρ : Local (constants cs k V) Ω (s :: Γ))
    (x : Term (ParameterTerms cs (constants cs k V)) Γ t) :
    weaken (t := s) x = act asConstants ρ (fun _ v => .var (.succ v)) x :=
  ((act_asConstants ρ _ x).trans (bind_var_eq_rename _ x)).symm

/-- **To read constants twice is to read them once.** -/
theorem act_termIn (θ : OpenAssignment (constants cs k V).arity G.arity Ω)
    (η : OpenAssignment (constants cs k V).arity (constants cs k V).arity Γ) (ρ : Local G Ω Δ) (κ : Local G Γ Δ)
    {s : Ty H V} (t : Term (ParameterTerms cs (constants cs k V)) [] s) :
    act θ ρ κ (termIn η t) = termIn (F := constants cs k V) (G := G) (fun c => act θ ρ κ (η c)) t := by
  refine (act_act θ ρ κ η (δ := unit _) (empty _) (μ := unit G) (bind_unit ρ) (bind_unit κ) t).trans ?_
  refine congrArg₂ (fun (η' : OpenAssignment (constants cs k V).arity G.arity Δ) κ' => act η' (unit G) κ' t) ?_
    (funext fun _ => funext fun v => nomatch v)
  exact funext fun c => congrArg (fun ρ' => act θ ρ' κ (η c)) (weakenSub_nil ρ)

variable [DecidableEq K]

/-- The constant `c` read as the variable of a context with one entry, and every other constant as itself. -/
def asVariable (c : K) : OpenAssignment (constants cs k V).arity (constants cs k V).arity [(k c).at V] := fun c' =>
  if same : c' = c then same ▸ .var .zero else constant c'

theorem asVariable_self (c : K) : asVariable (cs := cs) (k := k) (V := V) c c = .var .zero := dite_eq_left rfl

theorem asVariable_other {c c' : K} (other : c' ≠ c) :
    asVariable (cs := cs) (k := k) (V := V) c c' = constant c' := dite_eq_right other

/-- **The constant `c` does not occur in the closed term `t`.** -/
def New (c : K) {s : Ty H V} (t : Term (ParameterTerms cs (constants cs k V)) [] s) : Prop :=
  termIn (asVariable c) t = weaken t

/-- **What a constant is read as does not matter where it does not occur.** -/
theorem New.read_eq {c : K} {s : Ty H V} {t : Term (ParameterTerms cs (constants cs k V)) [] s} (new : New c t)
    {η η' : OpenAssignment (constants cs k V).arity G.arity Ω} (same : ∀ c', c' ≠ c → η c' = η' c') :
    termIn η t = termIn η' t := by
  let κ : Local G [(k c).at V] Ω :=
    argsToSub (S := ParameterTerms cs G) (bs := [(k c).at V]) (.cons (bs := []) (η c) .nil)
  have first : termIn η t = act η' (unit G) κ (termIn (asVariable c) t) := by
    refine Eq.trans (congrArg (fun θ => termIn (G := G) θ t) (funext fun c' => ?_)) (act_termIn η' _ (unit G) κ t).symm
    by_cases h : c' = c
    · subst h
      rw [asVariable_self]
      rfl
    · rw [asVariable_other h, act_constant, same c' h]
      exact (bind_id _).symm
  refine first.trans ((congrArg (act η' (unit G) κ) new).trans ((act_rename η' _ _ _ t).trans ?_))
  exact congrArg (fun κ' => act η' (unit G) κ' t) (funext fun _ => funext fun v => nomatch v)
end Constants

/-! ## A new constant -/

section NewConstants
variable [DecidableEq V] [DecidableEq K] {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  (E : CommonLaws cs decl tests) (L : Page cs decl tests) {k : K → ClosedSort H}

/-- **A new constant is a variable.** Let no line of `A` mention the constant `c`. What is derivable from these lines
and from further lines `news` is derivable for a variable in the place of `c`, where the further lines are
hypotheses. -/
theorem Page.derivesBy_newConstant (c : K)
    {A : ClosedJudgment (table decl tests) (constants (CollectionSplices.extend cs) k V) → Prop}
    (news : List (ClosedJudgment (table decl tests) (constants (CollectionSplices.extend cs) k V)))
    (new : ∀ a, A a → readIn (asVariable c) a = everywhere _ a)
    {j : ClosedJudgment (table decl tests) (constants (CollectionSplices.extend cs) k V)}
    (derived : L.DerivesBy ((E.laws _).instances decl ⊔ Lines fun a => A a ∨ a ∈ news) ⟨[], [], j⟩) :
    L.DerivesBy ((E.laws _).instances decl ⊔ Lines A)
      ⟨[(k c).at V], news.map (readIn (asVariable c)), readIn (asVariable c) j⟩ := by
  refine L.derivesBy_read E (asVariable c) (fun a line => ?_) derived
  rcases line with line | there
  · have lines := ((Instances.holds_sup _ _ _).mp (L.derivesBy_holds
      (I := (E.laws (constants (CollectionSplices.extend cs) k V)).instances decl ⊔ Lines A))).2
    exact (new a line).symm ▸ lines _ _ (.line _ line) fun _ none => (List.not_mem_nil none).elim
  · exact L.derivesBy_closed.hypothesis (List.mem_map_of_mem there)
end NewConstants

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
