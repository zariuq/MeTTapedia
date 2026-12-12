module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.PlaceMatching
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.IdentityConversionBoundary

/-! # A changing index in an intensional identity family

In a context with a type A and points a,b:A, a directed rule
(λx.a) b ↦ b has both endpoints at A. Pure type conversion reduces the
source to a. The constant-result placement under a lambda is valid. In
the one-hole context refl(−), its contractum cannot retain the source's
indexed identity type. The separation uses Church--Rosser.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.TypedPlacesControls
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive
open IdentityConversionBoundary (level carrierContext carrier_context_formed pointsContext points_context_formed)
open RelativeBindingTelescope (Locals)

private theorem id_points_persist {n : Nat} {T endPoint : Tower.Tm n} {i : Fin n}
    (run : ConversionCoherence.StepStar Tower.rules (.id T (.var i) (.var i)) endPoint) :
    ∃ U, endPoint = .id U (.var i) (.var i) := by
  induction run with
  | refl => exact ⟨T,rfl⟩
  | tail _ step ih =>
    obtain ⟨U,rfl⟩ := ih
    cases step with
    | root impossible => exact impossible.elim
    | congIdTy _ => exact ⟨_,rfl⟩
    | congIdLeft move => exact (EmptyRootConversion.variable_has_no_step Tower.rules rfl i move).elim
    | congIdRight move => exact (EmptyRootConversion.variable_has_no_step Tower.rules rfl i move).elim

private theorem id_not_universe {n : Nat} {T : Tower.Tm n} {i : Fin n} {u : Tower.Head} :
    ¬ Conv Tower.HeadEq (.id T (.var i) (.var i)) (.head u) Tower.rules.computation := by
  intro cv
  obtain ⟨z,idPath,headPath⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric cv
  obtain ⟨_,rfl⟩ := id_points_persist idPath
  obtain ⟨_,eq⟩ := ConversionCoherence.stepStar_head_shape (EmptyRootConversion.rootPiHeadNeutral Tower.rules rfl) headPath
  cases eq

private theorem point_injective {n : Nat} {B C : Tower.Tm n} {i j : Fin n}
    (cv : Conv Tower.HeadEq (.id B (.var i) (.var i)) (.id C (.var j) (.var j)) Tower.rules.computation) :
    i = j := by
  obtain ⟨z,left,right⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric cv
  obtain ⟨_,rfl⟩ := id_points_persist left
  obtain ⟨_,same⟩ := id_points_persist right
  exact Tm.var.inj (Tm.id.inj same).2.1

/-- Generation through arbitrary type conversions and universe lifts:
a reflexivity term at a fixed variable retains that endpoint in its
identity type. -/
private theorem refl_generation {n : Nat} {Γ : Tower.Ctx n} {term type : Tower.Tm n}
    (d : Typing Tower.rules Γ term type) : ∀ i : Fin n, term = .refl (.var i) →
      ∃ B : Tower.Tm n, Conv Tower.HeadEq (.id B (.var i) (.var i)) type Tower.rules.computation := by
  induction d with
  | reflIntro prior ih =>
    intro i same
    obtain rfl := Tm.refl.inj same
    exact ⟨_,.refl _⟩
  | conv prior f u eq ih _ =>
    intro i same
    obtain ⟨B,cv⟩ := ih i same
    exact ⟨B,.trans _ _ _ cv eq⟩
  | cumul prior level ih =>
    intro i same
    obtain ⟨_,cv⟩ := ih i same
    exact (id_not_universe cv).elim
  | _ => intro _ none; cases none

abbrev ambient : Tower.Ctx 2 := .snoc carrierContext (.var 0)
abbrev indexType : Tower.Tm 3 := .var 2
abbrev lhs : Tower.Tm 3 := .app (.lam (.var 2)) (.var 0)
abbrev rhs : Tower.Tm 3 := .var 0

/-- One directed operation at type A, both point variables exposed by
the left side. It does not add a conversion rule to the type theory. -/
def chooseArgument : Schema Tower.Head := ⟨3,pointsContext,lhs,rhs,indexType,indexType⟩

theorem typed_index : Judgment Tower.rules pointsContext indexType (.head (.sort level)) :=
  ⟨points_context_formed,.var 2⟩

private theorem typed_left : Judgment Tower.rules pointsContext lhs indexType := by
  have fn : Typing Tower.rules pointsContext (.pi indexType (.var 3)) (.head (.sort (.max level level))) :=
    .piForm (.var 2) (.sort _) (.var 3) (.sort _) (.sorts _ _)
  have abs : Typing Tower.rules pointsContext (.lam (.var 2)) (.pi indexType (.var 3)) :=
    .lamIntro fn (.sort _) (.var 2)
  exact ⟨points_context_formed,.appElim abs (.var 0)⟩

private theorem typed_right : Judgment Tower.rules pointsContext rhs indexType := ⟨points_context_formed,.var 0⟩

theorem qualified : chooseArgument.Qualified Tower.rules := ⟨typed_left,typed_right,.refl _⟩

theorem root_move :
    (modulo Tower.rules ∅ {chooseArgument} pointsContext indexType).Step lhs rhs := by
  refine ⟨lhs,rhs,.refl _,⟨chooseArgument,rfl,ids,?_,(subst_ids _).symm,(subst_ids _).symm,?_⟩,.refl _⟩
  · change ∀ i : Fin 3, Typing Tower.rules pointsContext (.var i) (subst ids (Ctx.lookup pointsContext i))
    simp only [subst_ids]
    exact fun i => .var i
  · exact .refl _

private theorem beta : Conv Tower.HeadEq lhs (.var 1) Tower.rules.computation := .rel _ _ (.betaPi _ _)

theorem different_indices : ¬ Conv Tower.HeadEq lhs rhs Tower.rules.computation := by
  intro hypothetical
  have bad := EmptyRootConversion.variable_conversion_injective Tower.rules rfl LevelTower.headEq_symmetric
    (.trans _ _ _ (.symm _ _ beta) hypothetical)
  have numeric := congrArg Fin.val bad
  contradiction

/-- The local binder is b. The root redex may use b, and abstracting the
post-step term binds exactly that occurrence. -/
def underBinder : TypedPlace Tower.rules ambient where
  scope := 3
  locals := .snoc .empty (.var 1)
  domain := indexType
  body := .var 0
  family := .var 3
  single := rfl
  judgment := ⟨.snoc points_context_formed typed_index.typing (.sort level),.var 0⟩

def bindersOnly (k : Nat) (Γ : Tower.Ctx k) (p : TypedPlace Tower.rules Γ) := p.scope = k+1 ∧ p.body = .var 0

theorem placed_under_binder :
    Placed Tower.rules ∅ {chooseArgument} bindersOnly ambient
      (.pi (.var 1) (.var 2)) (.lam lhs) (.lam rhs) := by
  apply Placed.atPlace underBinder (l := lhs) (r := rhs) ⟨rfl,rfl⟩
  · exact .root ⟨_,.sort level,typed_index⟩ root_move
  · exact underBinder.stable_of_constant (B := indexType) rfl _ _
  · apply RelativeBindingTelescope.Locals.Formed.snoc (u := .sort level)
    · exact .empty (.piForm (.var 1) (.sort _) (.var 2) (.sort _) (.sorts _ _)) (.sort _)
    · exact .var 2
    · exact .sort _

theorem both_abstractions_typed :
    Judgment Tower.rules ambient (.lam lhs) (.pi (.var 1) (.var 2)) ∧
    Judgment Tower.rules ambient (.lam rhs) (.pi (.var 1) (.var 2)) :=
  placed_under_binder.preserves (by simp) (by simpa using qualified)

/-- A genuine one-hole term whose result is indexed by the inserted
point. In this family the two occurrences are in its type alone. -/
def reflexivity : TypedPlace Tower.rules pointsContext where
  scope := 3
  locals := .empty
  domain := indexType
  body := .refl (.var 0)
  family := .id (.var 3) (.var 0) (.var 0)
  single := rfl
  judgment := ⟨.snoc points_context_formed typed_index.typing (.sort level),.reflIntro (.var 0)⟩

theorem indexed_source : Judgment Tower.rules pointsContext (reflexivity.filled lhs) (reflexivity.display lhs) :=
  ⟨points_context_formed,.reflIntro typed_left.typing⟩

theorem indexed_target_changes_type :
    Judgment Tower.rules pointsContext (reflexivity.filled rhs) (reflexivity.display rhs) ∧
    ¬ Judgment Tower.rules pointsContext (reflexivity.filled rhs) (reflexivity.display lhs) := by
  refine ⟨⟨points_context_formed,.reflIntro typed_right.typing⟩,?_⟩
  intro alleged
  obtain ⟨B,converted⟩ := refl_generation alleged.typing (0 : Fin 3) rfl
  have normalize : Conv Tower.HeadEq (.id indexType lhs lhs) (.id indexType (.var 1) (.var 1)) Tower.rules.computation :=
    Conv.congId (.refl _) beta beta
  have ids := point_injective (.trans _ _ _ converted normalize)
  have numeric := congrArg Fin.val ids
  contradiction

theorem reflexivity_unstable : ¬ reflexivity.Stable lhs rhs := by
  intro stable
  have normalize : Conv Tower.HeadEq (.id indexType lhs lhs) (.id indexType (.var 1) (.var 1)) Tower.rules.computation :=
    Conv.congId (.refl _) beta beta
  have ids := point_injective (.trans _ _ _ stable normalize)
  have numeric := congrArg Fin.val ids
  contradiction

/-- The scoped extractor recovers the open function body. Omitting the
required surrounding lambda gives no match. -/
theorem binder_readback :
    underBinder.extract? (.lam lhs) = some lhs ∧ underBinder.extract? (.var 0) = none := by
  exact ⟨underBinder.extract_filled lhs,rfl⟩

end Mettapedia.GSLT.LanguageDef.DependentSignatures.TypedPlacesControls
