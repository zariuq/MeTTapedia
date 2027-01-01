module

public import Mettapedia.OSLF.Framework.ObserverRawStructural

/-!
# Single-step instruments in the raw observer extension

This second game is played on actual terms, including intermediate
bundles. A context move may fire *any* rule of the language, not only
the intended observer rule. Conversion applies to the whole request
and the whole result. Packed and cut results expose an intact abstraction
or a member together with its residual, respectively. Neither projection
opens a binder. Its challenge is a separate context move.

Barbs distinguish a bundle's tag, variables and a closed bag spine. A
closed spine may have open elements. There is no atom identifying the
contents or length of the spine or a body inside an abstraction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Raw

open CanonicalBags DerivedContexts

local infix:50 " ≃ₛ " => structural.r

def MoveWith (E : Setoid Pattern) (base : BasePremiseEvaluator) (lang : LanguageDef.Source)
    (p q : Pattern) : Prop :=
  ∃ lhs rhs, E.r p lhs ∧ Step base lang lhs rhs ∧ E.r rhs q

abbrev Move := MoveWith structural

theorem Move.direct (h : Step base lang p q) : Move base lang p q :=
  ⟨_,_,structural.refl _,h,structural.refl _⟩

theorem Move.change {p' q' : Pattern} (h : Move base lang p q)
    (left : p ≃ₛ p') (right : q ≃ₛ q') : Move base lang p' q' := by
  obtain ⟨a,b,e,step,d⟩ := h
  exact ⟨a,b,structural.trans (structural.symm left) e, step,structural.trans d right⟩

inductive Barb where
  | bundle (c : String)
  | bound (n : ℕ)
  | parameter (x : String)
  | closedBag

def observes : Barb → Pattern → Prop
  | .bundle c,p => IsBundle c p
  | .bound n,p => p = .bvar n
  | .parameter x,p => p = .fvar x
  | .closedBag,p => ∃ xs, p = bag xs

theorem observes_of_same (h : p ≃ₛ q) (b : Barb) : observes b p → observes b q := by
  cases b with
  | bundle c =>
    intro seen
    obtain ⟨args,rfl⟩ := isBundle_shape seen
    obtain ⟨ys,rfl,_⟩ := app_inv h
    exact isBundle_apply c ys
  | bound n => rintro rfl; exact bound_inv h
  | parameter x => rintro rfl; exact parameter_inv h
  | closedBag =>
    rintro ⟨xs,rfl⟩
    obtain ⟨ys,rfl,_⟩ := bag_inv h
    exact ⟨_,rfl⟩

def get (s : Site) (p : Pattern) : Pattern := .apply s.take [p]
def select (sort : String) (p : Pattern) : Pattern := .apply (Bag.select sort) [p]
def pair (sort : String) (p q : Pattern) : Pattern := .apply (Bag.split sort) [p,q]

/-- Comparison of administrative results. An abstraction is compared with
all its levels in place. The two components of a cut come from one and
the same transition, including in the matching move. -/
structure Compares (E : Setoid Pattern) (base : BasePremiseEvaluator) (lang : LanguageDef.Source)
    (R : Pattern → Pattern → Prop) : Prop where
  flip {p q : Pattern} : R p q → R q p
  barbs {p q : Pattern} : R p q → ∀ b, observes b p → observes b q
  forward {p q : Pattern} : R p q → ∀ (ctx : OneHoleContext) y,
    MoveWith E base lang (ctx.fill p) y → ∃ z, MoveWith E base lang (ctx.fill q) z ∧ R y z
  packed {p q : Pattern} : R p q → ∀ (s : Site) y,
    MoveWith E base lang (get s p) (s.store y) → ∃ z, MoveWith E base lang (get s q) (s.store z) ∧ R y z
  peel {p q : Pattern} : R p q → ∀ (sort : String) x y,
    MoveWith E base lang (select sort p) (pair sort x y) →
      ∃ u v, MoveWith E base lang (select sort q) (pair sort u v) ∧ R x u ∧ R y v

abbrev IsInstrumentBisimulation := Compares structural

def EquivalentWith (E : Setoid Pattern) (base : BasePremiseEvaluator)
    (lang : LanguageDef.Source) (p q : Pattern) : Prop :=
  ∃ R, Compares E base lang R ∧ R p q

abbrev Bisimilar := EquivalentWith structural

def StableBarbs (E : Setoid Pattern) : Prop :=
  ∀ {p q}, E.r p q → ∀ b, observes b p → observes b q

def Congruent (E : Setoid Pattern) : Prop :=
  ∀ (ctx : OneHoleContext) {p q}, E.r p q → E.r (ctx.fill p) (ctx.fill q)

theorem MoveWith.transport {E : Setoid Pattern} {p' : Pattern}
    (step : MoveWith E base lang p q) (h : E.r p p') : MoveWith E base lang p' q := by
  obtain ⟨a,b,e,step,d⟩ := step
  exact ⟨a,b,E.trans (E.symm h) e,step,d⟩

theorem compares_of_stable {E : Setoid Pattern}
    (congruent : Congruent E) (barb : StableBarbs E) : Compares E base lang E.r where
  flip h := E.symm h
  barbs h := barb h
  forward h ctx y move := ⟨y,move.transport (congruent ctx h),E.refl _⟩
  packed h s y move := ⟨y,move.transport (congruent (.apply s.take [] .hole []) h),E.refl _⟩
  peel h sort x y move := ⟨x,y,
    move.transport (congruent (.apply (Bag.select sort) [] .hole []) h),E.refl _,E.refl _⟩

/-- For a congruence, literal barbs are precisely the obstruction to
soundness of whole-command conversion in this game. -/
theorem sound_iff {E : Setoid Pattern} (congruent : Congruent E) :
    (∀ p q, E.r p q → EquivalentWith E base lang p q) ↔ StableBarbs E := by
  constructor
  · intro sound p q h
    obtain ⟨R,b,rel⟩ := sound _ _ h
    exact b.barbs rel
  · exact fun barb _ _ e => ⟨_,compares_of_stable congruent barb,e⟩

theorem structural_bisimulation : IsInstrumentBisimulation base lang structural.r :=
  compares_of_stable (fun c _ _ h => fill c h) (fun h => observes_of_same h)

theorem bisimilar_of_same (h : p ≃ₛ q) : Bisimilar base lang p q :=
  ⟨_,structural_bisimulation,h⟩

/-- The two original placements are ordinary one-hole contexts. -/
def place (cut : CollType) : Instrument → OneHoleContext
  | .ask c => .collection cut [.apply (askLabel c) []] .hole [] none
  | .get c i => .apply (getLabel c i) [] .hole []

theorem place_iff (cut : CollType) (instrument : Instrument) (p : Pattern) :
    (place cut instrument).fill p = instrument.place cut p := by
  cases instrument <;> rfl

theorem IsInstrumentBisimulation.original {R : Pattern → Pattern → Prop}
    (b : IsInstrumentBisimulation base lang R) (h : R p q)
    (cut : CollType) (ins : Instrument) {y : Pattern}
    (move : Move base lang (ins.place cut p) y) :
    ∃ z, Move base lang (ins.place cut q) z ∧ R y z := by
  rw [← place_iff] at move ⊢
  exact b.forward h _ _ move

end Raw

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

