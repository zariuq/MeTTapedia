module

public import Mettapedia.Languages.Lean.Spec.InstanceSelection

/-!
# Conversion of two instances of a fixed name

A type constant can be interpreted by the natural-number type, and
an element of that type by its zero. In either case just one class
of universe instances can have that meaning. Consequently an equality
between two uses of the same symbol requires the supplied levels to
agree, even when no level variable occurs in the type.

The public entry may come from a postulate or an opaque declaration.
A transparent definition is outside the inert signature used here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InstanceObservation

open NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes
open Revision (Theory Derives)
open ShapeLogRelCore (SafeCtx)
open EqualityModel (Fragment)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

abbrev unobserved : Profile := fun _ _ => none
abbrev universeOne : Expr := .sort (.succ .zero)
abbrev ground (name : Name) : Expr := .const name []

/-- A public entry, distinct from the two symbols used in the model
of the equality recursor. -/
structure Entry (t : Theory) (c : Name) (A : Expr) where
  info : ConstInfo
  present : t.visible.lookup c = some info
  allowed : constAllowed .safe info
  typeOf : info.type = A
  refl : c ≠ eqReflName
  recursor : c ≠ recName eqName

variable {t : Theory} {c a : Name} {A : Expr} {ls ms : List VLevel} {U : Nat}
  {Γ : List LocalDecl} {p : Profile} {m : TShape}

theorem Entry.observation (entry : Entry t c A) (free : ∀ us, p c us = none)
    (test : ∀ us, Equivalent ls us → ∀ σ, ∃ d,
      LE_InterpWith (observes p) σ d (zetaErase (A.instL us)) ∧ m.HasType d) : Point t p c ls m where
  free := free
  refl := entry.refl
  recursor := entry.recursor
  typed := by
    intro ci us present _ same σ
    cases Option.some.inj (present.symm.trans entry.present)
    rw [entry.typeOf]
    exact test us same σ

theorem type_point (entry : Entry t c universeOne) (ls : List VLevel) :
    Point t unobserved c ls TShape.nat := by
  apply entry.observation (fun _ => rfl)
  intro us _ σ
  refine ⟨TShape.type, .sort ?_, TShape.HasType.nat_type⟩
  change TShape.type ≤ TShape.sort (vlevelNonZero (.succ .zero))
  rw [vlevelNonZero_succ]
  exact TShape.le_refl _

noncomputable def carrier (a : Name) := select unobserved a [] TShape.nat

theorem carrier_ok (entry : Entry t a universeOne) :
    Admissible t (carrier a) :=
  (none_admissible t).add (type_point entry [])

theorem reads_carrier (a : Name) (σ : Valuation) :
    LE_InterpWith (observes (carrier a)) σ TShape.nat (ground a) :=
  .const ⟨_,select_hit ..,TShape.le_refl _⟩

theorem element_point (entry : Entry t c (ground a)) (different : c ≠ a) (ls : List VLevel) :
    Point t (carrier a) c ls TShape.zero := by
  apply entry.observation (fun _ => by simp [carrier,select,different,unobserved])
  intro us _ σ
  exact ⟨TShape.nat,reads_carrier a σ,TShape.HasType.zero_nat⟩

theorem nonzero : ¬ TShape.zero ≤ TShape.bot :=
  fun low => TShape.zero_le_succ_false _ (TShape.le_trans low (TShape.bot_le (TShape.succ TShape.zero)))

theorem nonempty_nat : ¬ TShape.nat ≤ TShape.bot := by
  intro low
  have wrong := TShape.le_bot.mp low
  have bad := congrArg Subtype.val wrong
  cases bad

variable (fragment : Fragment t) (laws : ∀ ⦃df⦄, t.equations df → df = eqIotaEqn)
  (ctx : SafeCtx t U Γ)

include fragment laws ctx

theorem exact_at (entry : Entry t c A) (wf : A.LevelWF entry.info.uvars)
    (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U) (len : ls.length = entry.info.uvars)
    (ok : Admissible t p) (point : Point t p c ls m) (positive : ¬ m ≤ TShape.bot) :
    (∃ T, Derives t U .safe Γ (.const c ls) (.const c ms) T) ↔ Equivalent ls ms := by
  constructor
  · rintro ⟨T,proof⟩
    exact required fragment laws ok ctx point positive proof
  · intro same
    exact ⟨_,.constDF entry.present entry.allowed (entry.typeOf.symm ▸ wf) left right len same⟩

theorem type_iff (entry : Entry t c universeOne)
    (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U) (len : ls.length = entry.info.uvars) :
    (∃ T, Derives t U .safe Γ (.const c ls) (.const c ms) T) ↔ Equivalent ls ms :=
  exact_at fragment laws ctx entry (by exact trivial) left right len
    (none_admissible _) (type_point entry ls) nonempty_nat

theorem data_iff (domain : Entry t a universeOne) (entry : Entry t c (ground a))
    (different : c ≠ a) (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U)
    (len : ls.length = entry.info.uvars) :
    (∃ T, Derives t U .safe Γ (.const c ls) (.const c ms) T) ↔ Equivalent ls ms :=
  exact_at fragment laws ctx entry (fun _ h => nomatch h) left right len
    (carrier_ok domain) (element_point entry different ls) nonzero

end Mettapedia.Languages.Lean.Spec.InstanceObservation
