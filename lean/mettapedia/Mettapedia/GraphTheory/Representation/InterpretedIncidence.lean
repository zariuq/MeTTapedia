module

public import Mettapedia.GraphTheory.Representation.PortIncidence

/-!
# When can attributed sources safely share a node?

An occurrence belongs to one source graph, and its payload may be given
by a reference in a different schema. In a scoped application the reference
path can supply an environment. A node may be interned independently of
an interpretation precisely when every required field is determined on
the reached node classes. Mutable and disputed fields can remain indexed by
assertion instead. The theorem quantifies over *all* compatible receivers;
a single current reading is weaker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GraphTheory.Representation.InterpretedIncidence

open CategoryTheory Metagraph SourceAmalgamation PortIncidence

variable {I : Type} {N R E : I → Type}
  (G : ∀ i, Rep (N i) (R i) (E i))
  (L : Links (here Schema) (tables G))

abbrev Item (N : I → Type) := Σ i, N i

def node (x : Item N) : (amalgam L).obj SortName.node :=
  (includeSource L x.1).app SortName.node x.2

abbrev Reached := Set.range (node G L)

def key (x : Item N) : Reached G L := ⟨node G L x, x, rfl⟩

theorem key_eq {x y : Item N} :
    key G L x = key G L y ↔ node G L x = node G L y :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem key_onto : Function.Surjective (key G L) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- A field is recoverable from the node rather than its source assertion. -/
def Shared {V : Type*} (field : Item N → V) :=
  ∃! read : Reached G L → V, ∀ x, read (key G L x) = field x

theorem shared_iff {V : Type*} (field : Item N → V) :
    Shared G L field ↔
      ∀ x y, node G L x = node G L y → field x = field y := by
  constructor
  · rintro ⟨r, hr, _⟩ x y e
    rw [← hr, ← hr y, (key_eq G L).mpr e]
  · intro h
    choose back split using key_onto G L
    refine ⟨fun c => field (back c), fun x => h _ _ ((key_eq G L).mp (split _)), ?_⟩
    intro g hg
    funext c
    exact (congrArg g (split c)).symm.trans (hg _)

variable {J B : Type} [Category.{0} B] {A : J → Type} [∀ j, Category.{0} (A j)]
  {K : ∀ j, A j ⥤ B} {X : ∀ j, A j ⥤ Type} (P : Links K X)
  {b : B} (field : Item N → Ref K X b)

/-- A node-level field works in every compatible interpretation iff
its reference equations already follow in the payload amalgam. -/
theorem all_readings_iff :
    (∀ (Y : B ⥤ Type) (r : ∀ j, X j ⟶ K j ⋙ Y), Compatible P r →
      Shared G L (fun x => SourceAmalgamation.read r (field x))) ↔
    ∀ x y, node G L x = node G L y →
      Relation.EqvGen (Equation P) (field x) (field y) := by
  constructor
  · intro h x y e
    exact (forced_iff P _ _).mp fun Y r hr => (shared_iff G L _).mp (h Y r hr) x y e
  · intro h Y r hr
    exact (shared_iff G L _).mpr fun x y e =>
      (forced_iff P _ _).mpr (h x y e) Y r hr

/-- Late substitution cannot break a sharing proof about the generic
terms. Checking only one substituted reading would not justify sharing. -/
theorem later {c : B} (σ : b ⟶ c)
    (generic : Shared G L (fun x => position P (field x))) :
    Shared G L (fun x => position P ((field x).follow σ)) := by
  apply (shared_iff G L _).mpr
  intro x y e
  exact congrArg (along P σ) ((shared_iff G L _).mp generic x y e)

/-- Across a change of live world, equal node identity need not determine
a single immutable field. Use the extra index exactly when it matters. -/
theorem immutable_iff {W V : Type*} (w₀ : W) (f : W → Item N → V) :
    (∃ r : Reached G L → V, ∀ w x, r (key G L x) = f w x) ↔
      Shared G L (f w₀) ∧ ∀ w x, f w₀ x = f w x := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(shared_iff G L _).mpr ?_, fun w x => (hr w₀ x).symm.trans (hr w x)⟩
    intro x y e
    rw [← hr w₀ x, ← hr w₀ y, (key_eq G L).mpr e]
  · rintro ⟨⟨r, hr, _⟩, stable⟩
    exact ⟨r, fun w x => (hr x).trans (stable w x)⟩

namespace Controls

open PortIncidence.Controls

abbrev Objects (_ : Bool) := Bool

theorem content_shared : Shared (N := Objects) copies agree (fun x => x.2) := by
  apply (shared_iff _ _ _).mpr
  intro x y e
  exact congrArg ((realize compare).app SortName.node) e

theorem attribution_not_shared :
    ¬ Shared (N := Objects) copies agree (fun x => x.1) := by
  intro ok
  exact Bool.false_ne_true ((shared_iff _ _ _).mp ok ⟨true,false⟩ ⟨false,false⟩ cross_source).symm

def colour (w : Bool) (x : Item Objects) : Bool := xor x.2 w

theorem live_not_immutable :
    (∀ w, Shared copies agree (colour w)) ∧
    ¬ ∃ r : Reached copies agree → Bool, ∀ w x, r (key copies agree x) = colour w x := by
  constructor
  · intro w
    exact (shared_iff _ _ _).mpr fun x y e =>
      congrArg (fun z => xor z w) ((shared_iff _ _ _).mp content_shared x y e)
  · intro h
    exact Bool.false_ne_true (((immutable_iff copies agree false colour).mp h).2
      true ⟨false,false⟩)

end Controls
end Mettapedia.GraphTheory.Representation.InterpretedIncidence
