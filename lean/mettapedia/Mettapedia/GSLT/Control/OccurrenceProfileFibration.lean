module

public import Mettapedia.GSLT.Core.OccurrenceResolution
public import Mettapedia.CategoryTheory.StrictCoGrothendieck
public import Mathlib.Order.Category.Preord

/-! # The fibration of history restrictions over proof-relevant GSLTs

A semantic profile supplies a permission and publication policy at each
root. Fibre arrows weaken the restrictions. Reindexing follows the actual
map of occurrences in a translation, including parallel events with equal
endpoints. Intersection describes independent tests of the same history.
The Grothendieck projection is a fibration for this semantic fragment.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.OccurrenceProfiles
open _root_.CategoryTheory Opposite ProofRelevant HistoryResolver OccurrenceResolution Quiver
universe u v
variable {S T U : ProofRelevantGSLT.{u}} {O : Type v}

@[ext] structure Profile (S : ProofRelevantGSLT.{u}) (O : Type v) where
  atRoot : (r : Vertex S) → Policy r O

def Refines (p q : Profile S O) : Prop :=
  (∀ r {s t : Vertex S} (h : Path r s) (e : s ⟶ t), (p.atRoot r).permit h e → (q.atRoot r).permit h e) ∧
  (∀ r {s : Vertex S} (h : Path r s) o, (p.atRoot r).publish h o → (q.atRoot r).publish h o)

instance : Preorder (Profile S O) where
  le := Refines
  le_refl _ := ⟨fun _ _ _ _ _ => id,fun _ _ _ _ => id⟩
  le_trans _ _ _ f g := ⟨fun r _ _ h e v => g.1 r h e (f.1 r h e v),fun r _ h o v => g.2 r h o (f.2 r h o v)⟩

def reindex (F : Translation S T) : Profile T O →o Profile S O where
  toFun p := ⟨fun r => Policy.pull (occurrenceMap F) (p.atRoot (F.mapTerm r))⟩
  monotone' := by
    intro p q inc
    exact ⟨fun r _ _ h e => inc.1 _ _ _,fun r _ h o => inc.2 _ _ _⟩

theorem reindex_id (p : Profile S O) : reindex (Translation.id S) p = p := by
  apply Profile.ext
  funext r
  exact Policy.pull_id (p.atRoot r)

theorem reindex_comp (F : Translation S T) (G : Translation T U) (p : Profile U O) :
    reindex (Translation.comp F G) p = reindex F (reindex G p) := by
  apply Profile.ext
  funext r
  exact Policy.pull_comp (occurrenceMap F) (occurrenceMap G) (p.atRoot _)

/-- Semantic occurrence profiles are contravariantly indexed preorders. -/
def indexed (O : Type v) : ProofRelevantGSLT.{u}ᵒᵖ ⥤ Preord.{max u v} where
  obj s := Preord.of (Profile s.unop O)
  map f := Preord.ofHom (reindex f.unop)
  map_id s := by apply Preord.ext; intro p; exact reindex_id p
  map_comp f g := by apply Preord.ext; intro p; exact reindex_comp g.unop f.unop p

abbrev projection (O : Type v) :=
  Pseudofunctor.CoGrothendieck.forget ((indexed.{u} O) ⋙ preordToCat).toPseudofunctor'

theorem projection_fibered (O : Type v) : (projection.{u} O).IsFibered := inferInstance

/-- Two independent tests read the same prefix before either acts. -/
def both {V : Type*} [Quiver V] {r : V} (p q : Policy r O) : Policy r O :=
  ⟨fun h e => p.permit h e ∧ q.permit h e,fun h o => p.publish h o ∧ q.publish h o⟩

theorem live_both {V : Type*} [Quiver V] {r s : V} (p q : Policy r O) (h : Path r s) :
    (both p q).Live h ↔ p.Live h ∧ q.Live h := by
  induction h with
  | nil => simp [Policy.Live]
  | cons k e ih =>
    change ((both p q).Live k ∧ p.permit k e ∧ q.permit k e) ↔
      (p.Live k ∧ p.permit k e) ∧ (q.Live k ∧ q.permit k e)
    rw [ih]; tauto

theorem reports_both {V : Type*} [Quiver V] {r s : V} (p q : Policy r O) (h : Path r s) (o : O) :
    (both p q).Reports h o ↔ p.Reports h o ∧ q.Reports h o := by
  change ((both p q).Live h ∧ p.publish h o ∧ q.publish h o) ↔
    (p.Live h ∧ p.publish h o) ∧ (q.Live h ∧ q.publish h o)
  rw [live_both]; tauto

/-- Accumulate independent read-only restrictions on a declared base policy. -/
def impose {V : Type*} [Quiver V] {r : V} (base : Policy r O) (tests : List (Policy r O)) :=
  tests.foldr both base

theorem reports_impose {V : Type*} [Quiver V] {r s : V} (base : Policy r O) (tests : List (Policy r O))
    (h : Path r s) (o : O) :
    (impose base tests).Reports h o ↔ base.Reports h o ∧ ∀ p ∈ tests, p.Reports h o := by
  induction tests with
  | nil => simp [impose]
  | cons p ps ih =>
    change (both p (impose base ps)).Reports h o ↔ _
    rw [reports_both,ih,List.forall_mem_cons]
    tauto

theorem impose_perm {V : Type*} [Quiver V] {r s : V} (base : Policy r O)
    {xs ys : List (Policy r O)} (perm : xs.Perm ys) (h : Path r s) (o : O) :
    (impose base xs).Reports h o ↔ (impose base ys).Reports h o := by
  simp only [reports_impose]
  exact and_congr_right fun _ => ⟨fun all p hy => all p (perm.mem_iff.mpr hy),
    fun all p hx => all p (perm.mem_iff.mp hx)⟩

def intersect (p q : Profile S O) : Profile S O := ⟨fun r => both (p.atRoot r) (q.atRoot r)⟩

theorem meet_universal (p q t : Profile S O) : t ≤ intersect p q ↔ t ≤ p ∧ t ≤ q := by
  constructor
  · intro inc
    exact ⟨⟨fun r _ _ h e v => (inc.1 r h e v).1,fun r _ h o v => (inc.2 r h o v).1⟩,
      ⟨fun r _ _ h e v => (inc.1 r h e v).2,fun r _ h o v => (inc.2 r h o v).2⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨fun r _ _ h e v => ⟨a.1 r h e v,b.1 r h e v⟩,fun r _ h o v => ⟨a.2 r h o v,b.2 r h o v⟩⟩

theorem reindex_intersect (F : Translation S T) (p q : Profile T O) :
    reindex F (intersect p q) = intersect (reindex F p) (reindex F q) := rfl

/-- Semantic image of a declaration language at each presentation. -/
abbrev Fragment (O : Type v) := (S : ProofRelevantGSLT.{u}) → Set (Profile S O)

def Stable (D : Fragment.{u} O) : Prop :=
  ∀ {S T} (F : Translation S T) {p : Profile T O}, p ∈ D T → reindex F p ∈ D S

/-- Transport may leave a declaration fragment. Its largest stable part is
computed by testing all incoming changes of presentation. -/
def stableCore (D : Fragment.{u} O) : Fragment.{u} O :=
  fun T => {p | ∀ (S : ProofRelevantGSLT.{u}) (F : Translation S T), reindex F p ∈ D S}

theorem stableCore_subset (D : Fragment.{u} O) (S : ProofRelevantGSLT.{u}) :
    stableCore D S ⊆ D S := fun p h => reindex_id p ▸ h S (Translation.id S)

theorem stableCore_stable (D : Fragment.{u} O) : Stable (stableCore D) := by
  intro S T F p passes U G
  rw [← reindex_comp]
  exact passes U (Translation.comp G F)

theorem stableCore_greatest (D E : Fragment.{u} O) (stable : Stable E)
    (contained : ∀ S, E S ⊆ D S) (S : ProofRelevantGSLT.{u}) : E S ⊆ stableCore D S :=
  fun _ inside R f => contained R (stable f inside)

/-- Exact semantic transport within a fragment exists precisely under
pullback closure. The fragment may be given by a syntax interpretation;
computing a declaration for a transported policy is a further obligation. -/
theorem transport_iff (D : Fragment.{u} O) :
    (∀ {S T} (F : Translation S T) (p : D T), ∃ q : D S, q.val = reindex F p.val) ↔ Stable D := by
  constructor
  · intro lift S T f p h
    obtain ⟨q,equal⟩ := lift f ⟨p,h⟩
    exact equal ▸ q.property
  · intro closed S T f p
    exact ⟨⟨_,closed f p.property⟩,rfl⟩

def restricted (D : Fragment.{u} O) (closed : Stable D) : ProofRelevantGSLT.{u}ᵒᵖ ⥤ Preord.{max u v} where
  obj s := Preord.of (D s.unop)
  map f := Preord.ofHom {
    toFun := fun p => ⟨reindex f.unop p.val,closed f.unop p.property⟩
    monotone' := fun _ _ h => (reindex f.unop).monotone h }
  map_id s := by apply Preord.ext; intro p; exact Subtype.ext (reindex_id p.val)
  map_comp f g := by apply Preord.ext; intro p; exact Subtype.ext (reindex_comp g.unop f.unop p.val)

theorem fragment_fibered (D : Fragment.{u} O) (closed : Stable D) :
    (Pseudofunctor.CoGrothendieck.forget ((restricted D closed) ⋙ preordToCat).toPseudofunctor').IsFibered :=
  inferInstance

namespace Controls
open OccurrenceControls

def selected : Profile parallelEvents Unit :=
  ⟨fun _ => ⟨fun _ e => e.val = true,fun _ _ => True⟩⟩

/-- The nonidentity exchange acts even though it preserves all object terms. -/
theorem exchange_changes_profile : reindex exchange selected ≠ selected := by
  intro equal
  let e : (show Vertex parallelEvents from false) ⟶ (show Vertex parallelEvents from true) := ⟨true,rfl,rfl⟩
  have yes : (selected.atRoot false).permit .nil e := rfl
  have impossible : ((reindex exchange selected).atRoot false).permit .nil e := equal.symm ▸ yes
  exact Bool.noConfusion (show false = true from impossible)
/-- A two-declaration fragment can allow all events or just the distinguished
label. Both declarations admit the true-labelled occurrence. The exchange
pullback rejects it, so there is no transported declaration in this syntax. -/
def twoDeclarations (restricted : Bool) : Profile parallelEvents Unit :=
  ⟨fun _ => ⟨fun _ e => !restricted || e.val, fun _ _ => True⟩⟩

theorem two_declarations_not_closed :
    ¬ ∃ d : Bool, twoDeclarations d = reindex exchange (twoDeclarations true) := by
  rintro ⟨d,same⟩
  let e : (show Vertex parallelEvents from false) ⟶ (show Vertex parallelEvents from true) := ⟨true,rfl,rfl⟩
  have yes : ((twoDeclarations d).atRoot false).permit .nil e := by cases d <;> rfl
  have wrong : ((reindex exchange (twoDeclarations true)).atRoot false).permit .nil e := same ▸ yes
  exact Bool.noConfusion (show false = true from wrong)

end Controls

end Mettapedia.GSLT.Control.OccurrenceProfiles
