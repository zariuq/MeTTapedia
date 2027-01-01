module

public import Mettapedia.GSLT.Control.OccurrenceProfileFibration

/-!
# Transporting control through a translation

A site is a question about permitting a proposed event or publishing a
particular observation. The direct and universal images of decisions
bound exactly the target policies that realize a given source policy.
A collision at two sites that disagree prevents transport, even with an
unrestricted target syntax. This statement concerns every history.
For attainable behaviour alone the reachable domain can be smaller.
-/

@[expose] public section

set_option autoImplicit false

open Quiver Mettapedia.GSLT
open Mettapedia.GSLT.ProofRelevant Mettapedia.GSLT.OccurrenceResolution
open Mettapedia.GSLT.Control.OccurrenceProfiles

namespace Mettapedia.GSLT.Control.OccurrenceProfiles

universe u v
variable {S T U : ProofRelevantGSLT.{u}} {O : Type v}

inductive Site (A : ProofRelevantGSLT.{u}) (R : Type v) : Type (max u v)
  | permit (r : Vertex A) {s t : Vertex A} (h : Path r s) (e : s ⟶ t)
  | publish (r : Vertex A) {s : Vertex A} (h : Path r s) (o : R)

def read (p : Profile S O) : Site S O → Prop
  | .permit r h e => (p.atRoot r).permit h e
  | .publish r h o => (p.atRoot r).publish h o

def encode (D : Site S O → Prop) : Profile S O where
  atRoot r := ⟨fun h e => D (.permit r h e), fun h o => D (.publish r h o)⟩

theorem read_encode (D : Site S O → Prop) (x : Site S O) :
    read (encode D) x ↔ D x := by cases x <;> rfl

theorem encode_read (p : Profile S O) : encode (read p) = p := by rfl

def siteMap (F : Translation S T) : Site S O → Site T O
  | .permit r h e => .permit (F.mapTerm r) ((occurrenceMap F).mapPath h) ((occurrenceMap F).map e)
  | .publish r h o => .publish (F.mapTerm r) ((occurrenceMap F).mapPath h) o

theorem read_pull (F : Translation S T) (q : Profile T O) (x : Site S O) :
    read (reindex F q) x ↔ read q (siteMap F x) := by cases x <;> rfl

theorem read_ext {p q : Profile S O} (h : ∀ x, read p x ↔ read q x) : p = q := by
  have hh : read p = read q := funext (fun x => propext (h x))
  exact (encode_read p).symm.trans ((congrArg encode hh).trans (encode_read q))

def direct (F : Translation S T) (p : Profile S O) : Profile T O :=
  encode fun y => ∃ x, siteMap F x = y ∧ read p x

def universal (F : Translation S T) (p : Profile S O) : Profile T O :=
  encode fun y => ∀ x, siteMap F x = y → read p x

theorem representable_iff (F : Translation S T) (p : Profile S O) :
    (∃ q : Profile T O, reindex F q = p) ↔
      ∀ a b, siteMap F a = siteMap F b → (read p a ↔ read p b) := by
  constructor
  · rintro ⟨q,rfl⟩ a b h
    rw [read_pull, read_pull, h]
  · intro h
    refine ⟨direct F p,read_ext ?_⟩
    intro b
    rw [read_pull, direct, read_encode]
    exact ⟨fun ⟨a, hab, pa⟩ => (h a b hab).mp pa,fun pb => ⟨b,rfl,pb⟩⟩

theorem all_profiles_iff (F : Translation S T) :
    Function.Surjective (reindex (O := O) F) ↔ Function.Injective (siteMap (O := O) F) := by
  constructor
  · intro all a b h
    let d : Site S O → Prop := fun x => a = x
    have same := (representable_iff F (encode d)).mp (all _) a b h
    exact (read_encode d b).mp (same.mp ((read_encode d a).mpr rfl))
  · intro inj p
    exact (representable_iff F p).mpr (fun a b h => by rw [inj h])

theorem order_iff (p q : Profile S O) : p ≤ q ↔ ∀ x, read p x → read q x := by
  constructor
  · intro h x
    cases x with
    | permit r k e => exact h.1 r k e
    | publish r k o => exact h.2 r k o
  · intro h
    exact ⟨fun r _ _ k e => h (.permit r k e),fun r _ k o => h (.publish r k o)⟩

theorem direct_adj (F : Translation S T) (p : Profile S O) (q : Profile T O) :
    direct F p ≤ q ↔ p ≤ reindex F q := by
  rw [order_iff, order_iff]
  simp only [direct, read_encode, read_pull]
  constructor
  · intro h x hx
    exact h _ ⟨x, rfl, hx⟩
  · rintro h _ ⟨x, rfl, hx⟩
    exact h x hx

theorem universal_adj (F : Translation S T) (p : Profile S O) (q : Profile T O) :
    reindex F q ≤ p ↔ q ≤ universal F p := by
  rw [order_iff, order_iff]
  simp only [universal, read_encode, read_pull]
  constructor
  · rintro h _ ht x rfl
    exact h x ht
  · intro h x hx
    exact h _ hx x rfl

/-- A host declaration must cover every positive decision and
respect every negative decision. It can act freely elsewhere. -/
theorem declaration_iff {D : Type*} (denote : D → Profile T O)
    (F : Translation S T) (p : Profile S O) :
    (∃ d : D, reindex F (denote d) = p) ↔
    ∃ d : D, direct F p ≤ denote d ∧ denote d ≤ universal F p := by
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨d,(direct_adj F _ _).mpr le_rfl,(universal_adj F _ _).mp le_rfl⟩
  · rintro ⟨d,lower,upper⟩
    have le := (order_iff _ _).mp ((direct_adj F _ _).mp lower)
    have ge := (order_iff _ _).mp ((universal_adj F _ _).mpr upper)
    exact ⟨d,read_ext fun x => ⟨ge x,le x⟩⟩

/-- All host profiles are admitted in this semantic comparison. -/
theorem interval_nonempty_iff (F : Translation S T) (p : Profile S O) :
    direct F p ≤ universal F p ↔
      ∀ a b, siteMap F a = siteMap F b → (read p a ↔ read p b) := by
  rw [← representable_iff]
  constructor
  · intro nonempty
    exact (declaration_iff (fun q : Profile T O => q) F p).mpr ⟨direct F p,le_rfl,nonempty⟩
  · intro realized
    obtain ⟨q,lower,upper⟩ := (declaration_iff (fun q : Profile T O => q) F p).mp realized
    exact le_trans lower upper

/-- Direct images compose through arbitrary intermediate presentations. -/
theorem direct_comp (F : Translation S T) (G : Translation T U) (p : Profile S O) :
    direct (Translation.comp F G) p = direct G (direct F p) := by
  have adj (q : Profile U O) :
      direct (Translation.comp F G) p ≤ q ↔ direct G (direct F p) ≤ q := by
    rw [direct_adj, direct_adj, direct_adj, reindex_comp]
  have l := (adj _).mpr le_rfl
  have r := (adj _).mp le_rfl
  exact read_ext fun x => ⟨(order_iff _ _).mp l x,(order_iff _ _).mp r x⟩

theorem universal_comp (F : Translation S T) (G : Translation T U) (p : Profile S O) :
    universal (Translation.comp F G) p = universal G (universal F p) := by
  have adj (q : Profile U O) :
      q ≤ universal (Translation.comp F G) p ↔ q ≤ universal G (universal F p) := by
    rw [← universal_adj, ← universal_adj, ← universal_adj, reindex_comp]
  have l := (adj _).mp le_rfl
  have r := (adj _).mpr le_rfl
  exact read_ext fun x => ⟨(order_iff _ _).mp l x,(order_iff _ _).mp r x⟩

/-- A collision with opposite decisions witnesses failure of exact transport.
No finiteness of the set of runs is needed. -/
theorem obstruction (F : Translation S T) (p : Profile S O) :
    (¬∃ q : Profile T O, reindex F q = p) ↔
      ∃ a b, siteMap F a = siteMap F b ∧ read p a ∧ ¬read p b := by
  rw [representable_iff]
  constructor
  · intro no
    by_contra absent
    have step (a b : Site S O) (eq : siteMap F a = siteMap F b) (yes : read p a) :
        read p b := Classical.byContradiction fun denied => absent ⟨a,b,eq,yes,denied⟩
    exact no fun a b eq => ⟨step a b eq,step b a eq.symm⟩
  · rintro ⟨a,b,eq,yes,no⟩ h
    exact no ((h a b eq).mp yes)

end Mettapedia.GSLT.Control.OccurrenceProfiles
