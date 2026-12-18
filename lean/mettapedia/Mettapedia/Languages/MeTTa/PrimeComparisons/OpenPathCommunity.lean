module

public import Mettapedia.Logic.TheoryModel.JointWithdrawal
public import Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathWithdrawal

/-!
# Multiple observers of one batch of open dependent requests

A view identifies paths whose resolution bits must agree, and grants
withdrawal of some named requests. Distinguish choosing a view once from
combining permissions on shared state. Comparison uses the actual pooled
support observer on typed substitutions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathCommunity

open Mettapedia.Logic.TheoryModel
open JointWithdrawal OpenPathWithdrawal

variable {n : ℕ} {I : Type*} {G : I → Type*}
  (K : I → Set (Fin n)) (g : ∀ i, Fin n → G i)

abbrev read (i : I) := sat (grouped (g i))

def agrees (S T : Set (Fin n)) := ∀ i, Equivalent (grouped (g i)) (K i) S T

variable {S T : Set (Fin n)}

theorem separate :
    agrees K g S T ↔ separately (read g) K S T := by
  unfold agrees separately read
  exact forall_congr' fun i => (exact_iff ..).trans (Withdrawal.exact_iff _)

theorem memory :
    agrees K g S T ↔ shared (read g) K S = shared (read g) K T :=
  (separate ..).trans (shared_eq ..)

variable {H : Type*} (L : Set (Fin n)) (h : Fin n → H)

/-- The singletons that make j redundant for this observer. -/
def sources (j : Fin n) : Set (Fin n) :=
  {p | p = j ∨ p ∉ L ∧ h p = h j}

theorem hidden (j : Fin n) :
    j ∈ Withdrawal.hull (sat (grouped h)) L S ↔ ∃ p ∈ S, p ∈ sources L h j := by
  rw [hull]
  constructor
  · rintro (mem|⟨p,⟨mem,perm⟩,same⟩)
    · exact ⟨j,mem,Or.inl rfl⟩
    exact ⟨p,mem,Or.inr ⟨perm,same⟩⟩
  rintro ⟨p,mem,rfl|⟨perm,same⟩⟩
  · exact .inl mem
  exact .inr ⟨p,⟨mem,perm⟩,same⟩

/-- Can the community's record answer every question of a prospective
observer, including after any withdrawals that observer may make? -/
def supports :=
  ∀ ⦃U V⦄, agrees K g U V → Equivalent (grouped h) L U V

theorem supports_iff :
    supports K g L h ↔ ∀ j, ∃ i, sources (K i) (g i) j ⊆ sources L h j := by
  constructor
  · intro trans j
    by_contra! no
    let B := (sources L h j)ᶜ
    have old : j ∈ shared (read g) K B := by
      intro i
      rw [read,hidden]
      obtain ⟨p,hp,bad⟩ := Set.not_subset.mp (no i)
      exact ⟨p,bad,hp⟩
    have new := trans ((separate ..).mpr (same_shared (read g) K (S := B)))
    have mem := Withdrawal.maximal _ ((exact_iff ..).mp new) old
    obtain ⟨p,bad,hp⟩ := (hidden ..).mp mem
    exact bad hp
  intro valid U V eq
  have transport {X Y} (ok : agrees K g X Y) :
      Withdrawal.hull (sat (grouped h)) L X ⊆ Withdrawal.hull (sat (grouped h)) L Y := by
    intro j inX
    obtain ⟨p,hp,why⟩ := (hidden ..).mp inX
    obtain ⟨i,sub⟩ := valid p
    have old := Withdrawal.maximal _ ((exact_iff ..).mp (ok i)) hp
    obtain ⟨q,hq,reason⟩ := (hidden ..).mp old
    apply (hidden ..).mpr
    refine ⟨q,hq,?_⟩
    rcases sub reason with rfl|⟨fixed,moved⟩
    · exact why
    rcases why with rfl|⟨_,same⟩
    · exact Or.inr ⟨fixed,moved⟩
    exact Or.inr ⟨fixed,moved.trans same⟩
  rw [exact_iff,Withdrawal.hull_eq]
  exact Set.Subset.antisymm (transport eq) (transport ((memory ..).mpr ((memory ..).mp eq).symm))

theorem one_iff {D : Type*} (P : Set (Fin n)) (d : Fin n → D) :
    (∀ ⦃U V⦄, Equivalent (grouped d) P U V → Equivalent (grouped h) L U V) ↔
      ∀ j, sources P d j ⊆ sources L h j := by
  let k := fun _ : Unit => P
  let f := fun _ : Unit => d
  have cmp := supports_iff k f L h
  simpa only [k,f,supports,agrees,forall_const,exists_const] using cmp

/-- A single view must recover exactly the joint distinction, in
both directions. It can use *any* withdrawal policy and any grouping. -/
def represents :=
  ∀ U V, agrees K g U V ↔ Equivalent (grouped h) L U V

def localMinimum :=
  ∀ j, ∃ i, ∀ b, sources (K i) (g i) j ⊆ sources (K b) (g b) j

theorem necessary (rep : represents K g L h) : localMinimum K g := by
  intro j
  obtain ⟨i,sub⟩ := (supports_iff K g L h).mp (fun _ _ => (rep ..).mp) j
  refine ⟨i,fun b => sub.trans ?_⟩
  apply (one_iff (K b) (g b) L h).mp _ j
  exact fun _ _ e => (rep ..).mpr e b

/-- An observer who can always see every input observer's group code. -/
def tuple (p : Fin n) (i : I) := g i p

theorem tuple_sources (p j : Fin n) :
    p ∈ sources (combined K) (tuple g) j ↔ ∀ i, p ∈ sources (K i) (g i) j := by
  constructor
  · rintro (rfl|⟨permanent,eq⟩) i
    · exact .inl rfl
    exact .inr ⟨fun mem => permanent ⟨i,mem⟩,congrFun eq i⟩
  intro all
  by_cases same : p = j
  · exact .inl same
  right
  exact ⟨fun ⟨i,hp⟩ => ((all i).resolve_left same).1 hp,
    funext fun i => ((all i).resolve_left same).2⟩

theorem tuple_sufficient (eq : Equivalent (grouped (tuple g)) (combined K) S T) :
    agrees K g S T := by
  intro i
  exact (one_iff (K i) (g i) (combined K) (tuple g)).mpr
    (fun j p h => (tuple_sources K g p j).mp h i) eq

/-- If any one view works, the tuple works. The local criterion, unlike
global domination, can use a different best source observer per name. -/
theorem tuple_iff :
    represents K g (combined K) (tuple g) ↔ localMinimum K g := by
  refine ⟨necessary K g _ _,fun cond U V => ⟨?_,tuple_sufficient K g⟩⟩
  apply (supports_iff K g (combined K) (tuple g)).mpr
  intro j
  obtain ⟨i,sub⟩ := cond j
  exact ⟨i,fun p hp => (tuple_sources K g p j).mpr fun a => sub a hp⟩

theorem sufficient (rep : represents K g L h) :
    represents K g (combined K) (tuple g) :=
  (tuple_iff ..).mpr (necessary K g L h rep)

/-- Finitely many pending coordinates suffice; there may be
infinitely many distinct readers. -/
theorem finite_rights : ∃ F, combined K ⊆ rights K F := by
  classical
  let pick : combined K → I := fun p => Classical.choose p.property
  refine ⟨(Finset.univ.toList.map pick),fun p hp => ?_⟩
  exact ⟨pick ⟨p,hp⟩,List.mem_map.mpr ⟨⟨p,hp⟩,by simp,rfl⟩,
    Classical.choose_spec hp⟩

theorem switching :
    together (read g) K S T ↔ agrees (fun _ => combined K) g S T :=
  (finite_cover _ _ (finite_rights K)).trans (separate ..).symm

/-- Can the observers start to share edit access without reacquiring
any inputs? This does not grant them the tuple of their group codes. -/
theorem cooperation_iff :
    (∀ U V, agrees K g U V → together (read g) K U V) ↔
      ∀ i j, ∃ a, sources (K a) (g a) j ⊆ sources (combined K) (g i) j := by
  constructor
  · intro reuse i
    exact (supports_iff K g _ _).mp fun U V eq => (switching ..).mp (reuse U V eq) i
  exact fun sub _ _ eq => (switching ..).mpr fun i => (supports_iff K g _ _).mpr (sub i) eq

namespace Examples

def fixed {m : ℕ} (_ : Bool) : Set (Fin m) := ∅

/-- Two by two: ask which rows, or which columns, have requests. -/
def grid (a : Bool) (p : Fin 4) : Bool :=
  if a then decide (2 ≤ p.val) else decide (p.val % 2 = 1)

/-- At the first cell, the row can hide its neighbour to the right,
and the column can hide its neighbour below. Neither contains the other. -/
theorem crossing : ¬ localMinimum fixed grid := by
  intro least
  obtain ⟨i,sub⟩ := least 0
  cases i
  · have x := sub true (show (2 : Fin 4) ∈ sources (fixed false) (grid false) 0 from
      .inr ⟨by simp [fixed],rfl⟩)
    exact (by decide : grid true 2 ≠ grid true 0) ((x.resolve_left (by decide)).2)
  · have x := sub false (show (1 : Fin 4) ∈ sources (fixed true) (grid true) 0 from
      .inr ⟨by simp [fixed],rfl⟩)
    exact (by decide : grid false 1 ≠ grid false 0) ((x.resolve_left (by decide)).2)

theorem no_grouping {D : Type*} (P : Set (Fin 4)) (d : Fin 4 → D) :
    ¬ represents fixed grid P d :=
  fun rep => crossing (necessary _ _ _ _ rep)

theorem grid_shared (U V : Set (Fin 4)) :
    together (read grid) fixed U V ↔ agrees fixed grid U V := by
  have eq : combined (fixed (m := 4)) = ∅ := by ext; simp [combined,fixed]
  rw [switching,eq]
  rfl

/-- Separately, one reader can remove 0 but cannot distinguish
anything while 2 remains. The other can tell 2 apart but cannot
remove 0. Together they can detect the presence of 1. -/
def permit (a : Bool) : Set (Fin 3) := if a then {0} else ∅
def split (a : Bool) (p : Fin 3) := !a && decide (p = 2)

def left : Set (Fin 3) := {0,2}
def right : Set (Fin 3) := {0,1,2}

theorem apart : agrees permit split left right := by
  intro i
  rw [summary_iff]
  cases i <;> apply Prod.ext
  all_goals
    simp [summary,liveNames,permit,left,right,Set.image_insert_eq,split]

theorem cooperate : ¬ together (read split) permit left right := by
  intro yes
  have ok := (switching ..).mp yes false
  have sub : {0} ⊆ combined permit := fun _ h => ⟨true,h⟩
  have eq := (Withdrawal.exact_iff _).mp ((exact_iff ..).mp ok) {0} sub
  have img := (model_eq ..).mp eq
  have mem : false ∈ split false '' (right \ {0}) :=
    ⟨1,⟨by simp [right],by decide⟩,rfl⟩
  rw [← img] at mem
  obtain ⟨p,h,eq⟩ := mem
  simp [left] at h
  simp [h,split] at eq

/-- Each reader distinguishes exactly the cells blurred by the other.
No single reader suffices, but a locally finest one exists at every cell. -/
def halves (a : Bool) (p : Fin 4) : Option (Fin 4) :=
  if decide (p.val < 2) = a then some p else none

theorem complementary : represents fixed halves ∅ id := by
  intro U V
  constructor
  · apply (supports_iff fixed halves ∅ id).mpr
    intro j
    refine ⟨decide (j.val < 2),fun p hp => ?_⟩
    left
    rcases hp with rfl|⟨_,eq⟩
    · rfl
    simp [halves] at eq
    exact eq.2
  intro eq i
  exact (one_iff _ _ ∅ id).mpr (fun j p src => by
    rcases src with h|⟨_,h⟩ <;> exact .inl h) eq

theorem neither (i : Bool) :
    ¬ (∀ U V, Equivalent (grouped (halves i)) ∅ U V → agrees fixed halves U V) := by
  intro alone
  have sub := (one_iff ∅ (@id (Fin 4)) ∅ (halves i)).mp
    (fun U V eq => (complementary U V).mp (alone U V eq))
  cases i
  · have c := sub 0 (show (1 : Fin 4) ∈ sources ∅ (halves false) 0 from
      Or.inr ⟨by simp,rfl⟩)
    exact (by decide : (1 : Fin 4) ≠ 0) ((c.resolve_left (by decide)).2)
  · have c := sub 2 (show (3 : Fin 4) ∈ sources ∅ (halves true) 2 from
      Or.inr ⟨by simp,rfl⟩)
    exact (by decide : (3 : Fin 4) ≠ 2) ((c.resolve_left (by decide)).2)

end Examples

end Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathCommunity
