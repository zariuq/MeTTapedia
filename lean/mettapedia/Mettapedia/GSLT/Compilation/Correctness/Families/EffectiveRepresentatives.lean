module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedSearch

/-!
# Representatives from an effective supply

Each of finitely many source stages has a supply. At every index the
supply offers finitely many images of that stage, at stages of a
receiving diagram that need not have a last stage. Several questions
are asked together about the images that are chosen. A single receiver
has to answer all of them, and an unsuitable alternative must not hide
a suitable one that is offered at the same or at a later index.

A question is any property of a receiver that a finite search finds
when it is true and that no continuation loses. Commuting squares,
derivable judgments and paths between images are of this kind.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)
open ListedRepresentatives (ranks ranks_onto together)

universe u

namespace Presentation

variable {K : Type u} [SmallCategory K] [DecidableEq K] (Q : Presentation K)

/-- A question about a receiver with one route from every origin.
Routes that the declared equations identify give the same answer. -/
structure Observation {V : Type} (origin : V → K) where
  holds : (k : K) → (∀ v, origin v ⟶ k) → Prop
  test : (k : K) → (∀ v, origin v ⟶ k) → Nat → Bool
  found : ∀ k r, (∃ n, test k r n = true) ↔ holds k r
  later : ∀ {k l : K} (r : ∀ v, origin v ⟶ k) (p : k ⟶ l),
    holds k r → holds l (fun v => r v ≫ p)
  alike : ∀ {k : K} (r s : ∀ v, origin v ⟶ k),
    (∀ v, Q.project.map (r v) = Q.project.map (s v)) → holds k r → holds k s

section Together

variable {Q} {V E : Type} [Finite V] [Finite E] {origin : V → K}
  (asked : E → Q.Observation origin) (free : Q.Free) (certs : Q.Supported)
  {S : Finset K} {edges : List Nat} (good : Q.Inside S edges)
  (inside : ∀ v, origin v ∈ S)

include free certs good in
/-- Questions answered at unrelated receivers have a common receiver.
Its routes also certify the requested part of the diagram. -/
theorem common_receiver :
    (∀ e, ∃ k r, (asked e).holds k r) ↔
      ∃ k word legs, Q.Certified S edges k word legs ∧
        ∀ e, (asked e).holds k (fun v => legs _ (inside v)) := by
  constructor
  · intro each
    let _ : IsFiltered (Quotient Q.relation) := Q.filtered free certs
    let _ := Fintype.ofFinite V
    let seen (e : E) (q : Quotient Q.relation) (r : ∀ v, Q.project.obj (origin v) ⟶ q) : Prop :=
      ∃ s : ∀ v, origin v ⟶ q.as, (∀ v, Q.project.map (s v) = r v) ∧ (asked e).holds q.as s
    have stable : ∀ e {q t} (r : ∀ v, Q.project.obj (origin v) ⟶ q) (p : q ⟶ t),
        seen e q r → seen e t (fun v => r v ≫ p) := by
      rintro e ⟨q⟩ ⟨t⟩ r p ⟨s,same,ok⟩
      obtain ⟨p,rfl⟩ := Q.project.map_surjective (X := q) (Y := t) p
      exact ⟨fun v => s v ≫ p,fun v => by rw [Q.project.map_comp,same],(asked e).later s p ok⟩
    obtain ⟨q,r,all⟩ := together (fun v => Q.project.obj (origin v)) seen stable (fun e => by
      obtain ⟨k,r,ok⟩ := each e
      exact ⟨Q.project.obj k,fun v => Q.project.map (r v),r,fun _ => rfl,ok⟩)
    obtain ⟨k,word,legs,t,checked,commute⟩ := Q.align free certs good origin inside r
    refine ⟨k,word,legs,checked,fun e => ?_⟩
    obtain ⟨s,same,ok⟩ := stable e r t (all e)
    exact (asked e).alike s _ (fun v => (same v).trans (commute v)) ok
  · rintro ⟨k,_,_,_,all⟩ e
    exact ⟨k,_,all e⟩

end Together

section Search

variable {V : Type} [Finite V] {origin : V → K} {m : Nat}
  (origins : List K) (ne : origins ≠ []) (edges : List Nat)
  (inside : ∀ v, origin v ∈ origins.toFinset) (asked : Fin m → Q.Observation origin)

/-- One attempt takes one candidate cone and one rank for every question. -/
def findAll : Nat → Bool :=
  Q.search origins ne edges fun k legs n =>
    (List.finRange m).all fun e =>
      (asked e).test k (fun v => legs _ (inside v)) (ranks m n e)

omit [Finite V] in
theorem findAll_receiver :
    (∃ n, Q.findAll origins ne edges inside asked n = true) ↔
      Q.Inside origins.toFinset edges ∧ ∃ k word legs,
        Q.Certified origins.toFinset edges k word legs ∧
          ∀ e, (asked e).holds k (fun v => legs _ (inside v)) := by
  unfold findAll
  rw [Q.search_iff]
  refine and_congr_right fun _ => exists_congr fun k => exists_congr fun _ =>
    exists_congr fun legs => and_congr_right fun _ => ?_
  simp only [List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨n,ok⟩ e
    exact ((asked e).found ..).mp ⟨_,ok e⟩
  · intro all
    choose n ok using fun e => ((asked e).found ..).mpr (all e)
    obtain ⟨k,eq⟩ := ranks_onto m n
    exact ⟨k,fun e => by rw [eq]; exact ok e⟩

theorem findAll_iff (free : Q.Free) (certs : Q.Supported)
    (good : Q.Inside origins.toFinset edges) :
    (∃ n, Q.findAll origins ne edges inside asked n = true) ↔
      ∀ e, ∃ k r, (asked e).holds k r := by
  rw [Q.findAll_receiver,and_iff_right good]
  exact (common_receiver asked free certs good inside).symm

end Search
end Presentation

/-- Alternatives for finitely many source stages, listed by an index.
At one index there can be several of them, or none. -/
structure Supply (K : Type u) (s : Nat) where
  Alternative : Fin s → Type
  landing : ∀ i, Alternative i → K
  offered : ∀ i, Nat → List (Alternative i)

namespace Supply

section Choice

variable {K : Type u} {s : Nat} (S : Supply K s)

def entry (i : Fin s) (n : Nat) : Option (S.Alternative i) :=
  (S.offered i (diagonal n).1)[(diagonal n).2]?

theorem entry_iff {i : Fin s} {a : S.Alternative i} :
    (∃ n, S.entry i n = some a) ↔ ∃ n, a ∈ S.offered i n := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,List.mem_of_getElem? h⟩
  · rintro ⟨n,h⟩
    obtain ⟨p,hp⟩ := List.getElem?_of_mem h
    obtain ⟨k,eq⟩ := exists_diagonal_eq n p
    exact ⟨k,by simp [entry,eq,hp]⟩

/-- Every source stage takes one alternative. The choices are independent. -/
def pick (n : Nat) : Option (∀ i, S.Alternative i) :=
  if all : ∀ i, (S.entry i (ranks s n i)).isSome then
    some fun i => (S.entry i (ranks s n i)).get (all i)
  else none

def Given (a : ∀ i, S.Alternative i) : Prop := ∀ i, ∃ n, a i ∈ S.offered i n

theorem pick_iff {a : ∀ i, S.Alternative i} :
    (∃ n, S.pick n = some a) ↔ S.Given a := by
  constructor
  · rintro ⟨n,h⟩ i
    unfold pick at h
    split at h
    · cases Option.some.inj h
      exact S.entry_iff.mp ⟨_,(Option.some_get _).symm⟩
    · contradiction
  · intro given
    choose n ok using fun i => S.entry_iff.mpr (given i)
    obtain ⟨k,eq⟩ := ranks_onto s n
    have all : ∀ i, S.entry i (ranks s k i) = some (a i) := fun i => by rw [eq]; exact ok i
    refine ⟨k,?_⟩
    unfold pick
    rw [dite_eq_left fun i => by rw [all]; rfl]
    exact congrArg some (funext fun i => Option.some.inj ((Option.some_get _).trans (all i)))

/-- The places that a receiver has to be connected with: the images that
were chosen and the stages that the question itself declares. -/
def origins (extra : List K) (a : ∀ i, S.Alternative i) : List K :=
  List.ofFn (fun i => S.landing i (a i)) ++ extra

theorem nonempty (some : 0 < s) (extra : List K) (a : ∀ i, S.Alternative i) :
    S.origins extra a ≠ [] := by
  intro empty
  have none := (List.append_eq_nil_iff.mp empty).1
  have len := congrArg List.length none
  simp at len
  omega

end Choice

section Search

variable {K : Type u} [SmallCategory K] [DecidableEq K] {Q : Presentation K}
  {s : Nat} (S : Supply K s)

omit [SmallCategory K] in
theorem landed (extra : List K) (a : ∀ i, S.Alternative i) (i : Fin s) :
    S.landing i (a i) ∈ (S.origins extra a).toFinset :=
  List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

variable {m : Nat} (some : 0 < s) (extra : List K) (edges : List Nat)
  (asked : ∀ a : (∀ i, S.Alternative i),
    Fin m → Q.Observation (fun i => S.landing i (a i)))

/-- The diagonal returns to every choice with arbitrarily large ranks,
so a choice without an answer never stops the others. -/
def search (rank : Nat) : Bool :=
  let (n,k) := diagonal rank
  (S.pick n).any fun a =>
    Q.findAll (S.origins extra a) (S.nonempty some extra a) edges (S.landed extra a) (asked a) k

theorem search_any :
    (∃ n, S.search some extra edges asked n = true) ↔
      ∃ a, S.Given a ∧ ∃ n, Q.findAll (S.origins extra a) (S.nonempty some extra a)
        edges (S.landed extra a) (asked a) n = true := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨a,chosen,ok⟩ := (Option.any_eq_true _ _).mp h
    exact ⟨a,S.pick_iff.mp ⟨_,chosen⟩,_,ok⟩
  · rintro ⟨a,given,k,ok⟩
    obtain ⟨n,chosen⟩ := S.pick_iff.mpr given
    obtain ⟨r,eq⟩ := exists_diagonal_eq n k
    exact ⟨r,by simp [search,eq,chosen,ok]⟩

/-- The search succeeds exactly when some offered choice makes all the
questions true. Each question may first be true at a stage of its own. -/
theorem search_iff (free : Q.Free) (certs : Q.Supported)
    (good : Q.Inside extra.toFinset edges) :
    (∃ n, S.search some extra edges asked n = true) ↔
      ∃ a, S.Given a ∧ ∀ e, ∃ k r, (asked a e).holds k r := by
  rw [S.search_any]
  refine exists_congr fun a => and_congr_right fun _ =>
    Q.findAll_iff _ _ _ _ _ free certs fun n here => ?_
  obtain ⟨d,named,first,last⟩ := good n here
  have more {x : K} (mem : x ∈ extra.toFinset) : x ∈ (S.origins extra a).toFinset :=
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp mem))
  exact ⟨d,named,more first,more last⟩

/-- A successful choice has one receiver for all its questions. -/
theorem search_receiver (good : Q.Inside extra.toFinset edges) :
    (∃ n, S.search some extra edges asked n = true) ↔
      ∃ a, S.Given a ∧ ∃ k word legs,
        Q.Certified (S.origins extra a).toFinset edges k word legs ∧
          ∀ e, (asked a e).holds k (fun i => legs _ (S.landed extra a i)) := by
  rw [S.search_any]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [Q.findAll_receiver]
  refine and_iff_right fun n here => ?_
  obtain ⟨d,named,first,last⟩ := good n here
  have more {x : K} (mem : x ∈ extra.toFinset) : x ∈ (S.origins extra a).toFinset :=
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp mem))
  exact ⟨d,named,more first,more last⟩

end Search
end Supply

#print axioms Presentation.common_receiver
#print axioms Presentation.findAll_iff
#print axioms Supply.search_iff
#print axioms Supply.search_receiver

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
