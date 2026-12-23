module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallPopulation

/-!
# Continuous runs of higher-order tasks

A population move chooses one task and changes it by local work or by
a library call. The rest of the population is a frame. Every actual
move projects to this relation. Conversely every such move lifts from
the current store itself when a fresh address exists. In a run the
resulting store is passed to the next step without reconstruction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

open Interface (Frames)
open Worlds.Packages (Term extend)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O P Q Y S G : Type}

open Relation (ReflTransGen)
variable (inspect : View Q Y S)

/-- The abstract machine can use an entry only at its own request.
Local progress is independent of the availability of the library. -/
def Jump (b : Option (Book P Q Y)) (x z : S) : Prop :=
  inspect x = some (.inr z) ∨ ∃ (lib : Book P Q Y) (p : P) (k : Y → S),
    b = some lib ∧ inspect x = some (.inl ((lib p).1,k)) ∧ k (lib p).2 = z

def Pulse (db : O → Option (Book P Q Y)) (before after : Multiset (O × S)) : Prop :=
  ∃ (j : O) (x z : S) (rest : Multiset (O × S)), before = (j,x) ::ₘ rest ∧
    Jump inspect (db j) x z ∧ after = (j,z) ::ₘ rest

variable [DecidableEq O] (X : Frames Tm Hom) (prior : G)
  {s t : World Tm O P Q Y S G}

theorem changed (j : O) (x z : S) :
    (∃ p, Advances inspect (Access.atCut s).slot x j p z) ↔ Jump inspect (books s j) x z := by
  constructor
  · rintro ⟨p,h⟩
    cases h with
    | internal h => exact Or.inl h
    | enter b p q lib e =>
      subst_vars
      exact Or.inr ⟨b,p,_,(books_iff ..).mpr lib,q,rfl⟩
  · rintro (h|⟨b,p,k,lib,v,rfl⟩)
    · exact ⟨_,.internal h⟩
    · exact ⟨_,.enter b p v ((books_iff ..).mp lib) rfl⟩

theorem project (step : (anyTask (O := O) (P := P) X inspect prior).Moves s t) :
    valid X t ∧ books t = books s ∧ Pulse inspect (books s) (tasks s) (tasks t) := by
  obtain ⟨ok,i,o,j,p,z,⟨x,job,h⟩,free,rfl⟩ := (step_iff ..).mp step
  exact ⟨(valid_next ..).mpr ok,directory X s p z job free,
    j,x,z,rest s i,chosen s job,(changed inspect j x z).mp ⟨p,h⟩,
    populated X s p j z free⟩

theorem lift_to {after : Multiset (O × S)} (ok : valid X s)
    (step : Pulse inspect (books s) (tasks s) after)
    {o : O} (fresh : o ∉ s.present) :
    ∃ t, (anyTask (O := O) (P := P) X inspect prior).Moves s t ∧ tasks t = after := by
  obtain ⟨j,x,z,r,before,action,rfl⟩ := step
  have inside : (j,x) ∈ tasks s := before.symm ▸ Multiset.mem_cons_self _ _
  obtain ⟨i,job⟩ := (member s j x).mp inside
  obtain ⟨p,h⟩ := (changed inspect j x z).mpr action
  have rem : rest s i = r := (Multiset.cons_inj_right _).mp ((chosen s job).symm.trans before)
  refine ⟨next X s (i,o,p) (j,z), (step_iff ..).mpr ⟨ok,i,o,j,p,z,⟨x,job,h⟩,fresh,rfl⟩,?_⟩
  rw [populated X s p j z fresh, rem]

theorem walk (path : ReflTransGen (anyTask (O := O) (P := P) X inspect prior).Moves s t) :
    books t = books s ∧ ReflTransGen (Pulse inspect (books s)) (tasks s) (tasks t) := by
  induction path with
  | refl => exact ⟨rfl,.refl⟩
  | tail _ step ih =>
    obtain ⟨_,eq,p⟩ := project inspect X prior step
    rw [ih.1] at p
    exact ⟨eq.trans ih.1,.tail ih.2 p⟩

variable [Infinite O]

theorem run_iff (ok : valid X s) (after : Multiset (O × S)) :
    (∃ t, ReflTransGen (anyTask (O := O) (P := P) X inspect prior).Moves s t ∧ tasks t = after) ↔
      ReflTransGen (Pulse inspect (books s)) (tasks s) after := by
  constructor
  · rintro ⟨t,path,rfl⟩
    exact (walk inspect X prior path).2
  · intro path
    induction path with
    | refl => exact ⟨s,.refl,rfl⟩
    | tail _ step ih =>
      obtain ⟨t,path,rfl⟩ := ih
      have still : valid X t := by
        cases path with
        | refl => exact ok
        | tail _ edge => exact (project inspect X prior edge).1
      rw [← (walk inspect X prior path).1] at step
      obtain ⟨o,fresh⟩ := Infinite.exists_notMem_finset t.present
      obtain ⟨u,edge,e⟩ := lift_to inspect X prior still step fresh
      exact ⟨u,path.tail edge,e⟩

omit [DecidableEq O] [Infinite O] in
theorem singleton {db : O → Option (Book P Q Y)} {j : O} {x : S} {ts : Multiset (O × S)} :
    Pulse inspect db {(j,x)} ts ↔ ∃ z, Jump inspect (db j) x z ∧ ts = {(j,z)} := by
  constructor
  · rintro ⟨k,y,z,r,h,act,rfl⟩
    have mem : (k,y) ∈ ({(j,x)} : Multiset (O × S)) := h.symm ▸ Multiset.mem_cons_self _ _
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp mem)
    have empty : r = 0 := (Multiset.cons_inj_right _).mp h.symm
    exact ⟨z,act,by rw [empty];rfl⟩
  · rintro ⟨z,act,rfl⟩
    exact ⟨j,x,z,0,rfl,act,rfl⟩

omit [DecidableEq O] [Infinite O] in
theorem single_walk {db : O → Option (Book P Q Y)} {j : O} {x z : S} :
    ReflTransGen (Pulse inspect db) {(j,x)} {(j,z)} ↔
      ReflTransGen (Jump inspect (db j)) x z := by
  constructor
  · intro path
    have invariant {ts : Multiset (O × S)}
        (p : ReflTransGen (Pulse inspect db) {(j,x)} ts) :
        ∃ y, ReflTransGen (Jump inspect (db j)) x y ∧ ts = {(j,y)} := by
      induction p with
      | refl => exact ⟨x,.refl,rfl⟩
      | tail _ step ih =>
        obtain ⟨y,h,rfl⟩ := ih
        obtain ⟨w,act,eq⟩ := (singleton inspect).mp step
        exact ⟨w,h.tail act,eq⟩
    obtain ⟨y,h,eq⟩ := invariant path
    have same := (Prod.mk.inj (Multiset.singleton_inj.mp eq)).2
    exact same ▸ h
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ act ih => exact ih.tail ((singleton inspect).mpr ⟨_,act,rfl⟩)

theorem one_iff (ok : valid X s) {j : O} {x : S} (one : tasks s = {(j,x)})
    {b : Book P Q Y} (held : books s j = some b) (z : S) :
    (∃ t, ReflTransGen (anyTask (O := O) (P := P) X inspect prior).Moves s t ∧ tasks t = {(j,z)}) ↔
      ReflTransGen (Jump inspect (some b)) x z := by
  rw [run_iff inspect X prior ok,one,single_walk,held]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls
