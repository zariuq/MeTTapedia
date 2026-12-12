module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder
public import Mettapedia.Machines.VisiblePrefixAdapter.AttemptWords

/-! # Exact order admission when a visitor can stop after k attempts
Only occurrences that can never match may exchange positions invisibly
to every successful-offer/inspection window. A disjoint clause is not
necessarily a dead clause. Counts here are matcher attempts, not guest
evaluation fuel, arbitrary side effects, or the identities of failures. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder.Attempts
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open PeTTaStoredApplication (Slot Hit named select)
open Mettapedia.Machines.VisiblePrefixAdapter (run start answers all_budgets_iff)
open ValuePatternLanguage (overlap overlap_iff)

def alive (s : Slot) := (overlap s.2.arguments s.2.arguments).isSome
def mark (s : Slot) : Option Nat := if alive s then some s.1 else none

private theorem live_iff (s : Slot) : alive s=true ↔ ∃ vs h, select vs s=some h := by
  rw [alive,overlap_iff]; constructor
  · rintro ⟨vs,⟨e,good⟩,_⟩; exact ⟨vs,⟨s.1,s.2,e⟩,by simp [select,good]⟩
  · rintro ⟨vs,h,hit⟩; exact ⟨vs,⟨h.bindings,(cited hit).2⟩,⟨h.bindings,(cited hit).2⟩⟩

private theorem dead (s : Slot) (no : alive s=false) (vs : List Atom) : select vs s=none := by
  cases h : select vs s with
  | none => rfl
  | some v => have yes := (live_iff s).mpr ⟨vs,v,h⟩; simp [no] at yes

private theorem one (a b : Slot) (identified : a.1=b.1 → a=b) :
    mark a=mark b ↔ ∀ vs, select vs a=select vs b := by
  constructor
  · intro ranks vs
    cases l : alive a <;> cases r : alive b <;> simp [mark,l,r] at ranks
    · rw [dead a l,dead b r]
    · rw [identified ranks]
  · intro same
    cases l : alive a with
    | true =>
      obtain ⟨vs,h,first⟩ := (live_iff a).mp l
      have second : select vs b=some h := (same vs).symm.trans first
      have both := (cited first).1.symm.trans (cited second).1
      rw [identified both]
    | false =>
      cases r : alive b with
      | false => simp [mark,l,r]
      | true =>
        obtain ⟨vs,h,hit⟩ := (live_iff b).mp r
        have no := (same vs).symm.trans (dead a l vs)
        rw [hit] at no; cases no

private theorem all_slots (xs ys : List Slot) (len : xs.length=ys.length)
    (identified : ∀ a ∈ xs, ∀ b ∈ ys,a.1=b.1 → a=b) :
    xs.map mark=ys.map mark ↔ ∀ vs, xs.map (select vs)=ys.map (select vs) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => cases len
    | cons b ys =>
      have first := one a b (identified a (List.mem_cons_self ..) b (List.mem_cons_self ..))
      have later := ih ys (Nat.succ.inj len) (fun x mx y my =>
        identified x (List.mem_cons_of_mem _ mx) y (List.mem_cons_of_mem _ my))
      constructor
      · intro same vs; obtain ⟨head,tail⟩ := List.cons.inj same
        exact congrArg₂ List.cons (first.mp head vs) (later.mp tail vs)
      · intro all_; exact congrArg₂ List.cons (first.mpr (fun vs => (List.cons.inj (all_ vs)).1))
          (later.mpr (fun vs => (List.cons.inj (all_ vs)).2))

def qualify (atoms : List Atom) (h : String) (p : List Slot) := p.map mark == (named atoms h).map mark

theorem exact (atoms : List Atom) (h : String) (p : List Slot) (origins : p.Perm (named atoms h)) :
    qualify atoms h p=true ↔ ∀ vs demand fuel,
      answers (run (select vs) fuel (start demand p))=answers (run (select vs) fuel (start demand (named atoms h))) := by
  rw [qualify,beq_iff_eq,all_slots _ _ origins.length_eq]
  · exact ⟨fun all_ vs => (all_budgets_iff (select vs) (select vs) p (named atoms h) origins.length_eq).mpr (all_ vs),
      fun all_ vs => (all_budgets_iff (select vs) (select vs) p (named atoms h) origins.length_eq).mp (all_ vs)⟩
  · have unique : ((named atoms h).map Prod.fst).Nodup :=
      List.pairwise_map.mpr ((named_order atoms h).imp (fun lt => Nat.ne_of_lt lt))
    intro a ma b mb
    exact List.inj_on_of_nodup_map unique (origins.mem_iff.mp ma) mb

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder.Attempts

