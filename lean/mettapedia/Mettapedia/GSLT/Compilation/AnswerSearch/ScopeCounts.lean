module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeFamilies

/-!
# Multiplicity survives filtering and weakening

Each entry assumes a type for the original variable. The premise
opens a new binder, so it requests index one. Each assumption from
family zero gives one distinct proof. Interleaving any number of
other families changes neither the visibility nor the count.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.ScopeCollision.Family

open Hosting.Premises
open ModedInferences
open Mettapedia.Languages.MeTTa.PeTTa
open CompletedEquations PeTTaExecution

def many (tags : List Nat) : Q :=
  ⟨[sort],tags.map (fun i => ⟨⟨.idx 0,answer⟩,i⟩),key⟩

theorem outer (tags : List Nat) :
    Dictionary.values ((page restricted).inputs (many tags)) = [] := by
  induction tags with
  | nil => rfl
  | cons i tags ih => exact ih

theorem visible (tags : List Nat) :
    Dictionary.values ((page restricted).inputs (below (many tags))) =
      List.replicate (tags.count 0) answer := by
  induction tags with
  | nil => rfl
  | cons i tags ih =>
    cases i with
    | zero =>
      rw [List.count_cons_self,List.replicate_succ]
      exact congrArg (answer :: ·) ih
    | succ i =>
      rw [List.count_cons_of_ne (by simp)]
      exact ih

theorem premise_result (tags : List Nat) :
    ((page restricted).equations tests).runs .written (below (many tags))
      (.done (List.replicate (tags.count 0) answer)) := by
  rw [Equations.unfold_at _ .written (below (many tags)),Page.split_definition,code,visible,
    ite_eq_right (show key ≠ (below (many tags)).input from by intro e;cases e)]
  simpa only [List.append_nil] using Dictionary.expanded_done
    (ρ := ((page restricted).equations tests).runs .written) (c := .empty)
    (ys := []) (Or.inr rfl) (List.replicate (tags.count 0) answer)

theorem completed (tags : List Nat) :
    ((page restricted).equations tests).runs .written (many tags)
      (.done (List.replicate (tags.count 0) answer)) := by
  rw [Equations.unfold_at _ .written (many tags),Page.split_definition,code,outer,
    ite_eq_left (show key = (many tags).input from rfl)]
  refine Or.inl ⟨_,[],Search.bind_done.mpr ⟨_,Or.inr (premise_result tags),?_⟩,
    Or.inr rfl,(List.append_nil _).symm⟩
  generalize tags.count 0 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨[answer],_,by simp [Code.eval,Search.start,Search.exactList],ih,rfl⟩

/-- The count is computed at the source, independently of the size
or representation of the machine's call stack. -/
theorem multiplicity (tags : List Nat) (w : World) :
    program.equations.length = 4 ∧
    ReturnsBag layout program (.inr (many tags)) w (Multiset.replicate (tags.count 0) answer) w ∧
    Nat.card {t // CallReturn.Evaluation (ModedInferences.program
      (single restricted) (page restricted).supplies) (.call (many tags)) answer t} =
      tags.count 0 := by
  have done : ReturnsBag layout program (.inr (many tags)) w
      (Multiset.replicate (tags.count 0) answer) w := by
    rw [returns,← (page restricted).definition_eq tests,← compile_iff]
    exact ⟨⟨_,completed tags,rfl⟩,rfl⟩
  refine ⟨rfl,done,?_⟩
  have count := (page restricted).counts tests restricted_moded
    (Frame.implements (page restricted) encode views [arm] tests faithful shape)
    faithful done answer
  rw [← count.2.2.2]
  simp

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.ScopeCollision.Family
