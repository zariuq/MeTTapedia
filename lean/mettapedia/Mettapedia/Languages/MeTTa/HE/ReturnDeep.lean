module

public import Mettapedia.Languages.MeTTa.HE.ReturnDelivery
public import Mettapedia.Languages.MeTTa.HE.EvaluatedValues.Calculus

/-!
# Where marking can stop

Completing a constructor marks its nonempty expressions recursively.
A mark at a root alone need not mean the same thing. This module
characterizes exactly when the recursive traversal can stop at marks
on its path. It also checks the alternative sufficient condition that
all fields are already complete, which permits one fresh root mark.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns

open EvaluatedValues (MAtom)

mutual
def complete (stop : Bool) : MAtom → MAtom
  | .expr b cs =>
    if cs.isEmpty || (b && stop) then .expr b cs
    else .expr true (completeList stop cs)
  | t => t

def completeList (stop : Bool) : List MAtom → List MAtom
  | [] => []
  | x :: xs => complete stop x :: completeList stop xs
end

theorem complete_list (stop : Bool) (cs : List MAtom) :
    completeList stop cs = cs.map (complete stop) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [completeList, ih, List.map_cons]

theorem complete_expr (stop b : Bool) (cs : List MAtom) :
    complete stop (.expr b cs) =
      if cs.isEmpty || (b && stop) then .expr b cs
      else .expr true (cs.map (complete stop)) := by
  rw [complete,complete_list]

theorem preserves_atom (stop : Bool) (t : MAtom) :
    (complete stop t).erase = t.erase := by
  induction t using MAtom.induction with
  | expr b cs ih =>
    rw [complete_expr]
    split
    · rfl
    simp only [MAtom.erase_expr, List.map_map]
    exact congrArg _ (List.map_eq_map_iff.mpr ih)
  | _ => rfl

inductive Full : MAtom → Prop where
  | symbol (s) : Full (.symbol s)
  | var (v) : Full (.var v)
  | grounded (g) : Full (.grounded g)
  | empty (b) : Full (.expr b [])
  | held {cs} (fields : ∀ c ∈ cs, Full c) : Full (.expr true cs)

inductive Sealed : MAtom → Prop where
  | symbol (s) : Sealed (.symbol s)
  | var (v) : Sealed (.var v)
  | grounded (g) : Sealed (.grounded g)
  | held {cs} (fields : ∀ c ∈ cs, Full c) : Sealed (.expr true cs)
  | fresh {cs} (fields : ∀ c ∈ cs, Sealed c) : Sealed (.expr false cs)

private theorem map_self (f : MAtom → MAtom) (cs : List MAtom) :
    cs.map f = cs ↔ ∀ c ∈ cs, f c = c := by
  simpa only [List.map_id,id_eq] using
    (List.map_eq_map_iff (l := cs) (f := f) (g := id))

theorem full_iff (t : MAtom) : complete false t = t ↔ Full t := by
  induction t using MAtom.induction with
  | expr b cs ih =>
    cases cs with
    | nil => exact iff_of_true rfl (.empty _)
    | cons x xs =>
      rw [complete_expr]
      simp only [List.isEmpty_cons, Bool.and_false, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, MAtom.expr.injEq, map_self]
      constructor
      · rintro ⟨rfl,all⟩
        exact .held (fun c h => (ih c h).mp (all c h))
      · intro full
        cases full with
        | held fields => exact ⟨rfl,fun c h => (ih c h).mpr (fields c h)⟩
  | symbol s => exact iff_of_true rfl (.symbol s)
  | var v => exact iff_of_true rfl (.var v)
  | grounded g => exact iff_of_true rfl (.grounded g)

theorem complete_full (t : MAtom) : Full (complete false t) := by
  induction t using MAtom.induction with
  | symbol s => exact .symbol _
  | var v => exact .var _
  | grounded g => exact .grounded _
  | expr b cs ih =>
    cases cs with
    | nil => exact .empty _
    | cons x xs =>
      rw [complete_expr, ite_eq_right (by simp)]
      apply Full.held
      intro c h
      obtain ⟨c',inList,rfl⟩ := List.mem_map.mp h
      exact ih c' inList

theorem complete_twice (t : MAtom) : complete false (complete false t) = complete false t :=
  (full_iff _).mpr (complete_full t)

/-- Checking only the current mark is exact precisely when every
subtree hidden below such a mark has complete fields. -/
theorem stop_iff (t : MAtom) : complete true t = complete false t ↔ Sealed t := by
  induction t using MAtom.induction with
  | symbol s => exact iff_of_true rfl (.symbol s)
  | var v => exact iff_of_true rfl (.var v)
  | grounded g => exact iff_of_true rfl (.grounded g)
  | expr b cs ih =>
    cases b with
    | true =>
      have fixed : complete true (.expr true cs) = .expr true cs := by
        simp [complete_expr]
      rw [fixed,eq_comm,full_iff]
      constructor
      · intro h
        cases h with
        | empty => exact .held (by simp)
        | held fields => exact .held fields
      · intro h; cases h with | held fields => exact .held fields
    | false =>
      cases cs with
      | nil => exact iff_of_true rfl (.fresh (by simp))
      | cons x xs =>
        rw [complete_expr,complete_expr]
        simp only [List.isEmpty_cons, Bool.false_and, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, MAtom.expr.injEq, true_and, List.map_eq_map_iff]
        constructor
        · intro agree
          exact .fresh (fun c h => (ih c h).mp (agree c h))
        · intro valid
          cases valid with
          | fresh fields => exact fun c h => (ih c h).mpr (fields c h)

/-- The fresh empty tuple preserves its previous bit. -/
def root : MAtom → MAtom
  | .expr _ (x :: xs) => .expr true (x :: xs)
  | x => x

theorem root_iff (b : Bool) (cs : List MAtom) :
    complete false (.expr b cs) = root (.expr b cs) ↔ ∀ c ∈ cs, Full c := by
  cases cs with
  | nil => exact iff_of_true rfl (by simp)
  | cons c cs =>
    rw [complete_expr, ite_eq_right (by simp),root]
    simp only [MAtom.expr.injEq, true_and, map_self,full_iff]

theorem marked_quote :
    let inner := MAtom.expr false [.symbol "f"]
    let outer := MAtom.expr true [.symbol "quote",inner]
    complete true outer ≠ complete false outer ∧
    root outer ≠ complete false outer ∧
    (complete true outer).erase = (complete false outer).erase := by
  dsimp only
  refine ⟨?_,?_,by rw [preserves_atom,preserves_atom]⟩ <;>
    simp [complete_expr,root]

end Mettapedia.Languages.MeTTa.HE.Returns
