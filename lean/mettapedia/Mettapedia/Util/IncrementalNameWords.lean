module

public import Mettapedia.Util.IncrementalNameAlignment

/-! # Name obligations for ordered lists with boundaries -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Util.IncrementalNameAlignment
variable {K : Type}

private theorem zip_obeys (p : Equiv.Perm K) (xs ys : List K) (size : xs.length = ys.length) :
    Obeys p (xs.zip ys) ↔ xs.map p = ys := by
  induction xs generalizing ys with
  | nil => obtain rfl := List.length_eq_zero_iff.mp size.symm; simp [Obeys]
  | cons x xs ih =>
    cases ys with
    | nil => cases size
    | cons y ys =>
      rw [List.map_cons,List.cons.injEq,← ih ys (Nat.succ.inj size)]
      change Obeys p ((x,y)::xs.zip ys) ↔ _
      constructor
      · intro all; exact ⟨all _ _ List.mem_cons_self,fun a b h => all a b (List.mem_cons_of_mem _ h)⟩
      · rintro ⟨e,tail⟩ a b h
        rcases List.mem_cons.mp h with eq|mem
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact e
        · exact tail _ _ mem

def groupLinks (xs ys : List (List K)) : Option (Links K) :=
  if xs.map List.length = ys.map List.length then some (xs.flatten.zip ys.flatten) else none

private theorem group_action (p : Equiv.Perm K) (xs ys : List (List K))
    (sizes : xs.map List.length = ys.map List.length) :
    xs.flatten.map p = ys.flatten ↔ xs.map (List.map p) = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases sizes
    | cons y ys =>
      obtain ⟨len,tail⟩ := List.cons.inj sizes
      simp only [List.flatten_cons,List.map_append,List.map_cons,List.cons.injEq]
      rw [← ih _ tail]
      exact ⟨fun h => List.append_inj h (by simpa using len),fun ⟨a,b⟩ => by rw [a,b]⟩

theorem group_forces {xs ys : List (List K)} {r : Links K} (found : groupLinks xs ys = some r)
    (p : Equiv.Perm K) : Obeys p r ↔ xs.map (List.map p) = ys := by
  unfold groupLinks at found; split at found
  · rename_i sizes
    obtain rfl := Option.some.inj found
    exact (zip_obeys p _ _ (by simpa [List.length_flatten] using congrArg List.sum sizes)).trans
      (group_action p xs ys sizes)
  · cases found

theorem group_collects (p : Equiv.Perm K) (xs : List (List K)) :
    (groupLinks xs (xs.map (List.map p))).isSome := by simp [groupLinks,List.map_map,Function.comp_def]

end Mettapedia.Util.IncrementalNameAlignment

