module

public import Mettapedia.Machines.MatchInformation
public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Information available to an adaptive reader of a space

A key addresses an entire ordered list of refinements. Distinct keys
may have equal values. On this interface an unread key is free to
contain any finite list. Repeated reads, probes outside the index,
and the order chosen by the reader confer no extra information.

The realization lemma requires distinct keys in the index. Repeated
occurrences of a *key* must agree in a real store. Repeated payloads,
including those in a single bucket, have no such restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open ReadOnlyQuery

variable {K A B : Type} [DecidableEq K] {keys seen : List K}
  {s t : K → List A} {xs ys : List A} {ps : List (Fit A)}

def evidence (s : K → List A) (seen : List K) : List K → List (Fit A)
  | [] => []
  | k :: ks =>
      if k ∈ seen then (s k).map Fit.hit ++ evidence s seen ks
      else .defer :: evidence s seen ks

theorem extend_hits : Extends (xs.map Fit.hit ++ ps) ys ↔
    ∃ tail, ys = xs ++ tail ∧ Extends ps tail := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append]
    constructor
    · intro h
      cases h with
      | next here rest =>
        obtain ⟨tail, rfl, ok⟩ := ih.mp rest
        exact ⟨tail, by rw [here.found]; rfl, ok⟩
    · rintro ⟨tail, rfl, ok⟩
      exact Extends.next (xs := [x]) (ys := xs ++ tail) (.hit x) ((ih (ys := xs ++ tail)).mpr ⟨tail, rfl, ok⟩)

/-- The set of possible ordered results agrees exactly with the
completions of the observed fragments. -/
theorem realizable (distinct : keys.Nodup) :
    Extends (evidence s seen keys) xs ↔
      ∃ t, (∀ k ∈ seen, t k = s k) ∧ keys.flatMap t = xs := by
  induction keys generalizing xs with
  | nil =>
    simp only [evidence, List.flatMap_nil]
    constructor
    · intro h; cases h; exact ⟨s, fun _ _ => rfl, rfl⟩
    · rintro ⟨_, _, rfl⟩; exact .endList
  | cons k ks ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [evidence]
    split
    · next yes =>
      rw [extend_hits]
      constructor
      · rintro ⟨ys, rfl, rest⟩
        obtain ⟨t, agree, rfl⟩ := (ih tail).mp rest
        exact ⟨t, agree, by rw [List.flatMap_cons, agree k yes]⟩
      · rintro ⟨t, agree, rfl⟩
        exact ⟨_, by rw [List.flatMap_cons, agree k yes], (ih tail).mpr ⟨t, agree, rfl⟩⟩
    · next no =>
      constructor
      · intro h
        cases h with
        | @next _ _ here _ _ rest =>
          obtain ⟨t, agree, rfl⟩ := (ih tail).mp rest
          refine ⟨Function.update t k here, fun j mem => ?_, ?_⟩
          · have diff : j ≠ k := fun eq => no (eq ▸ mem)
            rw [Function.update_of_ne diff, agree j mem]
          · rw [List.flatMap_cons, Function.update_self]
            congr 1
            simp only [List.flatMap_def]
            congr 1
            apply List.map_congr_left
            intro j mem
            have diff : j ≠ k := fun eq => fresh (eq ▸ mem)
            exact Function.update_of_ne diff _ _
      · rintro ⟨t, agree, rfl⟩
        rw [List.flatMap_cons]
        exact .next (.defer _) ((ih tail).mpr ⟨t, agree, rfl⟩)

def probes (s : K → List A) (p : Program K (List A) B) := (run s p).reads.map Prod.fst

/-- An arbitrary correct decision tree, including a tree that decides
what to read next from the list it just obtained, has to force its
answer by its completed observations alone. -/
theorem sufficient (distinct : keys.Nodup) (s : K → List A) (see : List A → B)
    (p : Program K (List A) B)
    (correct : ∀ t, (run t p).answer = see (keys.flatMap t)) :
    Forced (evidence s (probes s p) keys) see (run s p).answer := by
  intro xs h
  obtain ⟨t, agree, rfl⟩ := (realizable distinct).mp h
  have ok : Agrees t (run s p).reads := by
    intro pair hit
    exact (agree _ (List.mem_map_of_mem hit)).trans (run_agrees s p pair hit)
  rw [← correct, run_eq_of_agrees s t p ok]

end Mettapedia.Machines.PreparedQuery
