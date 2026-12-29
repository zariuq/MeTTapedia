module

public import Mettapedia.Machines.ConstraintPropagation.VisibleProjection
public import Mathlib.Data.Set.Finite.Basic

/-!
# Discharging finite exclusions on private variables

A hidden variable that occurs only in a finite set of exclusions
has a witness whenever its domain has another value. Several such
variables can be chosen together, without changing any coordinates
on which the rest of the proof depends. A second condition reading
one of them can invalidate the erasure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.PrivateExclusions

open DomainProjection VisibleProjection

variable {Q A : Type*} {V : Q → Type*}

def avoids (H : Set Q) (bans : Menus V) : Law V :=
  {w | ∀ q ∈ H, w q ∉ bans q}

theorem reads (H : Set Q) (bans : Menus V) : Reads (avoids H bans) H := by
  intro u v hu same q hq
  have eq : u q = v q := congrFun same ⟨q, hq⟩
  rw [← eq]
  exact hu q hq

/-- Hold all other coordinates fixed. No search order on the domain
is required and different coordinates can have different types. -/
theorem witness_iff (w : ∀ q, V q) (H : Set Q) (bans : Menus V) :
    w ∈ visible Hᶜ (avoids H bans) ↔ ∀ q ∈ H, ∃ x, x ∉ bans q := by
  classical
  constructor
  · intro h q hq
    obtain ⟨u, hu, _⟩ := mem_visible.mp h
    exact ⟨u q, hu q hq⟩
  · intro fresh
    let u : ∀ q, V q := fun q => if h : q ∈ H then Classical.choose (fresh q h) else w q
    apply mem_visible.mpr
    refine ⟨u, ?_, ?_⟩
    · intro q hq
      simpa only [u, dite_eq_left hq] using Classical.choose_spec (fresh q hq)
    · intro q hq
      exact dite_eq_right hq

/-- Adding private exclusions does not strengthen the restriction on
the caller. The rest of the proof can correlate all its coordinates. -/
theorem project {S U H : Set Q} {law : Law V} (bans : Menus V)
    (support : Reads law U) (apart : Disjoint (S ∪ U) H)
    (fresh : ∀ q ∈ H, ∃ x, x ∉ bans q) :
    visible S (law ∩ avoids H bans) = visible S law := by
  ext w
  constructor
  · rintro ⟨u, hu, eq⟩
    exact ⟨u, hu.1, eq⟩
  · intro h
    obtain ⟨u, hu, same⟩ := mem_visible.mp h
    obtain ⟨v, hv, agree⟩ := mem_visible.mp ((witness_iff u H bans).mpr fresh)
    have fixed : ∀ q ∈ S ∪ U, v q = u q :=
      fun q hq => agree q (fun inH => Set.disjoint_left.mp apart hq inH)
    refine mem_visible.mpr ⟨v, ⟨support hu ?_, hv⟩, ?_⟩
    · funext i
      exact (fixed i (.inr i.property)).symm
    · exact fun q hq => (fixed q (.inl hq)).trans (same q hq)

theorem infinite_project {S U H : Set Q} {law : Law V} (bans : Menus V)
    (support : Reads law U) (apart : Disjoint (S ∪ U) H)
    (large : ∀ q ∈ H, Infinite (V q)) :
    visible S (law ∩ avoids H bans) = visible S law := by
  apply project bans support apart
  intro q hq
  let _ := large q hq
  exact (bans q).exists_notMem

/-- Discharging one family per occurrence does not reorder or
multiply answers, including equal answers with different exclusions. -/
theorem reopen_rows {S U H : Set Q} (rows : List (A × Law V × Menus V))
    (apart : Disjoint (S ∪ U) H) (large : ∀ q ∈ H, Infinite (V q))
    (support : ∀ r ∈ rows, Reads r.2.1 U) (w : ∀ q, V q) :
    reopen S (rows.map fun r => (r.1, r.2.1 ∩ avoids H r.2.2)) w =
      reopen S (rows.map fun r => (r.1, r.2.1)) w := by
  classical
  induction rows with
  | nil => simp [reopen]
  | cons r rs ih =>
    have step := infinite_project (S := S) r.2.2 (support r (by simp)) apart large
    have tail := ih (fun x hx => support x (List.mem_cons_of_mem _ hx))
    simp only [reopen] at tail ⊢
    simp only [List.map_cons, List.filter_cons, step]
    split <;> simp only [List.map_cons, tail]

/-- A second test can require the one excluded value. Even an infinite
domain and a closed result do not permit discarding that joint test. -/
theorem shared_exclusion :
    let V := fun _ : Unit => Nat
    let eq : Law V := {u | u () = 0}
    let forbidden : Menus V := fun _ => {0}
    let w : ∀ q, V q := fun _ => 0
    reopen ∅ [(7, eq), (7, eq ∩ avoids Set.univ forbidden)] w = [7] ∧
    reopen ∅ [(7, eq), (7, eq)] w = [7, 7] := by
  classical
  intro V eq forbidden w
  have ok : w ∈ visible ∅ eq := ⟨w, rfl, rfl⟩
  have bad : w ∉ visible ∅ (eq ∩ avoids Set.univ forbidden) := by
    rintro ⟨u, ⟨hu, ban⟩, _⟩
    exact ban () (Set.mem_univ _) (Finset.mem_singleton.mpr hu)
  simp [reopen, ok, bad]

end Mettapedia.Machines.ConstraintPropagation.PrivateExclusions
