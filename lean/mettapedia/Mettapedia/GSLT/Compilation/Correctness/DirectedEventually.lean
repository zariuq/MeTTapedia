module

public import Mathlib.Order.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Directed-colimit eventual truth and finite-support preservation

Along an increasing chain of finite approximations indexed by `Nat`, a
finitely supported (compact) observation holds at the colimit if and only
if it holds at all sufficiently large stages. The same tail filter closes
under finite conjunctions, finite universal quantifiers, existential
witnesses, and proof-irrelevant guarded checks.

Two negative controls delimit the principle:
- Infinite universal quantification (`∀ k : Nat`) does not commute with
  eventual truth, even for monotone families.
- Negation and absence do not commute with eventual truth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DirectedEventually

/-- Truth at all sufficiently large stages along the `Nat`-indexed chain. -/
def Eventually (p : Nat → Prop) : Prop :=
  ∃ n, ∀ m ≥ n, p m

namespace Eventually

theorem of_const {p : Prop} (h : p) : Eventually (fun _ => p) :=
  ⟨0, fun _ _ => h⟩

theorem mono {p q : Nat → Prop} (h : ∀ m, p m → q m) :
    Eventually p → Eventually q
  | ⟨n, hp⟩ => ⟨n, fun m le => h m (hp m le)⟩

theorem and {p q : Nat → Prop} :
    Eventually p → Eventually q → Eventually (fun m => p m ∧ q m)
  | ⟨n, hp⟩, ⟨k, hq⟩ =>
      ⟨max n k, fun m le =>
        ⟨hp m (le_trans (le_max_left _ _) le), hq m (le_trans (le_max_right _ _) le)⟩⟩

theorem and_iff {p q : Nat → Prop} :
    Eventually (fun m => p m ∧ q m) ↔ Eventually p ∧ Eventually q :=
  ⟨fun h => ⟨h.mono (fun _ x => x.1), h.mono (fun _ x => x.2)⟩,
   fun ⟨hp, hq⟩ => hp.and hq⟩

theorem forall_mem {α : Type*} {p : α → Nat → Prop} :
    ∀ {xs : List α}, (∀ a ∈ xs, Eventually (p a)) → Eventually (fun m => ∀ a ∈ xs, p a m)
  | [], _ => ⟨0, fun _ _ _ h => nomatch h⟩
  | a :: xs, h =>
      ((h a List.mem_cons_self).and
        (forall_mem (fun b hb => h b (List.mem_cons_of_mem a hb)))).mono
        (fun _ ⟨ha, hxs⟩ b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ha
          · exact hxs b hb)

theorem exists_of {α : Type*} {p : α → Nat → Prop} :
    (∃ a, Eventually (p a)) → Eventually (fun m => ∃ a, p a m)
  | ⟨a, ha⟩ => ha.mono (fun _ h => ⟨a, h⟩)

theorem witness {p : Nat → Prop} : Eventually p → ∃ n, p n
  | ⟨n, h⟩ => ⟨n, h n (le_refl n)⟩

/-- Generic directed-colimit preservation for a monotone, compact observation:
if every finite stage implies the colimit observation and every colimit
observation is finitely supported along the chain, the colimit agrees with
eventual truth along the chain. -/
theorem colimit_iff {Stage : Type*} {Obs : Stage → Prop}
    {stage : Nat → Stage} {lim : Stage}
    (up : ∀ m, Obs (stage m) → Obs lim)
    (compact : Obs lim → Eventually (fun m => Obs (stage m))) :
    Obs lim ↔ Eventually (fun m => Obs (stage m)) :=
  ⟨compact, fun ⟨n, h⟩ => up n (h n (le_refl n))⟩

/-- Existential stage discovery for a monotone, compact observation. -/
theorem exists_iff {Stage : Type*} {Obs : Stage → Prop}
    {stage : Nat → Stage} {lim : Stage}
    (up : ∀ m, Obs (stage m) → Obs lim)
    (compact : Obs lim → Eventually (fun m => Obs (stage m))) :
    Obs lim ↔ ∃ n, Obs (stage n) :=
  ⟨fun h => (compact h).witness, fun ⟨n, h⟩ => up n h⟩

/-- A guarded check whose predicate eventually succeeds eventually returns the
unique checked witness. -/
theorem dite_some {α : Type*} {run : Nat → Bool}
    {mk : ∀ m, run m = true → α} {v : α}
    (agree : ∀ m (h : run m = true), mk m h = v)
    (ok : Eventually (fun m => run m = true)) :
    Eventually (fun m => (if h : run m = true then some (mk m h) else none) = some v) :=
  ok.mono fun m hm => by simp only [hm, ↓reduceDIte, agree m hm]

end Eventually

/-! ## Negative controls -/

/-- **Infinite universal quantification does not commute with eventual truth.**
Every natural number `k` eventually satisfies `k ≤ m`, yet no finite stage
satisfies `∀ k : Nat, k ≤ m`. -/
theorem not_forall_nat :
    ∃ p : Nat → Nat → Prop,
      (∀ k, Eventually (fun m => p k m)) ∧ ¬ Eventually (fun m => ∀ k, p k m) := by
  refine ⟨fun k m => k ≤ m, fun k => ⟨k, fun m le => le⟩, ?_⟩
  rintro ⟨n, h⟩
  have impossible := h n (le_refl n) (n + 1)
  omega

/-- **Negation / absence does not commute with eventual truth.**
An oscillating predicate is neither eventually true nor eventually false, so
`¬ Eventually p` does not imply `Eventually (fun m => ¬ p m)`. -/
theorem not_negation :
    ∃ p : Nat → Prop, ¬ Eventually p ∧ ¬ Eventually (fun m => ¬ p m) := by
  refine ⟨fun m => m % 2 = 0, ?_, ?_⟩
  · rintro ⟨n, h⟩
    have odd := h (2 * n + 1) (by omega)
    omega
  · rintro ⟨n, h⟩
    have even := h (2 * n) (by omega)
    omega

/-- **Monotone families still fail finite-stage absence of unreached elements.**
Even when every predicate `p k` is monotone and eventually true, every finite
stage leaves some `k` unsatisfied, so absence of a counterexample fails at
every finite stage. -/
theorem not_monotone_global_absence :
    ∃ p : Nat → Nat → Prop,
      (∀ k m n, m ≤ n → p k m → p k n) ∧
      (∀ k, Eventually (fun m => p k m)) ∧
      (∀ m, ∃ k, ¬ p k m) :=
  ⟨fun k m => k < m,
   fun _ _ _ le hk => Nat.lt_of_lt_of_le hk le,
   fun k => ⟨k + 1, fun _ le => le⟩,
   fun m => ⟨m, Nat.lt_irrefl m⟩⟩

#print axioms Eventually.colimit_iff
#print axioms Eventually.exists_iff
#print axioms Eventually.dite_some
#print axioms Eventually.forall_mem
#print axioms not_forall_nat
#print axioms not_negation
#print axioms not_monotone_global_absence

end Mettapedia.GSLT.Compilation.Correctness.DirectedEventually
