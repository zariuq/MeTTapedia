module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Edits

/-!
# Validating one call in a growing function

An update increments the revision of the posting it changed. A call
reads its own revision and the wildcard revision. Revisions never go
backwards during this history. A matching pair means precisely that
no intervening write targeted either posting. A changed pair can of
course signal an edit subsequently undone.

The keys must cover all lookups. A change to how the keys themselves
are computed requires separate treatment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

def Edit.item {R : Type*} : Edit R → Row R
  | .put e | .erase e => e

abbrev Clock (K : Type*) := Option K → Nat

variable {K R P : Type*} [DecidableEq K] (key : R → Option K)

def tick (clock : Clock K) (e : Edit R) : Clock K :=
  let loc := key e.item.2
  Function.update clock loc (clock loc + 1)

def revisions (clock : Clock K) (edits : List (Edit R)) : Clock K :=
  edits.foldl (tick key) clock

def stamp (clock : Clock K) (q : K) := (clock none, clock (some q))

theorem grows (e : Edit R) (clock : Clock K) (loc : Option K) :
    clock loc ≤ tick key clock e loc := by
  by_cases hit : loc = key e.item.2
  · subst loc
    simp [tick]
  · simp [tick,Function.update_of_ne hit]

theorem grows_all (steps : List (Edit R)) (clock : Clock K) (loc : Option K) :
    clock loc ≤ revisions key clock steps loc := by
  induction steps generalizing clock with
  | nil => exact Nat.le_refl _
  | cons e _ ih => exact Nat.le_trans (grows key e clock loc) (ih _)

theorem clean (steps : List (Edit R)) (clock : Clock K) (loc : Option K) :
    revisions key clock steps loc = clock loc ↔
      ∀ e ∈ steps, key e.item.2 ≠ loc := by
  induction steps generalizing clock with
  | nil => simp [revisions]
  | cons e rest ih =>
    change revisions key (tick key clock e) rest loc = clock loc ↔ _
    by_cases hit : key e.item.2 = loc
    · subst loc
      have greater := grows_all key rest (tick key clock e) (key e.item.2)
      have incr : tick key clock e (key e.item.2) = clock (key e.item.2) + 1 := by simp [tick]
      rw [incr] at greater
      exact iff_of_false (by omega) (fun h => h _ (List.mem_cons_self ..) rfl)
    · have eq : tick key clock e loc = clock loc := by simp [tick,Function.update_of_ne (Ne.symm hit)]
      simpa [eq,hit] using ih (tick key clock e)

theorem stamp_iff (steps : List (Edit R)) (clock : Clock K) (q : K) :
    stamp (revisions key clock steps) q = stamp clock q ↔
      ∀ e ∈ steps, ¬ allowed key q e.item.2 := by
  simp only [stamp,Prod.mk.injEq,clean,allowed,not_or]
  exact ⟨fun h e m => ⟨h.1 e m,h.2 e m⟩,
    fun h => ⟨fun e m => (h e m).1,fun e m => (h e m).2⟩⟩

theorem untouched (steps : List (Edit R)) (db : Index K P) (service : Row R → P)
    (loc : Option K) (other : ∀ e ∈ steps, key e.item.2 ≠ loc) :
    (update key steps db).run service loc = db loc := by
  induction steps generalizing db with
  | nil => rfl
  | cons e rest ih =>
    have diff := Ne.symm (other e (List.mem_cons_self ..))
    have later := fun a ha => other a (List.mem_cons_of_mem e ha)
    cases e with
    | put e =>
      change loc ≠ key e.2 at diff
      rw [update,Mettapedia.GSLT.Memo.Calls.run,ih _ later]
      simp only [insert,Function.update_of_ne diff]
    | erase e =>
      change loc ≠ key e.2 at diff
      rw [update,ih _ later]
      simp only [retire,Function.update_of_ne diff]

theorem retained (steps : List (Edit R)) (db : Index K P) (service : Row R → P)
    (clock : Clock K) (q : K)
    (same : stamp (revisions key clock steps) q = stamp clock q) :
    candidates ((update key steps db).run service) q = candidates db q := by
  obtain ⟨gen,rigid⟩ := Prod.mk.inj same
  rw [candidates,candidates,
    untouched key steps db service none ((clean ..).mp gen),
    untouched key steps db service (some q) ((clean ..).mp rigid)]

end Mettapedia.GSLT.Compilation.BottomUp.Growing
