module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.SwapErase
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Reads

/-!
# The moved posting and the removed one

An unordered property of the rows loses a single contribution. For
ordered dispatch there may be two affected keys. The input gap and
the moved slot refer to the same entry cut.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Swap

variable {R P K S : Type*} {a b : Book R} {e m : Row R}

section Summary

open Analysis

variable [SemilatticeSup S] [DecidableLE S] (value : R → S)

/-- Serial numbers may change. The analysis in this statement sees
only the row payload, so the moved contribution is retained. -/
theorem one_lost (a b : Book R) (e m : Row R) (u : S) :
    counts value (m::(a ++ e::b)) u =
      counts value (a ++ (e.1,m.2)::b) u + contribution value e u := by
  rw [put]
  have add (l r : Book R) : counts value (l++r) u = counts value l u + counts value r u :=
    List.countP_append
  rw [add,add,put,put]
  have same : contribution value (e.1,m.2) u = contribution value m u := rfl
  rw [same]
  omega

theorem update_counts (a b : Book R) (e m : Row R) :
    adjust value (counts value (m::(a ++ e::b))) (.erase e) =
      counts value (a ++ (e.1,m.2)::b) := by
  funext u
  simp only [adjust,one_lost,Nat.add_sub_cancel]

end Summary

variable [DecidableEq K] (key : R → Option K)

/-- Charging twice at one key is harmless. It is also possible to
coalesce equal writes when counter capacity is scarce. -/
def note (clock : Clock K) (e m : Row R) : Clock K :=
  tick key (tick key clock (.erase e)) (.erase m)

theorem clean_iff (clock : Clock K) (loc : Option K) :
    note key clock e m loc = clock loc ↔ key e.2 ≠ loc ∧ key m.2 ≠ loc := by
  simpa [Edit.item,revisions,note] using clean key [.erase e,.erase m] clock loc

theorem untouched (clock : Clock K) (db : Index K P) {loc : Option K}
    (same : note key clock e m loc = clock loc) :
    close key e m db loc = db loc := by
  obtain ⟨dead,moved⟩ := (clean_iff ..).mp same
  cases test : db (key m.2) with
  | nil => simp only [close,test,retire,Function.update_of_ne (Ne.symm dead),Function.update_of_ne (Ne.symm moved)]
  | cons pair _ =>
    cases pair
    simp only [close,test,retire,Function.update_of_ne (Ne.symm dead),
    Function.update_of_ne (Ne.symm moved)]

/-- The two-counter guard continues to suffice when each movement is
reported at its old and new posting. -/
theorem stable (clock : Clock K) (db : Index K P) (k : K)
    (same : stamp (note key clock e m) k = stamp clock k) :
    candidates (close key e m db) k = candidates db k := by
  obtain ⟨general,rigid⟩ := Prod.mk.inj same
  rw [candidates,candidates,untouched key clock db general,untouched key clock db rigid]

open Mettapedia.Machines.ReadOnlyQuery (run run_eq_of_agrees run_agrees)

theorem replay (build : R → P) (ord : Ordered (m::(a ++ e::b))) (clock : Clock K)
    {A : Type*} (q : Reads.Query K P A)
    (check : Reads.check (Reads.record q (index key build (m::(a ++ e::b))) clock)
      (note key clock e m)) :
    run (index key build (a ++ (e.1,m.2)::b)) q =
      run (index key build (m::(a ++ e::b))) q := by
  rw [← closed key build ord]
  apply run_eq_of_agrees
  intro pair seen
  have same := (Reads.at_reads ..).mp check pair seen
  exact (untouched key clock _ same).trans (run_agrees _ q pair seen)

end Swap

end Mettapedia.GSLT.Compilation.BottomUp.Growing
