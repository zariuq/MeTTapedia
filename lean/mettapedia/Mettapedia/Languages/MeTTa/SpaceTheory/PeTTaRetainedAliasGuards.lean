module

public import Mettapedia.GSLT.Contracts.ScopedAliasDispatch

/-!
# Alias equality at a retained PeTTa head attempt

For literal named heads, picking the candidates and attempting a
candidate are two observations. The first uses the entry equality;
the second uses the reached equality. A later alias is neither an
instruction to insert a new candidate nor a promise that an old one
still matches. Only the head guard is modeled here, not argument
unification, demand, effects, or the choice of a native index.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedAliasGuards

open Mettapedia.GSLT.Contracts.ScopedAliasDispatch (index lookup lookup_index)

variable {Key Clause : Type} [DecidableEq Key]

def offers (normalize : Key → Key) (head : Clause → Key) (q : Key)
    (catalogue : List Clause) : List Clause :=
  lookup (normalize q) (index normalize head catalogue)

def retry (entry live : Key → Key) (head : Clause → Key) (q : Key)
    (catalogue : List Clause) : List Clause :=
  (offers entry head q catalogue).filter (fun c => decide (live (head c) = live q))

/-- In the single-query rigid region this is an ordered lookup on the
intersection of the two observable key equalities, not a rescan of the
current catalogue. No duplicate is removed. -/
theorem retry_is_pair_key (entry live : Key → Key) (head : Clause → Key) (q : Key)
    (catalogue : List Clause) :
    retry entry live head q catalogue =
      lookup (entry q, live q) (index id (fun c => (entry (head c), live (head c))) catalogue) := by
  simp only [retry, offers, lookup_index, List.filter_filter, id_eq, Prod.mk.injEq]
  apply List.filter_congr
  intro c _
  by_cases earlier : entry (head c) = entry q <;>
    by_cases later : live (head c) = live q <;> simp [earlier, later]

theorem growth_keeps_old_offers (entry live : Key → Key) (head : Clause → Key) (q : Key)
    (catalogue : List Clause)
    (growth : ∀ a b, entry a = entry b → live a = live b) :
    retry entry live head q catalogue = offers entry head q catalogue := by
  rw [retry_is_pair_key]
  simp only [offers, lookup_index, id_eq, Prod.mk.injEq]
  apply List.filter_congr
  intro c _
  simp only [decide_eq_decide]
  exact ⟨And.left, fun atEntry => ⟨atEntry, growth _ _ atEntry⟩⟩

/-- With an unchanged catalogue, shrinking the equality class makes a
retry agree with a newly filtered word. This does not compare a fresh
call after insertion or deletion of equation occurrences. -/
theorem shrink_on_same_catalogue (entry live : Key → Key) (head : Clause → Key) (q : Key)
    (catalogue : List Clause)
    (shrink : ∀ a b, live a = live b → entry a = entry b) :
    retry entry live head q catalogue = offers live head q catalogue := by
  rw [retry_is_pair_key]
  simp only [offers, lookup_index, id_eq, Prod.mk.injEq]
  apply List.filter_congr
  intro c _
  simp only [decide_eq_decide]
  exact ⟨And.right, fun reached => ⟨shrink _ _ reached, reached⟩⟩

section Controls

def held : List (Bool × Nat) := [(false, 0), (true, 1), (true, 1)]
def merged : Bool → Bool := fun _ => false

theorem removed_alias_old_candidate_fails_live_guard :
    (offers merged Prod.fst false held).map Prod.snd = [0,1,1] ∧
      (retry merged id Prod.fst false held).map Prod.snd = [0] := by
  decide_cbv

theorem added_alias_does_not_extend_retained_selection :
    (retry id merged Prod.fst false held).map Prod.snd = [0] ∧
      (offers merged Prod.fst false held).map Prod.snd = [0,1,1] := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedAliasGuards
