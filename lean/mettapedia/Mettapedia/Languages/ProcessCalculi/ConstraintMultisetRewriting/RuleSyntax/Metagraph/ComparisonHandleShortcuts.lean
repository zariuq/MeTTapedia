module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceComparison

/-! # Two independent permissions for comparing handles
A handle might be one of several encodings of the same logical term.
Self-comparison can also be false. Decisions here concern a specified
observer and live candidate range, not what the term store may intern. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonHandleShortcuts
variable {H I : Type} [DecidableEq H]

def fast (compare : H → H → Bool) (acceptSelf rejectOthers : H → Bool) (q x : H) :=
  if q = x then acceptSelf q || compare q x else !rejectOthers q && compare q x

/-- Both directions are necessary even if duplicate occurrences of the same
value are stored. No symmetry or reflexivity of the observer is presumed. -/
theorem exact_at (cmp : H → H → Bool) (yes no : H → Bool) (q : H) (scope : H → Prop) :
    (∀ x, scope x → fast cmp yes no q x = cmp q x) ↔
      (scope q → yes q = true → cmp q q = true) ∧
      (no q = true → ∀ x, scope x → q ≠ x → cmp q x = false) := by
  constructor
  · intro agree
    constructor
    · intro live ok; have h := agree q live; simpa [fast,ok] using h.symm
    · intro off x live diff; have h := agree x live; simpa [fast,diff,off] using h.symm
  · rintro ⟨hit,miss⟩ x live
    by_cases same : q = x
    · subst x; cases y : yes q <;> simp [fast,y,hit live]
    · cases n : no q with
      | false => simp [fast,same,n]
      | true => simp [fast,same,n,miss n x live same]

/-- A negative-handle certificate is local to the candidates it covers.
Compute it by checking for a different handle that the observer accepts. -/
def uniqueHere (cmp : H → H → Bool) (xs : List H) (q : H) :=
  xs.all fun x => decide (q = x) || !(cmp q x)

theorem unique_exact (cmp : H → H → Bool) (xs : List H) (q : H) :
    uniqueHere cmp xs q = true ↔ ∀ x ∈ xs, q ≠ x → cmp q x = false := by
  simp only [uniqueHere,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · intro h x mem ne; exact (h x mem).resolve_left ne
  · intro h x mem; by_cases eq : q = x; exact Or.inl eq; exact Or.inr (h x mem eq)

/-- Extension can invalidate only the negative certificate, even if the
handle queried did not move. This is a validation law, not a requirement
to accumulate certificates or re-scan for a fresh direct comparison. -/
theorem extend_unique (cmp : H → H → Bool) (xs ys : List H) (q : H) :
    uniqueHere cmp (xs++ys) q = (uniqueHere cmp xs q && uniqueHere cmp ys q) := by simp [uniqueHere]

theorem ordered_exact (cmp : H → H → Bool) (label : I → H) (ids : List I) (q : H)
    (yes no : H → Bool)
    (hit : yes q = true → cmp q q = true)
    (distinct : no q = true → uniqueHere cmp (ids.map label) q = true) :
    OccurrenceComparison.scan (fast cmp yes no) q label ids = OccurrenceComparison.scan cmp q label ids := by
  apply List.filter_congr; intro i member
  apply (exact_at cmp yes no q (· ∈ ids.map label)).mpr _ _ (List.mem_map_of_mem member)
  exact ⟨fun _ => hit,fun n => (unique_exact ..).mp (distinct n)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonHandleShortcuts
