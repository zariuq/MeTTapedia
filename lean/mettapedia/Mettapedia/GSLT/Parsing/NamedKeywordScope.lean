module

public import Mathlib.Data.List.Dedup
public import Mettapedia.GSLT.Parsing.NamedKeywords
public import Mettapedia.GSLT.Parsing.TokenReadDependencies

/-!
# Keyword scope of a parser invocation

A table of lexical spellings and a table of grammar occurrences have
different multiplicity laws. Repeated occurrences of a keyword leave its
lexical identity unchanged. One local insertion suffices for each new
spelling. A complete prefix answer can be retained across the scope
change exactly when no new word is a prefix of this input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.NamedKeywords.Scope

open Mettapedia.Machines.ReadOnlyQuery
open TrieLiteralSelection (prefixQuery build prefixQuery_build_mem)

variable {α σ : Type} [DecidableEq α] [DecidableEq σ]

abbrev Word (σ : Type) := List σ

def missing (base all : List (Word σ)) :=
  (all.filter fun w => decide (w ∉ base)).dedup

theorem mem_missing {base all : List (Word σ)} {w : Word σ} :
    w ∈ missing base all ↔ w ∈ all ∧ w ∉ base := by simp [missing]

/-- Each lexical spelling is also its own payload. A grammar can still
associate it with arbitrarily many ordered parser occurrences. -/
def entries (set : List (Word σ)) : TrieLiteralSelection.Table σ (Word σ) :=
  set.dedup.map fun w => (w,w)

theorem table (base all : List (Word σ)) (input w : Word σ) (n : Nat) :
    (n,w) ∈ prefixQuery (build (entries (missing base all) ++ entries base)) input ↔
      (w ∈ base ∨ w ∈ all) ∧ w <+: input ∧ w.length = n := by
  rw [prefixQuery_build_mem]
  simp only [List.mem_append, entries, List.mem_map, Prod.mk.injEq, List.mem_dedup,
    mem_missing]
  constructor
  · rintro ⟨x, (⟨a, ⟨member,_⟩, rfl,rfl⟩ | ⟨a, member, rfl,rfl⟩), pref, length⟩
    · exact ⟨.inr member, pref, length⟩
    · exact ⟨.inl member, pref, length⟩
  · rintro ⟨mem, pref, length⟩
    refine ⟨w, ?_, pref, length⟩
    by_cases old : w ∈ base
    · exact .inr ⟨_, old, rfl, rfl⟩
    · exact .inl ⟨_, ⟨mem.resolve_left old, old⟩, rfl, rfl⟩

/-- The extension is minimal among tables whose keys together with the
base present all the visible spellings. -/
theorem least_additions (base all : List (Word σ)) (patch : List (Word σ))
    (cover : ∀ w ∈ all, w ∈ base ∨ w ∈ patch) :
    (missing base all).length ≤ patch.length := by
  apply (List.nodup_dedup _).length_le_of_subset
  intro w mem
  obtain ⟨present, absent⟩ := mem_missing.mp mem
  exact (cover w present).resolve_left absent

theorem restore (base all : List (Word σ)) :
    (base ++ missing base all).toFinset \ (missing base all).toFinset = base.toFinset := by
  ext w
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, mem_missing]
  tauto

theorem prefix_visible (g : Table α (Word σ)) (u : Finset α) (roots : List α)
    (base all : List (Word σ))
    (h : (run g (collect base.toFinset u roots)).answer = some all.toFinset) (input w : Word σ) (n : Nat) :
    (n,w) ∈ prefixQuery (build (entries (missing base all) ++ entries base)) input ↔
      Visible base.toFinset u roots g w ∧ w <+: input ∧ w.length = n := by
  obtain ⟨found, result, answers⟩ := collect_exact base.toFinset u roots g
  rw [h] at result
  cases result
  rw [table, ← List.mem_toFinset (a := w) (l := all), answers, ← List.mem_toFinset (a := w) (l := base)]
  exact and_congr (or_iff_right_of_imp fun old => Or.inl old) Iff.rfl

private theorem off_path (base : TrieLiteralSelection.Table σ (Word σ)) (xs : List (Word σ))
    (input : Word σ) (away : ∀ w ∈ xs, ¬w <+: input) :
    prefixQuery (build ((xs.map fun w => (w,w)) ++ base)) input = prefixQuery (build base) input := by
  induction xs with
  | nil => rfl
  | cons w rest ih =>
    rw [List.map_cons, List.cons_append]
    exact (TokenReadDependencies.validated_matches _ _ _
      (TokenReadDependencies.add_nonprefix_validates _ input w w (away w List.mem_cons_self))).trans
      (ih fun z hz => away z (List.mem_cons_of_mem _ hz))

theorem reuse_iff (base all : List (Word σ)) (input : Word σ) :
    prefixQuery (build (entries (missing base all) ++ entries base)) input =
      prefixQuery (build (entries base)) input ↔
      ∀ w ∈ missing base all, ¬w <+: input := by
  constructor
  · intro eq w hw pref
    obtain ⟨visible, fresh⟩ := mem_missing.mp hw
    have occurs := (table base all input w w.length).mpr ⟨.inr visible, pref, rfl⟩
    rw [eq, prefixQuery_build_mem] at occurs
    obtain ⟨_, pair, _⟩ := occurs
    obtain ⟨_, mem, e⟩ := List.mem_map.mp pair
    cases e
    exact fresh (List.mem_dedup.mp mem)
  · intro away
    exact off_path _ _ _ (by simpa only [List.mem_dedup] using away)

end Mettapedia.GSLT.Parsing.NamedKeywords.Scope
