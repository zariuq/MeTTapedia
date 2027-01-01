module

public import Mettapedia.Machines.Places.SortWindow
public import Mettapedia.Machines.Places.SpineFormation

/-!
# Delaying a field the rest of the telescope cannot read

An unused argument still has to check at its own domain. Only the
representation restriction on the value can be dropped. Its position
continues to count when an outer variable is addressed. The range and
bit test is exact for avoiding a read with the information available
to it, even when summaries are exact and free positions can collide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Window

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms (freeAt)
open Delayed.BindingTrees Places.ResidueSupport

variable {N : Type}

def skips (info : Info) : Bool := !possible info 0

def unaffected (t : Tree N) :=
  ∀ (x y : Tree N) (ρ : List (Tree N)), fill (x :: ρ) 0 t = fill (y :: ρ) 0 t

theorem unused (t : Tree N) : unaffected t ↔ 0 ∉ uses t := by
  constructor
  · intro equal used
    have impossible := (Plans.reuse_iff ..).mp (equal (.idx 0) (.idx 1) []) 0
      ((Plans.support ..).mp used)
    cases impossible
  · intro absent x y ρ
    rw [Plans.reuse_iff]
    intro i used
    cases i with
    | zero => exact (absent ((Plans.support ..).mpr used)).elim
    | succ i => simp [slots]

theorem skips_iff (info : Info) :
    skips info ↔ ∀ t : Tree N, covers info t → unaffected t := by
  constructor
  · intro no t valid
    exact (unused t).mpr fun used => by simp [skips,valid 0 used] at no
  · intro valid
    cases h : possible info 0 with
    | false => simp [skips,h]
    | true =>
      have bad := (unused _).mp (valid (.idx 0) (by simpa [covers,index] using h))
      simp [index] at bad

theorem exact_skip (w : Nat) (t : Tree N) :
    skips (some (summary w t)) ↔ ∀ u : Tree N, summary w u = summary w t → unaffected u := by
  constructor
  · intro no u matchInfo
    rw [← matchInfo] at no
    exact (skips_iff _).mp no u (has_summary _ _)
  · intro all
    cases h : possible (some (summary w t)) 0 with
    | false => simp [skips,h]
    | true =>
      have missing := (unused _).mp (all (addUse 0 t) (same h))
      simp [plus] at missing

theorem read_row {t : Tree N} {info : Info} (valid : covers info t) (no : skips info)
    (ρ : List (Tree N)) (x y : Tree N) :
    Term.instantiateAt 0 x (fill ρ 1 t) = Term.instantiateAt 0 y (fill ρ 1 t) := by
  rw [← extend,← extend]
  exact (skips_iff info).mp no t valid x y ρ

/-- All future domains and the result see the same inputs. Other
slots may themselves be open. -/
theorem later {domains : List (Tree N)} {out : Tree N} {info : Info} {j : Nat}
    (inside : j < domains.length)
    (valid : covers info (Spine.product (domains.drop (j+1)) out)) (no : skips info)
    (σ τ : Nat → Tree N) (other : ∀ i, i ≠ j → σ i = τ i) :
    Telescope.images 0 domains out σ = Telescope.images 0 domains out τ := by
  rw [Telescope.precise ..]
  intro i used
  by_cases id : i = j
  · subst i
    have sees := (Telescope.comparison Head.pi domains out (.idx 0) (.idx 1) []
        (Nat.zero_le j) (by simpa) (by nofun)).mp used
    exact (sees (read_row valid no [] _ _)).elim
  · exact other i id

/-- Extending a quiet row may only introduce a call through the
newly supplied slot. This statement includes open arguments. -/
theorem next_quiet (args : List (Tree N)) (x t : Tree N) :
    quiet (x :: args) 0 t ↔ quiet args 1 t ∧
      (hasCall x = false ∨ unaffected t) := by
  simp only [quiet,Bool.and_eq_true_iff,Bool.not_eq_true',List.all_eq_true,unused,uses,
    Plans.support,Nat.add_zero]
  constructor
  · rintro ⟨body,all⟩
    refine ⟨⟨body,fun i used => ?_⟩,?_⟩
    · simpa [slots] using all (i+1) used
    · by_cases used : freeAt t 0 = true
      · exact Or.inl (by simpa [slots] using all 0 used)
      · exact Or.inr used
  · rintro ⟨⟨body,all⟩,ok⟩
    refine ⟨body,?_⟩
    intro i used
    cases i with
    | zero =>
      have pureX := ok.resolve_right (fun h => h used)
      simpa [slots] using pureX
    | succ i => simpa [slots] using all i used

def eligible (representation : Bool) (info : Info) := representation || skips info

theorem field {info : Info} {args : List (Tree N)} {t x : Tree N} {represented : Bool}
    (valid : covers info t) (clean : quiet args 1 t) (pureX : represented → hasCall x = false)
    (permit : eligible represented info) :
    ∀ (service : Apply N Nat) (n : Nat),
      compute service 0 n (Term.instantiateAt 0 x (form (fill args 1 t))) =
        some (form (fill (x :: args) 0 t),n) := by
  apply Spine.tail
  refine (next_quiet ..).mpr ⟨clean,?_⟩
  exact (Bool.or_eq_true _ _ |>.mp permit).imp pureX
    (fun no => (skips_iff info).mp no t valid)

end Mettapedia.Machines.SortSpelling.Window
