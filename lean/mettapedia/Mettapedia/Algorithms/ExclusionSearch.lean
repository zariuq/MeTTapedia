module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max

/-!
# Search by omitting one premise

A solver can return any sufficient subset disjoint from the excluded
premises, prove that no such subset exists, or leave the request open.
No monotonicity of sufficiency or completeness of the solver is needed.
We observe support sets; proofs sharing a support need not coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.ExclusionSearch

variable {α : Type*} [DecidableEq α]

inductive Reply (α : Type*) where
  | via (support : Finset α)
  | gap
  | impossible
  deriving DecidableEq

abbrev Book (α : Type*) := Finset (Finset α × Reply α)

inductive Legal (ok : Finset α → Prop) (avoid : Finset α) : Reply α → Prop where
  | via {support : Finset α} : ok support → Disjoint avoid support → Legal ok avoid (.via support)
  | gap : Legal ok avoid .gap
  | impossible : (∀ s, ok s → ¬ Disjoint avoid s) → Legal ok avoid .impossible

def children (a : Finset α) : Reply α → Finset (Finset α)
  | .via s => s.image (fun i => insert i a)
  | .gap | .impossible => ∅

def generated (b : Book α) : Finset (Finset α) :=
  insert ∅ (b.biUnion fun p => children p.1 p.2)

def asked (b : Book α) := b.image Prod.fst

def pending (b : Book α) := generated b \ asked b

inductive Run (ok : Finset α → Prop) : Nat → Book α → Prop where
  | start : Run ok 0 ∅
  | advance {k : Nat} {b : Book α} {a : Finset α} {r : Reply α} :
      Run ok k b → a ∈ pending b → Legal ok a r → Run ok (k+1) (insert (a,r) b)

variable {b : Book α} {ok : Finset α → Prop} {k : Nat} {a s : Finset α} {r : Reply α}

theorem Run.legal (run : Run ok k b) (entry : (a,r) ∈ b) : Legal ok a r := by
  induction run with
  | start => simp at entry
  | advance _ _ valid ih =>
    rcases Finset.mem_insert.mp entry with same | prior
    · cases same
      exact valid
    exact ih prior

theorem Run.count (run : Run ok k b) : (asked b).card = k := by
  induction run with
  | start => simp [asked]
  | advance _ ready _ ih =>
    obtain ⟨_, fresh⟩ := Finset.mem_sdiff.mp ready
    rw [asked, Finset.image_insert]
    exact (Finset.card_insert_of_notMem fresh).trans (congrArg Nat.succ ih)

theorem child {x : α} (e : (a,.via s) ∈ b) (member : x ∈ s) :
    insert x a ∈ generated b := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨_, e, Finset.mem_image.mpr ⟨x,member,rfl⟩⟩

def Found (b : Book α) (s : Finset α) := ∃ a, (a, .via s) ∈ b

theorem Run.sound (run : Run ok k b) (found : Found b s) : ok s := by
  obtain ⟨_, proof⟩ := found
  cases run.legal proof with
  | via certified _ => exact certified

/-- A missing reason must exclude a body used in the current one.
If it omits none, the current reason is already just as reusable. -/
theorem cover_or_exclude {result target : Finset α} (separate : Disjoint a target) :
    result ⊆ target ∨ ∃ x ∈ result, Disjoint (insert x a) target := by
  by_cases sub : result ⊆ target
  · exact .inl sub
  obtain ⟨x, hit, miss⟩ := Finset.not_subset.mp sub
  exact .inr ⟨x, hit, Finset.disjoint_left.mpr (by
    intro y member member'
    rcases Finset.mem_insert.mp member with rfl | old
    · exact miss member'
    exact Finset.disjoint_left.mp separate old member')⟩

/-- Any sufficient explanation contains a returned one or still has
a disjoint outstanding or unresolved request. A negative answer to a
different request cannot discharge that obligation. -/
theorem Run.accounted (run : Run ok k b) (target : ok s) :
    (∃ h, Found b h ∧ h ⊆ s) ∨
    ∃ a, Disjoint a s ∧ (a ∈ pending b ∨ (a, .gap) ∈ b) := by
  let eligible := (generated b).filter (fun a => Disjoint a s)
  have root : ∅ ∈ eligible := by simp [eligible, generated]
  obtain ⟨largest, inside, maximal⟩ :=
    Finset.exists_max_image eligible Finset.card ⟨_,root⟩
  have ⟨generatedHere, free⟩ := Finset.mem_filter.mp inside
  by_cases used : largest ∈ asked b
  · obtain ⟨⟨a,r⟩, entry, same⟩ := Finset.mem_image.mp used
    change a = largest at same
    subst a
    cases run.legal entry with
    | gap => exact .inr ⟨_, free, .inr entry⟩
    | impossible h => exact (h s target free).elim
    | @via result valid separate =>
      rcases cover_or_exclude (result := result) free with sub | ⟨x, hx, smaller⟩
      · exact .inl ⟨result, ⟨largest,entry⟩, sub⟩
      have fresh : x ∉ largest := fun h => Finset.disjoint_left.mp separate h hx
      have eligibleChild : insert x largest ∈ eligible :=
        Finset.mem_filter.mpr ⟨child entry hx, smaller⟩
      have bound := maximal _ eligibleChild
      rw [Finset.card_insert_of_notMem fresh] at bound
      exact (Nat.not_succ_le_self _ bound).elim
  exact .inr ⟨_, free, .inl (Finset.mem_sdiff.mpr ⟨generatedHere,used⟩)⟩

theorem Run.minimal (run : Run ok k b) (target : ok s)
    (small : ∀ h, ok h → h ⊆ s → h = s)
    (done : pending b = ∅)
    (closed : ∀ a, (a, .gap) ∈ b → ¬ Disjoint a s) : Found b s := by
  rcases run.accounted target with ⟨h, found, sub⟩ | ⟨a, avoid, task | gap⟩
  · rwa [← small h (run.sound found) sub]
  · simp [done] at task
  exact (closed a gap avoid).elim

/-- Only names occurring in returned supports are needed in the bound;
the space of possible implementations may itself be infinite. -/
theorem Run.bounded (run : Run ok k b) {pool : Finset α}
    (fits : ∀ s, Found b s → s ⊆ pool) :
    asked b ⊆ pool.powerset ∧ generated b ⊆ pool.powerset := by
  induction run with
  | start =>
    simp [asked, generated]
  | @advance k before a r previous task valid ih =>
    obtain ⟨prior, generatedBefore⟩ :=
      ih (fun s h => by
        obtain ⟨old, entry⟩ := h
        exact fits s ⟨old, Finset.mem_insert_of_mem entry⟩)
    have here := generatedBefore (Finset.mem_sdiff.mp task).1
    constructor
    · rw [asked, Finset.image_insert]
      exact Finset.insert_subset here prior
    intro next ready
    rcases Finset.mem_insert.mp ready with rfl | childReady
    · exact Finset.mem_powerset.mpr (Finset.empty_subset _)
    obtain ⟨pos, present, among⟩ := Finset.mem_biUnion.mp childReady
    rcases Finset.mem_insert.mp present with rfl | earlier
    · cases r with
      | gap | impossible => simp [children] at among
      | via support =>
        obtain ⟨x, selected, rfl⟩ := Finset.mem_image.mp among
        have within := fits support ⟨a, Finset.mem_insert_self ..⟩
        exact Finset.mem_powerset.mpr (Finset.insert_subset (within selected)
          (Finset.mem_powerset.mp here))
    exact generatedBefore (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨_, earlier, among⟩))

theorem Run.cost (run : Run ok k b) {pool : Finset α}
    (fits : ∀ s, Found b s → s ⊆ pool) : k ≤ 2 ^ pool.card := by
  simpa only [run.count, Finset.card_powerset] using Finset.card_le_card (run.bounded fits).1

/-- For an edit whose surviving premises form L, irrelevant gaps can
be left open. It is enough that each unfinished exclusion already
covers some indispensable member of every candidate inside L. -/
theorem Run.reuse (run : Run ok k b) (live : α → Prop)
    (resolved : ∀ s, ok s → (∀ x ∈ s, live x) →
      ∀ a, a ∈ pending b ∨ (a, .gap) ∈ b → ¬ Disjoint a s) :
    (∃ h, Found b h ∧ ∀ x ∈ h, live x) ↔ (∃ s, ok s ∧ ∀ x ∈ s, live x) := by
  constructor
  · rintro ⟨h, found, fits⟩
    exact ⟨h, run.sound found, fits⟩
  rintro ⟨s, valid, fits⟩
  rcases run.accounted valid with ⟨h, found, sub⟩ | ⟨a, avoid, unresolved⟩
  · exact ⟨h, found, fun x member => fits x (sub member)⟩
  exact (resolved s valid fits a unresolved avoid).elim

end Mettapedia.Algorithms.ExclusionSearch
