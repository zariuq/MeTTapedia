module

public import Mathlib.Data.List.Basic

/-!
# Names that are one exactly when their contents are one

A readable spelling of names may lose structure: two names can be written alike.  A declaration
has a content (what it states, and for a definition what it is).  Identifying two names is sound
where their contents are one, for then their readings merge; where one spelling is shared by
different contents, the names must stay apart.  So the name of a declaration is its spelling,
made exact by its content where the spelling alone does not decide it:

* the plain spelling, when every name of the universe spelled alike has this content, or when the
  owner of the spelling (a name the spelling writes without loss) has it;
* otherwise the spelling tagged with a digest of the content.

In the ρ-calculus of Meredith and Radestock (*A reflective higher-order calculus*, 2005), a name is
a quoted process and two names are one when their processes are structurally congruent; here the
congruence is equality of contents and the spelling is the name's readable surface.  As for a
supply of fresh names (Augustsson, Rittri and Synek, *On generating unique names*, 1994), the
tagged names form a part of the name space that no plain spelling reaches.

* `name_eq_of`: a name depends only on its spelling and its content (so names with one spelling
  and one content are one: their readings merge).
* `eq_of_name_eq`: names that are one have one spelling and one content, given that the digest
  tells apart the contents that share a spelling (`DigestSeparates`).
* `name_eq_iff`: the two together.
* `nameOf_perm`: the name does not depend on the order in which the universe is listed, given that a
  spelling has at most one owner (`OwnersUnique`).
-/

@[expose] public section

namespace Mettapedia.Machines.NameSupplies.ContentNames

/-- A name: a spelling, or a spelling with a digest of a content. -/
inductive Name (S D : Type) where
  | plain (spelling : S)
  | tagged (spelling : S) (digest : D)
  deriving DecidableEq

/-- How the declarations of a universe are spelled, what they contain, which names their
spelling writes without loss, and the digest of a content. -/
structure Naming (α S C D : Type) where
  spelling : α → S
  content : α → C
  exact : α → Bool
  digest : C → D

variable {α S C D : Type} [DecidableEq S] [DecidableEq C]
variable (N : Naming α S C D) (U : List α)

/-- The name of a spelling and a content in the universe `U`. -/
def nameOf (s : S) (c : C) : Name S D :=
  let spelledAlike := U.filter (fun b => N.spelling b = s)
  if spelledAlike.all (fun b => N.content b = c) then .plain s
  else match spelledAlike.find? (fun b => N.exact b) with
    | some owner => if N.content owner = c then .plain s else .tagged s (N.digest c)
    | none => .tagged s (N.digest c)

/-- The name of a declaration. -/
def name (a : α) : Name S D := nameOf N U (N.spelling a) (N.content a)

/-- The digest tells apart the contents of the universe that share a spelling. -/
def DigestSeparates : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, N.spelling a = N.spelling b →
    N.digest (N.content a) = N.digest (N.content b) → N.content a = N.content b

/-- A spelling writes at most one name of the universe without loss. -/
def OwnersUnique : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, N.exact a = true → N.exact b = true → N.spelling a = N.spelling b → a = b

theorem name_eq_of {a b : α} (spelling : N.spelling a = N.spelling b)
    (content : N.content a = N.content b) : name N U a = name N U b := by
  simp only [name, spelling, content]

/-- Within the universe, a plain name of a spelling is that of one content. -/
private theorem plain_content {s : S} {c c' : C}
    (hc : ∃ a ∈ U, N.spelling a = s ∧ N.content a = c)
    (hc' : ∃ b ∈ U, N.spelling b = s ∧ N.content b = c')
    (h : nameOf N U s c = .plain s) (h' : nameOf N U s c' = .plain s) : c = c' := by
  obtain ⟨a, ha, hsa, hca⟩ := hc
  obtain ⟨b, hb, hsb, hcb⟩ := hc'
  have amem : a ∈ U.filter (fun x => N.spelling x = s) := List.mem_filter.mpr ⟨ha, by simp [hsa]⟩
  have bmem : b ∈ U.filter (fun x => N.spelling x = s) := List.mem_filter.mpr ⟨hb, by simp [hsb]⟩
  unfold nameOf at h h'
  simp only at h h'
  by_cases hu : (U.filter fun x => N.spelling x = s).all (fun x => N.content x = c)
  · have := List.all_eq_true.mp hu b bmem
    simp only [decide_eq_true_eq] at this
    rw [← hcb, this]
  · by_cases hu' : (U.filter fun x => N.spelling x = s).all (fun x => N.content x = c')
    · have := List.all_eq_true.mp hu' a amem
      simp only [decide_eq_true_eq] at this
      rw [← hca, this]
    · rw [if_neg hu] at h
      rw [if_neg hu'] at h'
      cases hf : (U.filter fun x => N.spelling x = s).find? (fun x => N.exact x) with
      | none => rw [hf] at h; simp at h
      | some owner =>
        rw [hf] at h h'
        simp only at h h'
        by_cases ho : N.content owner = c
        · by_cases ho' : N.content owner = c'
          · rw [← ho, ← ho']
          · rw [if_neg ho'] at h'; simp at h'
        · rw [if_neg ho] at h; simp at h

theorem eq_of_name_eq (separates : DigestSeparates N U) {a b : α} (ha : a ∈ U) (hb : b ∈ U)
    (h : name N U a = name N U b) : N.spelling a = N.spelling b ∧ N.content a = N.content b := by
  unfold name at h
  -- the spellings: every name of a spelling carries it
  have carries : ∀ s c, (nameOf N U s c = .plain s) ∨ (nameOf N U s c = .tagged s (N.digest c)) := by
    intro s c
    unfold nameOf
    simp only
    split
    · exact Or.inl rfl
    · split
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inr rfl
  rcases carries (N.spelling a) (N.content a) with pa | ta <;>
    rcases carries (N.spelling b) (N.content b) with pb | tb
  · -- both plain
    rw [pa, pb] at h
    have hs : N.spelling a = N.spelling b := by injection h
    refine ⟨hs, plain_content N U ⟨a, ha, rfl, rfl⟩ ⟨b, hb, hs.symm, rfl⟩ pa ?_⟩
    rw [hs]; exact pb
  · rw [pa, tb] at h; exact absurd h (by simp)
  · rw [ta, pb] at h; exact absurd h (by simp)
  · -- both tagged
    rw [ta, tb] at h
    injection h with hs hd
    exact ⟨hs, separates a ha b hb hs hd⟩

theorem name_eq_iff (separates : DigestSeparates N U) {a b : α} (ha : a ∈ U) (hb : b ∈ U) :
    name N U a = name N U b ↔ N.spelling a = N.spelling b ∧ N.content a = N.content b :=
  ⟨eq_of_name_eq N U separates ha hb, fun h => name_eq_of N U h.1 h.2⟩

omit [DecidableEq C] in
/-- A spelling's owner is the one exactly spelled name of its class, in any listing. -/
private theorem find_owner_perm {U U' : List α} (perm : U.Perm U') (owners : OwnersUnique N U) (s : S) :
    (U.filter fun b => N.spelling b = s).find? (fun b => N.exact b) =
      (U'.filter fun b => N.spelling b = s).find? (fun b => N.exact b) := by
  have fperm := perm.filter (fun b => decide (N.spelling b = s))
  cases h : (U.filter fun b => N.spelling b = s).find? (fun b => N.exact b) with
  | none =>
    symm
    rw [List.find?_eq_none] at h ⊢
    intro x hx
    exact h x (fperm.mem_iff.mpr hx)
  | some o =>
    have omem := List.mem_of_find?_eq_some h
    have oex := List.find?_some h
    have omem' := fperm.mem_iff.mp omem
    cases h' : (U'.filter fun b => N.spelling b = s).find? (fun b => N.exact b) with
    | none =>
      rw [List.find?_eq_none] at h'
      exact absurd oex (by simpa using h' o omem')
    | some o' =>
      have o'mem := fperm.mem_iff.mpr (List.mem_of_find?_eq_some h')
      have o'ex := List.find?_some h'
      have := List.mem_filter.mp omem
      have := List.mem_filter.mp o'mem
      congr 1
      apply owners o (List.mem_filter.mp omem).1 o' (List.mem_filter.mp o'mem).1 oex o'ex
      have e1 := (List.mem_filter.mp omem).2
      have e2 := (List.mem_filter.mp o'mem).2
      simp only [decide_eq_true_eq] at e1 e2
      rw [e1, e2]

theorem nameOf_perm {U U' : List α} (perm : U.Perm U') (owners : OwnersUnique N U) (s : S) (c : C) :
    nameOf N U s c = nameOf N U' s c := by
  unfold nameOf
  simp only
  have fperm := perm.filter (fun b => decide (N.spelling b = s))
  have hall : (U.filter fun b => N.spelling b = s).all (fun b => N.content b = c) =
      (U'.filter fun b => N.spelling b = s).all (fun b => N.content b = c) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    exact ⟨fun h x hx => h x (fperm.mem_iff.mpr hx), fun h x hx => h x (fperm.mem_iff.mp hx)⟩
  rw [hall, find_owner_perm N perm owners s]

/-! ## Examples -/

section Examples

/-- Three declarations spelled alike: the owner `0` and a copy `1` of its content, and `2` with
another content (contents and digests are numbers here). -/
private def example3 : Naming ℕ ℕ ℕ ℕ where
  spelling := fun _ => 7
  content := fun n => if n = 2 then 1 else 0
  exact := fun n => n = 0
  digest := fun c => c + 40

/-- The copy merges with the owner: one plain name. -/
example : name example3 [0, 1, 2] 1 = .plain 7 := by decide

/-- The other content is told apart: a tagged name. -/
example : name example3 [0, 1, 2] 2 = .tagged 7 41 := by decide

/-- Alone, the other content keeps the plain spelling: nothing shares it. -/
example : name example3 [2] 2 = .plain 7 := by decide

/-- Without an owner, two contents spelled alike are both tagged, apart. -/
example : name example3 [1, 2] 1 = .tagged 7 40 := by decide

/-- A negative: a digest that does not separate the contents identifies different contents, so
the hypothesis of `eq_of_name_eq` cannot be dropped. -/
private def collapsing : Naming ℕ ℕ ℕ ℕ where
  spelling := fun _ => 7
  content := fun n => n
  exact := fun _ => false
  digest := fun _ => 0

example : name collapsing [1, 2] 1 = name collapsing [1, 2] 2 := by decide
example : collapsing.content 1 ≠ collapsing.content 2 := by decide

end Examples

end Mettapedia.Machines.NameSupplies.ContentNames
