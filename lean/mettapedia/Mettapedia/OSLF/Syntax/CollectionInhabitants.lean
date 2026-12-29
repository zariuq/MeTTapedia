module

public import Mettapedia.OSLF.Syntax.FieldBasis
public import Mettapedia.OSLF.Syntax.RuleInhabitation

/-!
# Unbounded collections in scoped inhabitation

Extend any binding signature by families of operations with a repeated
field. Each family contains every finite arity. The field can bind any
ordered list of sorts. For existence at a result sort, one empty
operation suffices as soon as one family returns that sort. A request
for a specific positive arity still needs an actual member.

This selection belongs to inhabitation. Search for matches, proofs and
partitions keeps the full language.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Inhabitation

structure Collections (S : Signature) where
  Kind : S.Srt → Type
  field : {s : S.Srt} → Kind s → MetaArity S

namespace Collections

variable {S : Signature} (F : Collections S)

abbrev extension : Signature where
  Srt := S.Srt
  Op s := S.Op s ⊕ (F.Kind s × ℕ)
  arity op := match op with
    | .inl old => S.arity old
    | .inr (k, n) => List.replicate n (F.field k)

def restrict (P : Policy F.extension) : Policy S :=
  fun op i => P (.inl op) i

variable (C : Catalogue S) (seed : (s : S.Srt) → Option (F.Kind s))
    (present : ∀ s, F.Kind s → (seed s).isSome)

def choices (P : Policy F.extension) (s : S.Srt) : List (F.extension.Op s) :=
  match seed s with
  | some k => [.inr (k, 0)]
  | none => (C.operators (F.restrict P) s).map Sum.inl

include present in
theorem enough (P : Policy F.extension) : Sufficient P (F.choices C seed P) := by
  intro U s op
  unfold choices
  cases h : seed s with
  | some k =>
    refine ⟨.inr (k, 0), List.mem_cons_self, ?_⟩
    rw [demands_empty P rfl]
    exact Set.empty_subset _
  | none =>
    rcases op with op | ⟨k, n⟩
    · obtain ⟨r, mem, sub⟩ := C.sufficient (F.restrict P) U s op
      exact ⟨.inl r, List.mem_map.mpr ⟨r, mem, rfl⟩, sub⟩
    · have h' := present s k
      simp [h] at h'

def catalogue (present : ∀ s, F.Kind s → (seed s).isSome) : Catalogue F.extension where
  sorts := C.sorts
  covers := C.covers
  operators P := F.choices C seed P
  sufficient P := F.enough C seed present P

variable {s : S.Srt} (k : F.Kind s) {Γ : Ctx S}

def empty : Term F.extension Γ s := .op (.inr (k, 0)) .nil

def repeated (member : Term F.extension ((F.field k).1 ++ Γ) (F.field k).2) :
    (n : ℕ) → Args F.extension (List.replicate n (F.field k)) Γ
  | 0 => .nil
  | n + 1 => .cons member (repeated member n)

def pack (member : Term F.extension ((F.field k).1 ++ Γ) (F.field k).2)
    (n : ℕ) : Term F.extension Γ s :=
  .op (.inr (k, n)) (F.repeated k member n)

theorem positive_iff (n : ℕ) :
    Nonempty (Args F.extension (F.extension.arity (.inr (k, n + 1))) Γ) ↔
      Nonempty (Term F.extension ((F.field k).1 ++ Γ) (F.field k).2) := by
  constructor
  · rintro ⟨xs⟩
    change Args F.extension (F.field k :: List.replicate n (F.field k)) Γ at xs
    generalize F.field k = a at xs ⊢
    cases a
    cases xs with
    | cons x _ => exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨F.repeated k x (n + 1)⟩

/-- If the field is inhabited, the signature still has infinitely many
distinct raw terms here. A later equation may identify some of them. -/
theorem pack_injective (x : Term F.extension ((F.field k).1 ++ Γ) (F.field k).2) :
    Function.Injective (F.pack (Γ := Γ) k x) := by
  intro n m h
  unfold pack at h
  cases h
  rfl

open ContextualRootEvents.Inhabitation

variable [DecidableEq S.Srt]

/-- Search for a fixed number of members, including zero. -/
def form (B : Catalogue F.extension) (Γ : Ctx S) : (n : ℕ) →
    Option (Args F.extension (F.extension.arity (.inr (k, n))) Γ)
  | 0 => some .nil
  | n + 1 => (term B ((F.field k).1 ++ Γ) (F.field k).2).map
      (fun x => F.repeated (Γ := Γ) k x (n + 1))

theorem form_exact (B : Catalogue F.extension) (n : ℕ) :
    (F.form k B Γ n).isSome ↔
      Nonempty (Args F.extension (F.extension.arity (.inr (k, n))) Γ) := by
  cases n with
  | zero => exact iff_of_true rfl ⟨.nil⟩
  | succ n =>
    rw [form, Option.isSome_map, term_exact, positive_iff]

end Collections

end Mettapedia.OSLF.Binding.FieldScopes.Inhabitation
