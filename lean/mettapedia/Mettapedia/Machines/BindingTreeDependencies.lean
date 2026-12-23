module

public import Mettapedia.Machines.BindingTreeBuilder

/-!
# Exact dependencies of deferred abstraction

The key for reusing a result in a new lexical frame is the assignment
on the names actually mentioned, plus the frame length when any
ambient index is loose. Eagerly freezing a local to its de Bruijn
index can lose either dependency.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

variable {H K : Type} [DecidableEq K]

mutual
def mentions (key : K) : Syntax H K → Bool
  | .idx _ => false
  | .node (.inr k) .nil => decide (key = k)
  | .node (.inl _) fs => mentionsFields key fs
  | .node (.inr _) (.cons _ b rest) => mentions key b || mentionsFields key rest

def mentionsFields (key : K) : Children H K → Bool
  | .nil => false
  | .cons _ body rest => mentions key body || mentionsFields key rest
end

def Compatible (xs ys : List K) (closed : Bool) (reads : K → Bool) : Prop :=
  (xs.length = ys.length ∨ closed = true) ∧ ∀ k, reads k → find k xs = find k ys

variable {xs ys : List K}

theorem compatible_fields (a b : Bool) (p q : K → Bool) :
    Compatible xs ys a p ∧ Compatible xs ys b q ↔
      Compatible xs ys (a && b) (fun k => p k || q k) := by
  simp only [Compatible,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · rintro ⟨⟨la,f⟩,⟨lb,g⟩⟩
    exact ⟨or_and_left.mpr ⟨la,lb⟩,fun k h => h.elim (f k) (g k)⟩
  · rintro ⟨len,h⟩
    have both := or_and_left.mp len
    exact ⟨⟨both.1,fun k pk => h k (.inl pk)⟩,⟨both.2,fun k qk => h k (.inr qk)⟩⟩

theorem resolve_eq (k : K) (d : Nat) :
    resolve (H := H) xs d k = resolve ys d k ↔ find k xs = find k ys := by
  rw [resolve,resolve]
  cases find k xs <;> cases find k ys <;> simp [free]

mutual
theorem close_eq (d : Nat) : ∀ t : Syntax H K,
    close xs d t = close ys d t ↔
      Compatible xs ys (Term.supportedAt d t) (fun k => mentions k t)
  | .idx i => by
    by_cases small : i < d <;> simp [Compatible,close,Term.supportedAt,small,mentions]
  | .node (.inr k) .nil => by
    simp [close,resolve_eq,Compatible,Term.supportedAt,Term.Fields.supportedAt,mentions]
  | .node (.inl op) fs => by
    rw [close,close,Term.node.injEq,closeFields_eq d fs]
    exact and_iff_right rfl
  | .node (.inr k) (.cons n b rest) => by
    simp only [close,Term.node.injEq,Fields.cons.injEq,true_and,
      close_eq (d+n) b,closeFields_eq d rest]
    exact compatible_fields _ _ _ _

theorem closeFields_eq (d : Nat) : ∀ fs : Children H K,
    closeFields xs d fs = closeFields ys d fs ↔
      Compatible xs ys (Term.Fields.supportedAt d fs) (fun k => mentionsFields k fs)
  | .nil => by simp [closeFields,Compatible,Term.Fields.supportedAt,mentionsFields]
  | .cons n body rest => by
    simp only [closeFields,Fields.cons.injEq,true_and,close_eq (d+n) body,closeFields_eq d rest]
    exact compatible_fields _ _ _ _
end

theorem Builder.Realizes.reuse {p : Builder H K} {e : Syntax H K} (h : Builder.Realizes p e)
    {F G : Frame K} (left : F.Represents xs) (right : G.Represents ys) :
    p F = p G ↔
      (F.depth = G.depth ∨ Term.supportedAt 0 e = true) ∧
        ∀ k, mentions k e → F.place k = G.place k := by
  simp only [h left,h right,close_eq,Compatible,left.length,right.length,left.locate,right.locate]


open Mettapedia.Machines.SparseOccupancy (Word)
open Mettapedia.Machines.SupportWord

variable (lane : Lane K)

mutual
def names : Syntax H K → Word
  | .idx _ => 0
  | .node (.inr k) .nil => bit (lane k)
  | .node (.inl _) fs => namesFields fs
  | .node (.inr _) (.cons _ b rest) => names b ||| namesFields rest

def namesFields : Children H K → Word
  | .nil => 0
  | .cons _ body rest => names body ||| namesFields rest
end

mutual
theorem covers_names : ∀ t : Syntax H K,
    Covers lane (fun k => mentions k t) (names lane t)
  | .idx _ => fun _ h => nomatch h
  | .node (.inr k) .nil => by
    intro x h
    exact Covers.singleton lane k x (of_decide_eq_true h)
  | .node (.inl _) fs => covers_fields fs
  | .node (.inr _) (.cons _ b rest) => by
    intro k hit
    exact (covers_names b).union (covers_fields rest) k (Bool.or_eq_true _ _ |>.mp hit)

theorem covers_fields : ∀ fs : Children H K,
    Covers lane (fun k => mentionsFields k fs) (namesFields lane fs)
  | .nil => fun _ h => nomatch h
  | .cons _ b rest => by
    intro k hit
    exact (covers_names b).union (covers_fields rest) k (Bool.or_eq_true _ _ |>.mp hit)
end

/-- A changed level and a changed index need not agree. The change
summary here covers changed *indices*, after accounting for depth. -/
theorem reuse_when_disjoint {t : Syntax H K} {changes : Word}
    (depth : xs.length = ys.length ∨ Term.supportedAt 0 t = true)
    (tracked : Covers lane (fun k => find k xs ≠ find k ys) changes)
    (miss : separated (names lane t) changes) :
    close xs 0 t = close ys 0 t := by
  refine (close_eq _ _).mpr ⟨depth,?_⟩
  intro k hit
  by_contra changed
  exact disjoint (covers_names lane t) tracked miss k hit changed

/-- Clearing an entire closure requires both a name miss and the
absence of ambient indices. -/
theorem skip {xs : List K} {t : Syntax H K} (closed : Term.supportedAt 0 t)
    (miss : separated (names lane t) (summarize lane xs)) :
    close xs 0 t = t := by
  have tracked : Covers lane (fun k => find k xs ≠ find k []) (summarize lane xs) := by
    intro k changed
    cases hit : find k xs with
    | none => exact (changed hit).elim
    | some i => exact covers lane xs k (List.mem_of_getElem? (find_slot hit))
  exact (reuse_when_disjoint lane (.inr closed) tracked miss).trans (close_empty _ _)

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction

