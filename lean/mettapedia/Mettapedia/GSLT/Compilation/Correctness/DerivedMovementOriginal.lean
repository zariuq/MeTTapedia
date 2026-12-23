module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementEmbed

/-!
# Exact compatibility on the old reader's keys

Forgetting the distinction between firing-only and mixed words via
the canonical inclusion commutes with the actual partial evaluator,
including failures and unused or missing keys.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Lift

open Prefixes Independent
open Independent.Reader (Sends)
open Live (word)

variable {κ : Type} {term : State A → State B} (r : Independent.Reader term κ)

theorem entries (p : History A) :
    Reader.inputs (X := ⟨A⟩) (Path.positive p) = (authentic p.block.val).map ticket := by
  apply (Function.Injective.list_map (Subtype.val_injective : Function.Injective
    (Subtype.val : Ticket ⟨A⟩ → Command)))
  rw [Reader.supplied,List.map_map]
  change ((authentic p.block.val).map Subtype.val).map Command.fire = _
  rw [List.map_map]
  rfl

theorem actual (p : History A) (ks : List κ) (q : Path B) :
    (reader r).result (Path.positive p) ks = some q ↔
      ∃ b, Independent.Reader.play r p ks = some b ∧ Path.positive b = q := by
  rw [Reader.returned,entries]
  constructor
  · rintro ⟨first,_,proofs⟩
    obtain ⟨ys,sent,eq⟩ := (printed r _ _ _).mp proofs
    obtain ⟨b,played,same⟩ := Independent.Reader.obtain_block r p.block ks ys sent
    exact ⟨_,played,Path.agree _ _ first.symm ((congrArg (List.map Command.fire) same).trans eq)⟩
  · rintro ⟨q,ok,rfl⟩
    obtain ⟨sx,sy, _⟩ := (Independent.Reader.exact r p q).mp ⟨_,ok⟩
    exact ⟨sx,sy,(printed r _ _ _).mpr ⟨_,(Independent.Reader.play_iff ..).mp ok,rfl⟩⟩

theorem conservative (p : History A) (ks : List κ) :
    (reader r).result (Path.positive p) ks =
      (Independent.Reader.play r p ks).map Path.positive := by
  apply Option.ext
  intro q
  exact (actual r p ks q).trans Option.map_eq_some_iff.symm

theorem reflects (p : History A) (q : History B) (ks : List κ) :
    (reader r).result (Path.positive p) ks = some (Path.positive q) ↔
      Independent.Reader.play r p ks = some q := by
  rw [actual]
  simp only [Path.faithful_positive.eq_iff,exists_eq_right]

end Lift

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
