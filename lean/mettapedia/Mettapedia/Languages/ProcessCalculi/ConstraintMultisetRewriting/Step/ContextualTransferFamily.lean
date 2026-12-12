module

public import Mettapedia.OSLF.Syntax.ScopedMultiPosition

/-!
# Joint transfer between scoped positions

Every right-hand side opens a part of the same entry view. Capture
abstracts only over the declared formals; use supplies arguments in the
destination telescope. A fixed-arity take is paired with its replacement
at the same position. Missing sources, wrong scopes, and escaping
captures refuse the entire family before rebuilding the destination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ContextualTransferFamily

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.PartTransfer (Spine atAs? move? move_exact Covered)
open Mettapedia.OSLF.Binding.ScopedMultiPosition
open Mettapedia.OSLF.Binding.ScopedMultiPosition.Cut (ScopedValue)

variable {S : Signature} {O : Type*} {Γ : Ctx S} {s : S.Srt}

/-- A read of an occurrence and part, plus capture and use spines.
The source telescope is checked; the destination telescope is inferred
from the selected site's position. -/
structure Move (S : Signature) (O : Type*) (destination : Ctx S) where
  source : O
  path : List Nat
  parameters : Ctx S
  telescope : Ctx S
  capture : Spine S parameters telescope
  arguments : Spine S parameters destination

def Move.open? [DecidableEq S.Srt] (entry : O → Option (ScopedValue S))
    (request : Move S O Γ) (sort : S.Srt) : Option (Term S Γ sort) := do
  let root ← entry request.source
  let (_, value) ← atAs? root.2 request.path (request.telescope, sort)
  move? request.capture request.arguments value

/-- The specification reads the original part. Its abstract body
renames back to that part, and its capture-avoiding instantiation is
the proposed replacement. -/
def Move.Valid [DecidableEq S.Srt] (entry : O → Option (ScopedValue S))
    (request : Move S O Γ) (out : Term S Γ s) : Prop :=
  ∃ (root : ScopedValue S)
    (context : ScopedEncoding.BindingContext S (request.telescope, s) root.1)
    (value : Term S request.telescope s)
    (formals : VariableArguments request.capture) (body : Term S request.parameters s),
    entry request.source = some root ∧
      atAs? root.2 request.path (request.telescope, s) = some (context, value) ∧
      recognizeVariableArguments request.capture = some formals ∧
      rename formals.rho body = value ∧ bind (argsToSub request.arguments) body = out

theorem Move.open_exact [DecidableEq S.Srt] (entry : O → Option (ScopedValue S))
    (request : Move S O Γ) (out : Term S Γ s) :
    request.open? entry s = some out ↔ request.Valid entry out := by
  unfold open? Valid
  cases read : entry request.source with
  | none => simp
  | some root =>
    cases found : atAs? root.2 request.path (request.telescope, s) with
    | none => simp [found]
    | some part =>
      obtain ⟨context, value⟩ := part
      simp [found, move_exact]
      constructor
      · rintro ⟨formals, legal, body, readBack, placed⟩
        exact ⟨formals, body, readBack.symm, legal, placed⟩
      · rintro ⟨formals, body, readBack, legal, placed⟩
        exact ⟨formals, legal, body, readBack.symm, placed⟩

def moves? [DecidableEq S.Srt] (entry : O → Option (ScopedValue S)) {t : Term S Γ s}
    (cut : Cut S t) (requests : (p : Site S cut) → Move S O (p.contextAt Γ)) :
    Option (Term S Γ s) :=
  cut.fillChecked (fun p => (requests p).open? entry p.sortAt)

/-- A joint firing succeeds exactly when every requested move is valid
at the entry view. A refusal has no published term. -/
theorem moves_exact [DecidableEq S.Srt] (entry : O → Option (ScopedValue S)) {t : Term S Γ s}
    (cut : Cut S t) (requests : (p : Site S cut) → Move S O (p.contextAt Γ))
    (out : Term S Γ s) :
    moves? entry cut requests = some out ↔
      ∃ replacements : cut.Values Γ,
        (∀ p, (requests p).Valid entry (replacements p)) ∧ cut.fill replacements = out := by
  unfold moves?
  simp only [Cut.fillChecked_exact, Move.open_exact]

theorem refuses_escaping_move [DecidableEq S.Srt] (entry : O → Option (ScopedValue S))
    {t : Term S Γ s} (cut : Cut S t) (requests : (p : Site S cut) → Move S O (p.contextAt Γ))
    (p : Site S cut) (root : ScopedValue S)
    (context : ScopedEncoding.BindingContext S ((requests p).telescope, p.sortAt) root.1)
    (value : Term S (requests p).telescope p.sortAt)
    (read : entry (requests p).source = some root)
    (located : atAs? root.2 (requests p).path ((requests p).telescope, p.sortAt) =
      some (context, value))
    (escapes : ∀ formals, recognizeVariableArguments (requests p).capture = some formals →
      ¬ Covered formals.inverse value) :
    moves? entry cut requests = none := by
  cases result : moves? entry cut requests with
  | none => rfl
  | some out =>
    obtain ⟨rs, each, _⟩ := (moves_exact entry cut requests out).mp result
    have accepted := (Move.open_exact entry (requests p) (rs p)).mpr (each p)
    have defined : (move? (requests p).capture (requests p).arguments value).isSome :=
      Option.isSome_iff_exists.mpr ⟨rs p, by simpa [Move.open?, read, located] using accepted⟩
    obtain ⟨formals, nd, covered⟩ := (PartTransfer.move_defined ..).mp defined
    exact False.elim (escapes formals nd covered)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ContextualTransferFamily
