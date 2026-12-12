module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOccurrenceEdits
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedHeapTransfer

/-! # The existing presentation respects semantic address separation
The encoding of a child port is prefix-free. An enclosing binder's metadata
is not itself a semantic child port. Sibling data is needed to reconstruct
the root but not to compute this address. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPorts
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope BindingContext BindingFrame fillContext argumentsAt)
open PartTransfer (atAs? frame)
open ScopedHeapTransfer (lowerContext lowerFrame coded)
open Publication (Address separated)
variable {S : Signature} {Γ : Ctx S} {s : S.Srt}

def encode : Path → Path
  | [] => []
  | i::ps => 1::BinderHeap.fieldPath i (encode ps)

theorem field_prefix (i j : Nat) (p q : Path) :
    (BinderHeap.fieldPath i p).isPrefixOf (BinderHeap.fieldPath j q) = ((i == j) && p.isPrefixOf q) := by
  induction i generalizing j with
  | zero => cases j <;> simp [BinderHeap.fieldPath,List.isPrefixOf]
  | succ i ih => cases j <;> simp [BinderHeap.fieldPath,List.isPrefixOf,ih]

theorem field_length (i : Nat) (p : Path) : (BinderHeap.fieldPath i p).length = i+1+p.length := by
  induction i with
  | zero => simp [BinderHeap.fieldPath,Nat.add_comm]
  | succ i ih => simp [BinderHeap.fieldPath,ih]; omega

/-- This witness uses a linked field sequence; do not charge it one hop per
semantic child. The result is a layout cost, not a lower bound for CeTTa. -/
theorem encode_length (p : Path) : (encode p).length = p.sum + 2*p.length := by
  induction p with
  | nil => rfl
  | cons i ps ih => simp [encode,field_length,ih]; omega

theorem prefix_exact (p q : Path) : (encode p).isPrefixOf (encode q) = p.isPrefixOf q := by
  induction p generalizing q with
  | nil => rfl
  | cons i ps ih => cases q <;> simp [encode,List.isPrefixOf,field_prefix,ih]

def address {O : Type} (a : Address O) : Address O := (a.1,encode a.2)

theorem separated_exact {O : Type} [DecidableEq O] (a b : Address O) :
    separated (address a) (address b) = separated a b := by simp [separated,address,prefix_exact]

private theorem frame_path (code : Presentation.Intrinsic.HeadPresentation S)
    (op : S.Op s) (xs : Args S (S.arity op) Γ) (i : Fin (S.arity op).length)
    (c : ScopedHeapTransfer.CtxPos) :
    (BinderHeap.shell (lowerFrame code (frame op xs i) c)).path = 1::BinderHeap.fieldPath i (BinderHeap.shell c).path := by
  unfold lowerFrame frame; rw [BinderHeap.child_path]
  simp

theorem context_path [DecidableEq S.Srt] (code : Presentation.Intrinsic.HeadPresentation S)
    (host : Term S Γ s) (p : Path) (hole : Scope S) (ctx : BindingContext S hole (Γ,s)) (v : ScopedAddress.At hole)
    (ok : atAs? host p hole = some (ctx,v)) : (BinderHeap.shell (lowerContext code ctx)).path = encode p := by
  induction p generalizing Γ s with
  | nil =>
    unfold atAs? at ok; simp only [PartTransfer.locate,Option.bind_eq_bind,Option.bind_some] at ok
    split at ok
    · rename_i same; subst hole; cases ok; rfl
    · cases ok
  | cons i ps ih =>
    cases host with
    | var => simp [atAs?,PartTransfer.locate] at ok
    | op op xs =>
      by_cases good : i < (S.arity op).length
      · rw [ScopedAddress.at_child op xs ⟨i,good⟩] at ok
        obtain ⟨⟨sub,old⟩,at_,match_⟩ := Option.map_eq_some_iff.mp ok
        cases match_
        change (BinderHeap.shell (lowerFrame code (frame op xs ⟨i,good⟩) (lowerContext code sub))).path = _
        rw [frame_path,ih _ _ at_]; rfl
      · simp [ScopedAddress.outside op xs ps hole good] at ok

theorem read_exact [DecidableEq S.Srt] (code : Presentation.Intrinsic.HeadPresentation S) (host : Term S Γ s)
    (p : Path) (hole : Scope S) (ctx : BindingContext S hole (Γ,s)) (v : ScopedAddress.At hole)
    (ok : atAs? host p hole = some (ctx,v)) : part? (coded code host) (encode p) = some (coded code v) := by
  rw [← context_path code host p hole ctx v ok,← PartTransfer.checked_readback _ _ _ ok]
  unfold coded; rw [← ScopedHeapTransfer.lower_fill]
  exact BinderHeap.focus_exact ..

theorem put_exact [DecidableEq S.Srt] (code : Presentation.Intrinsic.HeadPresentation S) (host : Term S Γ s)
    (p : Path) (hole : Scope S) (v : ScopedAddress.At hole) {out : Term S Γ s}
    (ok : ScopedAddress.put host p hole v = some out) :
    replace? (coded code host) (encode p) (coded code v) = some (coded code out) := by
  obtain ⟨⟨ctx,old⟩,located,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [← context_path code host p hole ctx old located]
  apply (replace_exact ..).mpr
  rw [← PartTransfer.checked_readback _ _ _ located]
  unfold coded; rw [← ScopedHeapTransfer.lower_fill,← ScopedHeapTransfer.lower_fill]
  exact BinderHeap.edit_exact ..

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPorts
