module

public import Mettapedia.GSLT.Compilation.EvaluationScopedExtraction
import all Mettapedia.GSLT.Compilation.EvaluationScopedExtraction
public import Batteries.Tactic.OpenPrivate

/-! # Reopening an intrinsically scoped hole after refilling its context -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSchemaInstantiation
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope BindingContext BindingFrame fillContext argumentsAt assembleArguments)
open PartTransfer (locate atAs?)
variable {S : Signature}
local instance : Quiver (Scope S) := ScopedEncoding.bindingFrameQuiver S

def frameIndex {a b : Scope S} (f : BindingFrame S a b) : Nat := by
  cases f with | slot _ _ _ i _ => exact i.val

def address {a b : Scope S} (ctx : BindingContext S a b) : List Nat := by
  induction ctx with
  | nil => exact []
  | cons _ f ih => exact frameIndex f :: ih

private theorem frame_fill {Γ : Ctx S} {k : S.Srt} (op : S.Op k) (i : Fin (S.arity op).length)
    (siblings : (j : Fin (S.arity op).length) → j ≠ i → Term S (((S.arity op).get j).1 ++ Γ) ((S.arity op).get j).2)
    (v : Term S (((S.arity op).get i).1 ++ Γ) ((S.arity op).get i).2) :
    let args := assembleArguments Γ (S.arity op) (fun j => if e : j = i then e.symm ▸ v else siblings j e)
    argumentsAt args i = v ∧ PartTransfer.frame op args i = BindingFrame.slot Γ k op i siblings := by
  dsimp only
  constructor
  · rw [ScopedEncoding.argumentsAt_assemble]; simp
  · unfold PartTransfer.frame
    congr 1
    funext j ne
    rw [ScopedEncoding.argumentsAt_assemble]; simp [ne]

/-- Every payload fits back into the same intrinsically typed hole at the
same constructor address, with the original sibling terms retained. -/
theorem locate_fill {a b : Scope S} (ctx : BindingContext S a b) (v : Term S a.1 a.2) :
    locate (fillContext ctx v) (address ctx) = some ⟨a,v,ctx⟩ := by
  induction ctx with
  | nil => rfl
  | cons prev f ih =>
    cases f with
    | slot Γ k op i siblings =>
      let child := fillContext prev v
      let args := assembleArguments Γ (S.arity op) (fun j => if e : j = i then e.symm ▸ child else siblings j e)
      obtain ⟨selected,frame⟩ := frame_fill op i siblings child
      change locate (.op op args) (i.val :: address prev) = _
      rw [locate,dite_eq_left i.isLt]
      change (locate (argumentsAt args i) (address prev)).bind _ = _
      rw [selected,ih]
      simp only [Option.bind_some,Option.pure_def]
      exact congrArg (fun f => some (PartTransfer.Located.mk a v (prev.cons f))) frame

theorem address_locate {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) (p : List Nat)
    {z : PartTransfer.Located S (Γ,s)} (hit : locate t p = some z) : address z.context = p := by
  induction p generalizing Γ s with
  | nil => cases hit; rfl
  | cons i ps ih =>
    cases t with
    | var => cases hit
    | op op args =>
      by_cases good : i < (S.arity op).length
      · cases child : locate (argumentsAt args ⟨i,good⟩) ps with
        | none => simp [locate,good,child] at hit
        | some part =>
          simp [locate,good,child] at hit
          subst z
          change i :: address part.context = i :: ps
          rw [ih _ child]
      · simp [locate,good] at hit

theorem atAs_fill [DecidableEq S.Srt] {a b : Scope S} (ctx : BindingContext S a b) (v : Term S a.1 a.2) :
    atAs? (fillContext ctx v) (address ctx) a = some (ctx,v) := by
  simp [atAs?,locate_fill]

open EvaluationScopedExtraction (Ext Focus focus?)
open Mettapedia.GSLT.Compilation.EvaluationScopedExtraction (call?)

theorem focus_address {V : Type} [DecidableEq V] {d : V → MetaArity S} {x : V} {A : Ctx S} {i : S.Srt}
    {t : Term (Ext S d) A i} {p : List Nat} {f : Focus d x A i} (found : focus? x t p = some f) :
    address f.context = p := by
  obtain ⟨z,at_,selected⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨f',value,rfl⟩ := Option.map_eq_some_iff.mp selected
  have known := address_locate t p at_
  rcases z with ⟨⟨Δ,j⟩,v,ctx⟩
  cases v with
  | var => cases value
  | op op args =>
    cases op with
    | inl => cases value
    | inr head =>
      cases head using @ContextualFamily.Operator.casesOn S V d with
      | mk y =>
        by_cases same : y = x
        · subst y
          simp [call?] at value
          cases value
          exact known
        · simp [call?,same] at value

#print axioms locate_fill
#print axioms focus_address
end Mettapedia.GSLT.Compilation.EvaluationScopedSchemaInstantiation
