module

public import Mettapedia.Machines.Places.ContextSlice

/-!
# Relocating a checked judgment after edits to the retained declarations

The destination is smaller after its skipped rows have been removed.
Put this new telescope in the old positions and compare only the answers
which contributed to the derivation. A domain query can survive an edit
to the value of a let. A query that unfolded it observes the change.

A proposed bit vector is untrusted. All three expressions have to come
from the common depth, and the destination has to admit the indicated
placement of its dependent declarations. Checked transport uses the same
theory, permissions, number of universe parameters and safety judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ContextTransfer

open Mettapedia.Languages.Lean.Spec Lean4Lean
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open ContextPlacement ContextReads LeanReads ContextSlice
open _root_.Lean (DefinitionSafety)
open Revision (Derives Theory)

variable {θ φ : Thin} {p q : List Gap} {Γ Δ Ω : List LocalDecl}
    {needs : List (Nat × Aspect)} {l r T a b B : Expr}

/-- No declaration from the old environment is installed in the new one. -/
def gaps : Thin → List Gap
  | [] => []
  | false :: rest => ⟨0,padding⟩ :: gaps rest
  | true :: rest => under (gaps rest)

theorem gaps_eq (layout : Layout θ p Γ) : gaps θ = mask p := by
  induction layout with
  | outer => rfl
  | skip _ _ ih => rw [gaps,ih]; rfl
  | keep _ _ ih => simp only [gaps,ih,under,mask,List.map_map]; rfl

theorem mask_gaps (θ : Thin) : mask (gaps θ) = gaps θ := by
  induction θ with
  | nil => rfl
  | cons bit θ ih =>
    cases bit
    · simp [gaps, mask] at ih ⊢
      exact ih
    · rw [gaps,show ∀ p, mask (under p) = under (mask p) by
        intro p; simp only [mask,under,List.map_map]; rfl,ih]

def agrees (source proposal : List LocalDecl) (reads : List (Nat × Aspect)) : Bool :=
  reads.all fun ask =>
    decide ((reply view proposal ask).map key = (reply view source ask).map key)

theorem agrees_iff : agrees Δ Ω needs = true ↔ Agrees view Δ Ω needs := by
  simp only [agrees, List.all_eq_true, decide_eq_true_eq, Agrees]
  constructor
  · exact fun h q mem => Option.map_injective key_injective (h q mem)
  · exact fun h item mem => congrArg (Option.map key) (h item mem)

def transfer (src dst : Thin) (source target : List LocalDecl)
    (reads : List (Nat × Aspect)) (x y A : Expr) : Option (Expr × Expr × Expr) := do
  let (p,base) ← split dst target
  let holes := gaps src
  let proposal ← place holes base
  if agrees source proposal reads then
    let x' ← lower holes x
    let y' ← lower holes y
    let A' ← lower holes A
    some (embed p x', embed p y', embed p A')
  else none

/-- Decompose every success. Conversely, these conditions suffice for
the algorithm to return exactly this answer. -/
theorem transfer_iff :
    transfer θ φ Δ Ω needs l r T = some (a,b,B) ↔
      ∃ (q : List Gap) (base proposal : List LocalDecl) (x y A : Expr),
        Layout φ q base ∧ place q base = some Ω ∧
        place (gaps θ) base = some proposal ∧ Agrees view Δ proposal needs ∧
        embed (gaps θ) x = l ∧ embed (gaps θ) y = r ∧ embed (gaps θ) A = T ∧
        embed q x = a ∧ embed q y = b ∧ embed q A = B := by
  constructor
  · intro ok
    simp only [transfer, Bind.bind, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨q,base⟩,s,proposed,fits,h⟩ := ok
    split at h
    · rename_i same
      simp only [Option.bind_eq_some_iff, lower_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨x,hx,y,hy,A,hA,out⟩ := h
      obtain ⟨layout,placed⟩ := split_sound s
      exact ⟨q,base,proposed,x,y,A,layout,placed,fits,agrees_iff.mp same,hx,hy,hA,out⟩
    · contradiction
  · rintro ⟨q,base,proposed,x,y,A,layout,placed,fits,same,rfl,rfl,rfl,rfl,rfl,rfl⟩
    unfold transfer
    rw [layout.complete placed]
    simp [fits, agrees_iff.mpr same, lower_iff]
    exact ⟨x,rfl,y,rfl,A,rfl,rfl,rfl,rfl⟩

theorem accepted {J : List LocalDecl → Expr → Expr → Expr → Prop} (laws : Laws J)
    (checked : Uses view Δ needs (fun ctx => J ctx l r T))
    (ok : transfer θ φ Δ Ω needs l r T = some (a,b,B)) : J Ω a b B := by
  obtain ⟨p,base,proposed,x,y,A,_,target,source,same,rfl,rfl,rfl,rfl,rfl,rfl⟩ := transfer_iff.mp ok
  exact laws.reuse (p := gaps θ) (by rwa [mask_gaps]) target (checked.move same)

/-- An unedited, unshifted judgment is always reusable. -/
theorem identity (Δ : List LocalDecl) (needs : List (Nat × Aspect)) (x y A : Expr) :
    transfer [] [] Δ Δ needs x y A = some (x,y,A) := by
  exact transfer_iff.mpr ⟨[],Δ,Δ,x,y,A,.outer,rfl,rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The comparison of all retained declarations is sufficient but can
be stricter. Even when the old test chose a different set of holes, a
successful proposal is accepted here with exactly the same result. -/
theorem extends_relocate (old : relocate θ φ Δ Ω needs l r T = some (a,b,B)) :
    transfer θ φ Δ Ω needs l r T = some (a,b,B) := by
  obtain ⟨p,q,base,x,y,A,ps,hs,pt,ht,kept,rfl,rfl,rfl,rfl,rfl,rfl⟩ := relocate_iff.mp old
  obtain ⟨proposed,fits,_,read⟩ := Mask.construct hs
  apply transfer_iff.mpr
  rw [gaps_eq ps]
  refine ⟨q,base,proposed,x,y,A,pt,ht,fits,?_,embed_mask _ _,embed_mask _ _,embed_mask _ _,rfl,rfl,rfl⟩
  intro ask hit
  obtain ⟨i,atIndex⟩ := coverage ps kept ask hit
  simp only [reply, ← atIndex, read]

/-- Every revision derivation has a single finite set of observations
valid for any future proposal. The witness comes from its proof, not
from the author of the proposed layout. -/
theorem revision_transfer {t : Theory} {U : Nat} {s : DefinitionSafety}
    (closed : EnvClosed t.visible t.equations) (checked : Derives t U s Δ l r T) :
    ∃ qs, Uses view Δ qs (fun ctx => Derives t U s ctx l r T) ∧
      ∀ src dst target x y A, transfer src dst Δ target qs l r T = some (x,y,A) →
        Derives t U s target x y A := by
  obtain ⟨qs,evidence⟩ := tracked checked
  exact ⟨qs,evidence,fun _ _ _ _ _ _ h => accepted (revision closed) evidence h⟩

namespace Examples

def propTy := Expr.sort .zero
def typeTy := Expr.sort (.succ .zero)
def old : List LocalDecl := [.ldecl propTy (.bvar 0),.cdecl propTy,.cdecl propTy]
def revised : List LocalDecl := [.cdecl typeTy,.ldecl propTy (.bvar 1),.cdecl propTy,.cdecl propTy]

/-- The let now uses the other proof and has moved under one more
binder. Its type is unchanged. The two requests are distinguished. -/
theorem changed_implementation :
    relocate [] [false] old revised [(0,.domain)] (.bvar 0) (.bvar 0) propTy = none ∧
    transfer [] [false] old revised [(0,.domain)] (.bvar 0) (.bvar 0) propTy =
      some (.bvar 1,.bvar 1,propTy) ∧
    transfer [] [false] old revised [(0,.definition)] (.bvar 0) (.bvar 1) propTy = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem typed_result {t : Theory} (closed : EnvClosed t.visible t.equations) (U : Nat)
    (s : DefinitionSafety) : Derives t U s revised (.bvar 1) (.bvar 1) propTy := by
  have source : LocalTyLookup old 0 propTy := .zeroL
  exact accepted (revision closed) (type_at source) changed_implementation.2.1

theorem capture :
    transfer [false] [] old old [] (.bvar 0) (.bvar 0) propTy = none := by rfl

theorem stale_domain :
    transfer [] [] old [.cdecl typeTy] [(0,.domain)] (.bvar 0) (.bvar 0) propTy = none := by rfl

end Examples

end Mettapedia.Machines.Places.ContextTransfer
