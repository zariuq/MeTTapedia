module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportLedger
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportSchedules
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferRunPublication

/-! # One original activation per application, including exported locals
The binary permission check is distinct from the original firing. It
requires different slots for the matcher and exported locals, and no
reissue of scopes retained at entry or spent during the proposed word.
It does not disallow using a previous export obtained by a later read. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
open Mettapedia.OSLF.Binding
open ContextualFamily (supportArgs)
open Activation (View PublicEvent decl key)
open ScopedEncoding (Scope)
open ScopedTransfers (Schedules.World Live.Entry)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "W" => ScopedTransfers.Schedules.World S (decl locals captures) outer (I × Nat)
variable (P : Catalogue locals captures O I)

def original (z : I × Nat) := openRule (key z.2 (P.localOf z.1)) (specialize (P.recipe z.1) z.2)
def display (e : (I × Nat) × ScopedTransfers.Live.Entry S D O) : PublicEvent (indexed P) :=
  ⟨e.1,readback (key e.1.2 (P.localOf e.1.1)) e.2⟩
def visible (s : W) : View (indexed P) outer := (s.roots,s.history.map (display P))

variable [DecidableEq L] [DecidableEq C]
def permitted (F : Finset Nat) : List (I × Nat) → Bool
  | [] => true
  | z::zs => decide (z.2 ∉ F ∧ Sum.inl (P.localOf z.1) ∉ supportArgs (P.recipe z.1).us) &&
    permitted (insert z.2 F) zs

theorem permitted_exact (F : Finset Nat) (w : List (I × Nat)) :
    permitted P F w = true ↔ (w.map Prod.snd).Nodup ∧
      ∀ z ∈ w, z.2 ∉ F ∧ Sum.inl (P.localOf z.1) ∉ supportArgs (P.recipe z.1).us := by
  induction w generalizing F with
  | nil => simp [permitted]
  | cons z zs ih =>
    simp only [permitted,Bool.and_eq_true_iff,decide_eq_true_eq,ih,List.map_cons,List.nodup_cons,
      List.forall_mem_cons,Finset.mem_insert,not_or]
    constructor
    · rintro ⟨hz,nd,more⟩
      refine ⟨⟨?_,nd⟩,hz,fun t h => ⟨(more t h).1.2,(more t h).2⟩⟩
      rintro mem; obtain ⟨t,h,eq⟩ := List.mem_map.mp mem
      exact (more t h).1.1 eq
    · rintro ⟨⟨apart,nd⟩,hz,more⟩
      exact ⟨hz,nd,fun t h => ⟨⟨fun eq => apart (List.mem_map.mpr ⟨t,h,eq⟩),(more t h).1⟩,(more t h).2⟩⟩

variable [DecidableEq S.Srt] [DecidableEq O]
set_option backward.isDefEq.respectTransparency false in
theorem one (s : W) (F : Finset Nat) (z : I × Nat) (world : Ledger.Covers F s.roots)
    (fresh : z.2 ∉ F) (separate : Sum.inl (P.localOf z.1) ∉ supportArgs (P.recipe z.1).us) :
    (ScopedTransfers.Schedules.step (original P) s z).map (visible P) =
      Activation.readStep (indexed P) (visible P s) z ∧
    ∀ t, ScopedTransfers.Schedules.step (original P) s z = some t → Ledger.Covers (insert z.2 F) t.roots := by
  let k := P.localOf z.1
  let p := P.recipe z.1
  have good := Ledger.formal_free p world fresh separate
  have hit := private_exact s.roots (key z.2 k) (specialize p z.2) good
  unfold named at hit
  cases h : ScopedTransfers.Live.attempt s.roots (original P z) with
  | none =>
    change ScopedTransfers.Live.attempt s.roots (openRule (key z.2 k) (specialize p z.2)) = none at h
    rw [h] at hit
    constructor
    · simp [ScopedTransfers.Schedules.step,original,k,p,Activation.readStep,indexed,visible,h,← hit]
    · intro t issued; simp [ScopedTransfers.Schedules.step,original,k,p,h] at issued
  | some en =>
    rcases en with ⟨e,next⟩
    change ScopedTransfers.Live.attempt s.roots (openRule (key z.2 k) (specialize p z.2)) = some (e,next) at h
    rw [h] at hit
    have d : direct s.roots (specialize p z.2) = some (readback (key z.2 k) e,next) := hit.symm
    constructor
    · simp [ScopedTransfers.Schedules.step,original,Activation.readStep,indexed,visible,display,k,p,h,d]
    · intro t issued
      obtain rfl : (⟨next,(z,e)::s.history⟩ : W) = t := by
        unfold ScopedTransfers.Schedules.step at issued
        change ScopedTransfers.Live.attempt s.roots (original P z) = some (e,next) at h
        rw [h] at issued
        exact Option.some.inj issued
      exact Ledger.after F z.2 p world d

theorem word (s : W) (F : Finset Nat) (w : List (I × Nat)) (world : Ledger.Covers F s.roots)
    (ok : permitted P F w = true) :
    (JointRound.run (ScopedTransfers.Schedules.step (original P)) s w).map (visible P) =
      JointRound.run (Activation.readStep (indexed P)) (visible P s) w := by
  induction w generalizing F s with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨⟨newScope,clean⟩,rest⟩ := (Bool.and_eq_true_iff.mp ok).imp_left of_decide_eq_true
    obtain ⟨same,covered⟩ := one P s F z world newScope clean
    simp only [JointRound.run,← same]
    cases h : ScopedTransfers.Schedules.step (original P) s z with
    | none => rfl
    | some mid => exact ih mid _ (covered mid h) rest

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
