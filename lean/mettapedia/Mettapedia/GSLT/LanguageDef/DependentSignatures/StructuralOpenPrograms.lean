module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralClosedPrograms
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.PatternTelescopes
public import Mathlib.Data.Nat.Pairing

/-! # Encoding open root patterns using scoped arguments

Each schematic unknown names a pair consisting of the argument's slot
and the number of local binders above the occurrence. Actual dependent
substitution weakens the ambient argument through exactly those binders.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenPrograms

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open TypedEquality.Normalization (wkN)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep
  (appTerm symTerm labelCode encode encodeList inst_appTerm inst_symTerm)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (toTerm inst inst_toTerm)

abbrev Row := RuleSyntax.Presentation.Schematic.Tm
variable {H : Type} {k n : Nat}
variable (codec : KernelAuthority.Checker.PartialCodec H Pattern) (scalars : PatternCodec.ScalarCodecs)

def lowerAt {m : Nat} (depth : Nat) (t : Tm H m) : Row :=
  StructuralPrograms.lowerTemplate codec scalars (Nat.pair) depth t

/-- Recover the slot and occurrence depth, then perform the actual
weakening of its assigned term and encode the result. -/
def transport (σ : Sub H k n) (key : Nat) : Expr :=
  let (slot,depth) := Nat.unpair key
  if h : slot < k then
    (Hosting.termEncoding codec (n+depth) scalars).store (rename (wkN depth) (σ ⟨slot,h⟩))
  else .sym 0

theorem transport_pair (σ : Sub H k n) (i : Fin k) (depth : Nat) :
    transport codec scalars σ (Nat.pair i.val depth) =
      (Hosting.termEncoding codec (n+depth) scalars).store (rename (wkN depth) (σ i)) := by
  unfold transport
  rw [Nat.unpair_pair]
  simp [i.isLt]

theorem transport_zero (σ : Sub H k n) (i : Fin k) :
    transport codec scalars σ (Nat.pair i.val 0) = (Hosting.termEncoding codec n scalars).store (σ i) := by
  rw [transport_pair,show (wkN 0 : Ren n n) = idRen from rfl,rename_id]
  rfl

/-- Read a subterm out through a sequence of binders. Each stage uses the
same checked partial inverse as source-directed matching. -/
def strengthen [DecidableEq H] : (depth : Nat) → Tm H (n+depth) → Option (Tm H n)
  | 0,t => some t
  | depth+1,t => (Matching.strengthenWith (.lam (.var 0)) t).bind (strengthen depth)

theorem strengthen_iff [DecidableEq H] (depth : Nat) (t : Tm H (n+depth)) (u : Tm H n) :
    strengthen depth t = some u ↔ rename (wkN depth) u = t := by
  induction depth with
  | zero =>
    change some t = some u ↔ rename idRen u = t
    rw [rename_id]
    simp [eq_comm]
  | succ d ih =>
    rw [strengthen,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v,one,more⟩
      have first := (Matching.strengthen_iff _ _ _).mp one
      have rest := (ih _).mp more
      rw [← rest,rename_comp] at first
      exact first
    · intro h
      refine ⟨rename (wkN d) u,(Matching.strengthen_iff _ _ _).mpr ?_,(ih _).mpr rfl⟩
      rw [rename_comp]
      exact h

/-- Reading a transported field back at its occurrence depth recovers
exactly its original ambient argument. -/
theorem recover_transport [DecidableEq H] (σ : Sub H k n) (i : Fin k) (depth : Nat) :
    ((Hosting.termEncoding codec (n+depth) scalars).read (transport codec scalars σ (Nat.pair i.val depth))).bind
      (strengthen depth) = some (σ i) := by
  rw [transport_pair,(Hosting.termEncoding codec (n+depth) scalars).read_store,Option.bind_some]
  exact (strengthen_iff depth _ _).mpr rfl

private def Agrees {j : Nat} (base : Sub H k n) (depth : Nat) (σ : Sub H j (n+depth)) : Prop :=
  ∀ i, if i.val < depth then ∃ z : Fin (n+depth), z.val = i.val ∧ σ i = .var z
  else ∃ z : Fin k, z.val = i.val-depth ∧ σ i = rename (wkN depth) (base z)

private theorem agrees_lift {j depth : Nat} {base : Sub H k n} {σ : Sub H j (n+depth)}
    (same : Agrees base depth σ) : Agrees base (depth+1) (liftSub σ) := by
  apply Fin.cases
  · simp [liftSub_zero]
  · intro i
    have h := same i
    by_cases localIndex : i.val < depth
    · simp [localIndex] at h ⊢
      obtain ⟨z,num,val⟩ := h
      exact ⟨z.succ,congrArg Nat.succ num,by rw [val]; rfl⟩
    · simp [localIndex] at h ⊢
      obtain ⟨z,num,val⟩ := h
      refine ⟨z,num,?_⟩
      rw [val,rename_comp]
      rfl

private theorem inst_at {j : Nat} (t : Tm H j) (base : Sub H k n) (depth : Nat)
    (σ : Sub H j (n+depth)) (compatible : Agrees base depth σ) :
    inst (transport codec scalars base) (lowerAt codec scalars depth t) =
      encode (PatternCodec.WithScalars.encodeTm scalars codec (subst σ t)) := by
  induction t generalizing depth with
  | var i =>
    have h := compatible i
    by_cases fixed : i.val < depth
    · simp only [fixed,if_true] at h
      obtain ⟨z,num,val⟩ := h
      simp [lowerAt,StructuralPrograms.lowerTemplate,fixed,inst_toTerm,subst,val,PatternCodec.WithScalars.encodeTm,num]
    · simp only [fixed,if_false] at h
      obtain ⟨z,num,val⟩ := h
      simp only [lowerAt,StructuralPrograms.lowerTemplate,fixed,if_false,subst,val]
      change transport codec scalars base (Nat.pair (i.val-depth) depth) = _
      rw [← num,transport_pair]
      rfl
  | const c | head c => exact inst_toTerm _ _
  | _ =>
    simp only [lowerAt,StructuralPrograms.lowerTemplate, StructuralPrograms.constructorRow, List.foldr, inst_appTerm, inst_symTerm, subst,
      PatternCodec.WithScalars.encodeTm, encode, encodeList, Expr.app.injEq, true_and, and_true]
    repeat' apply And.intro
    all_goals solve_by_elim [agrees_lift]

/-- Arbitrarily open assigned terms can occur at any binder depth. -/
theorem inst_lower (t : Tm H k) (σ : Sub H k n) :
    inst (transport codec scalars σ) (lowerAt codec scalars 0 t) =
      (Hosting.termEncoding codec n scalars).store (subst σ t) := by
  apply inst_at
  intro i
  simp only [Nat.not_lt_zero,if_false,Nat.sub_zero]
  refine ⟨i,rfl,?_⟩
  rw [show (wkN 0 : Ren n n) = idRen from rfl,rename_id]

/-- On a closed assignment the two implementations represent the same
term, at every binder in the template. -/
theorem agrees_closed (t : Tm H k) (σ : Sub H k 0) :
    inst (transport codec scalars σ) (lowerAt codec scalars 0 t) =
      inst (StructuralPrograms.assignment codec scalars σ) (StructuralClosedPrograms.lowerAt codec scalars 0 t) :=
  (inst_lower codec scalars t σ).trans (StructuralClosedPrograms.inst_lower codec scalars t σ).symm

/-- An argument referring to the nearest ambient binder remains attached
to it after insertion under a fresh lambda. -/
theorem open_lambda :
    let σ : Sub H 1 1 := fun _ => .var 0
    inst (transport codec scalars σ) (lowerAt codec scalars 0 (.lam (.var 1) : Tm H 1)) =
      (Hosting.termEncoding codec 1 scalars).store (.lam (.var 1)) :=
  inst_lower codec scalars _ _

def left (s : Schema H) :=
  appTerm (lowerAt codec scalars 0 s.leftType) (lowerAt codec scalars 0 s.left)

def right (s : Schema H) :=
  appTerm (lowerAt codec scalars 0 s.leftType) (lowerAt codec scalars 0 s.right)

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenPrograms
