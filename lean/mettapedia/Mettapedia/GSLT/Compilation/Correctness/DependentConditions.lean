module

public import Mettapedia.GSLT.Compilation.Correctness.DependentSymbols

/-!
# Checked dependent substitutions at judgment slots

The actual arguments of a judgment form a substitution from the
declaration telescope to the current context. Each slot is checked at
its type after substituting its predecessors. The check always includes
the ambient context, even for an empty list of arguments. Proposals can
fail to produce a certificate. Only replay licenses an answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (Answers)
open DependentFormation.Standard (decoder choices Evidence)
open FormationSensitiveRuleSignature (judgment)
open ModuleSource.JudgmentTelescopes (Header Rule)
open DependentSignatures (Profile)

variable {n m : Nat}

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y
local instance (e : Entry) : DecidableRel (rules e).headTyping :=
  fun a b => inferInstanceAs (Decidable (Tower.rules.headTyping a b))
local instance (e : Entry) : DecidablePred (rules e).isUniverse :=
  fun a => inferInstanceAs (Decidable (Tower.rules.isUniverse a))
local instance (e : Entry) : ∀ a b c, Decidable ((rules e).join a b c) :=
  fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance (e : Entry) : DecidableRel (rules e).cumulative :=
  fun a b => inferInstanceAs (Decidable (Tower.rules.cumulative a b))
local instance (e : Entry) : DecidableRel (rules e).headEq :=
  fun a b => inferInstanceAs (Decidable (Tower.rules.headEq a b))

abbrev ScopeProof (n : Nat) :=
  StructuralTypingReplay.ContextCode Tower.Head
    (FormationSensitiveElaboration.ConversionCode Tower.Head decoder.Code) n

variable (e : Entry)

def scopeCheck (Γ : Tower.Ctx n) (proof : ScopeProof n) :=
  StructuralTypingReplay.checkContext (rules e)
    (ConversionCode := FormationSensitiveElaboration.ConversionCode Tower.Head decoder.Code)
    (fun code x y => code.check (rules e).headEq decoder.decode x y) Γ proof

theorem scope_iff (Γ : Tower.Ctx n) :
    (∃ h, scopeCheck e Γ h) ↔ Answers (program e) (.context Γ) := by
  rw [DependentFormation.answers_iff]
  change _ ↔ FormationSensitive.ContextFormation (rules e) Γ
  constructor
  · rintro ⟨cert,h⟩
    exact StructuralTypingReplay.checkContext_sound (rules e)
      (ConversionCode := FormationSensitiveElaboration.ConversionCode Tower.Head decoder.Code)
      (fun code x y => code.check (rules e).headEq decoder.decode x y)
      (fun seen => StructuralConversionCode.Code.check_sound decoder seen) cert h
  · exact StructuralTypingReplay.checkContext_complete (rules e)
      (ConversionCode := FormationSensitiveElaboration.ConversionCode Tower.Head decoder.Code)
      (fun code x y => code.check (rules e).headEq decoder.decode x y)
      (fun seen => (StructuralConversionCode.Code.conversion_iff_checked decoder).mp seen)

inductive Check where
  | scope {n : Nat} (Γ : Tower.Ctx n)
  | field {n : Nat} (Γ : Tower.Ctx n) (value type : Tower.Tm n)

namespace Check

def Proof : Check → Type
  | @scope n _ => ScopeProof n
  | @field n .. => Evidence n

def answer : Check → DependentFormation.Query Tower.Head
  | .scope Γ => .context Γ
  | .field Γ t a => .check (judgment Γ t a)

def verify : (q : Check) → q.Proof → Bool
  | .scope Γ,p => scopeCheck e Γ p
  | .field Γ t a,p => FormationSensitiveElaboration.replay (rules e) decoder Γ t a p

def propose (fuel : Nat) : (q : Check) → Option q.Proof
  | .scope Γ => FormationSensitiveElaboration.context (rules e) choices fuel Γ
  | .field Γ t a => FormationSensitiveElaboration.elaborate (rules e) decoder choices fuel Γ t a

theorem verify_iff (q : Check) :
    (∃ h, verify e q h) ↔ Answers (program e) q.answer := by
  cases q with
  | scope Γ => exact scope_iff e Γ
  | field Γ t a => exact (DependentFormation.replay_iff (program e) decoder Γ t a).symm

end Check

def Valid (qs : List Check) := ∀ q ∈ qs, Answers (program e) q.answer

abbrev Receipts (qs : List Check) := ∀ i : Fin qs.length, (qs.get i).Proof

def replay (qs : List Check) (proofs : Receipts qs) : Bool :=
  (List.finRange qs.length).all (fun i => Check.verify e (qs.get i) (proofs i))

theorem replay_iff (qs : List Check) :
    (∃ proofs, replay e qs proofs) ↔ Valid e qs := by
  constructor
  · rintro ⟨h,all⟩ q mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact (Check.verify_iff e _).mp
      ⟨h i,List.all_eq_true.mp all i (List.mem_finRange _)⟩
  · intro ok
    have witnesses : ∀ i : Fin qs.length, ∃ h, Check.verify e (qs.get i) h :=
      fun i => (Check.verify_iff e _).mpr (ok _ (List.get_mem qs i))
    choose proofs h using witnesses
    exact ⟨proofs,List.all_eq_true.mpr (fun i _ => h i)⟩

def propose (fuel : Nat) (qs : List Check) : Option (Receipts qs) := do
  let value := fun i : Fin qs.length => Check.propose e fuel (qs.get i)
  if found : ∀ i : Fin qs.length, (value i).isSome then
    let proof : Receipts qs := fun i => (value i).get (found i)
    if replay e qs proof then some proof else none
  else none

theorem proposed (fuel : Nat) (qs : List Check) {h : Receipts qs}
    (seen : propose e fuel qs = some h) : Valid e qs := by
  apply (replay_iff e qs).mp
  simp only [propose] at seen
  split at seen <;> try contradiction
  split at seen <;> try contradiction
  rename_i checked
  exact ⟨_,checked⟩

def slots (Δ : Tower.Ctx m) (Γ : Tower.Ctx n) (σ : Sub Tower.Head m n) : List Check :=
  .scope Γ :: List.ofFn fun i : Fin m => .field Γ (σ i.rev) (subst σ (Δ.lookup i.rev))

theorem slots_iff (Δ : Tower.Ctx m) (Γ : Tower.Ctx n) (σ : Sub Tower.Head m n) :
    Valid e (slots Δ Γ σ) ↔
      FormationSensitive.ContextFormation (rules e) Γ ∧
        FormationSensitive.CtxMor (rules e) Δ Γ σ := by
  unfold Valid slots
  rw [List.forall_mem_cons]
  simp only [DependentFormation.answers_iff]
  constructor
  · rintro ⟨h,all⟩
    refine ⟨h,fun i => ?_⟩
    have typed := all _ (List.mem_ofFn.mpr ⟨i.rev,rfl⟩)
    simp only [Fin.rev_rev] at typed
    exact typed.typing
  · rintro ⟨h,typed⟩
    refine ⟨h,?_⟩
    intro q mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨h,typed _⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.slots_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.replay_iff
