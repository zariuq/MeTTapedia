module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerConversion

/-!
# Substitution and congruence for a service indexed by values

Compare two ways of using a pair request. The syntax-keyed service
inspects its outer constructor. Here the address is obtained by mapping
the first *projection* to a key, whether or not a pair is already exposed.
Nothing in the generic construction assumes decidability of conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ValueKeys

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIndexedFamilies
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation ScopedComputation NativeExamples
open SharedJudgmentFragment LedgerService
open Mettapedia.GSLT.Dynamics ContextualEffectHandlers IsolatedExecution

open Mettapedia.Logic.WorldModel SaturatedLedger
open Budget
open LedgerBudget LedgerPublication
open TypedLedgerMemory
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeLambdaConservativity
open ConvertedLedgerMemory
open LedgerVisibility
open LedgerReindexing Mettapedia.Algebra.FocusedAccess

abbrev Store (K : Type) := Bool × Multiset K

variable {m n k : ℕ} {K J : Type} [DecidableEq K] [DecidableEq J]
  (tag : Tower.Tm m → K)

def read (s : Store K) (x : Tower.Tm m) : Tower.Tm m :=
  if tag x.fst ∈ s.2 then x.fst else x.snd

def op : Worlds Tower.Head ServiceOp (Store K) ℕ m
  | .inl o, x, s, p => framed Slots.left id primitiveWorlds o x s p
  | .inr .add, x, s, p => [⟨p,x,(s.1,s.2 + {tag x}),[]⟩]
  | .inr .withdraw, x, s, p => [⟨p,x,(s.1,s.2.erase (tag x)),[]⟩]
  | .inr .read, x, s, p => [⟨p,read tag s x,s,[]⟩]

def backend : ImplementationStudy.Implementation Tower.Head ServiceOp (Store K) ℕ m where
  primitive := op tag
  handler
    | .inl o, x => (handler o x).focus Slots.left id
    | .inr .add, x => .read fun s => .write (s.1,s.2 + {tag x}) (.pure x)
    | .inr .withdraw, x => .read fun s => .write (s.1,s.2.erase (tag x)) (.pure x)
    | .inr .read, x => .read fun s => .pure (read tag s x)

theorem realizes : ImplementationStudy.Realizes (backend tag) := by
  intro o x s p
  cases o with
  | inl o =>
    change runWorldsAt ((handler o x).focus Slots.left id) s p =
      (primitiveWorlds o x s.1 p).map (WorldResult.frame Slots.left id s)
    rw [run_focus,handler_realizes]
    rfl
  | inr o => cases o <;> rfl

theorem preserves (Δ : Tower.Ctx m) :
    PrimitivePreserves common.rules serviceSignature Δ (op tag) := by
  intro o x s p w ok typed appears
  cases o with
  | inl o =>
    have orig := common_execution m .nativeResults (by simp [ImplementationStudy.specification]) Δ
    exact (show PrimitivePreserves common.rules NativeExamples.signature Δ primitiveWorlds
      from orig).frame Slots.left id o x s p w ⟨ok.input_formed,ok.output_formed⟩ typed appears
  | inr o =>
    cases o with
    | add | withdraw =>
      rw [List.mem_singleton.mp appears]
      exact typed
    | read =>
      rw [List.mem_singleton.mp appears]
      have arg : FormationSensitive.Typing common.rules Δ x (.sigma ground ground) := typed
      change FormationSensitive.Typing common.rules Δ (read tag s x) ground
      unfold read
      split
      · exact .fstElim arg
      exact .sndElim arg

theorem qualified :
    (ImplementationStudy.specification common.rules serviceSignature).Satisfies (backend tag) := by
  intro q _
  cases q with
  | exactWorlds => exact realizes tag
  | nativeResults => exact preserves tag

/-- Only ground terms of the chosen context are tested. -/
def Compatible (Δ : Tower.Ctx m) := ∀ x y,
  FormationSensitive.Typing common.rules Δ x ground →
  FormationSensitive.Typing common.rules Δ y ground → converts x y → tag x = tag y

theorem congruent (Δ : Tower.Ctx m) (good : Compatible tag Δ) :
    TypedSimulation.Primitives common.rules serviceSignature Δ Eq (op tag) (op tag) := by
  intro o x y s t p _ a b eq states
  subst t
  cases o with
  | inl o =>
    cases o with
    | markTrue | markFalse => exact .cons ⟨rfl,eq,rfl,rfl⟩ .nil
    | reflexivity => exact .cons ⟨rfl,Conv.mapCompatible Tm.refl (fun e => .congRefl e) eq,rfl,rfl⟩ .nil
  | inr o =>
    cases o with
    | add | withdraw =>
      refine .cons ⟨rfl,eq,rfl,?_⟩ .nil
      simp only [good _ _ a b eq]
    | read =>
      refine .cons ⟨rfl,?_,rfl,rfl⟩ .nil
      change converts (read tag s x) (read tag s y)
      have fg := Conv.mapCompatible Tm.fst (fun e => .congFst e) eq
      unfold read
      have u : FormationSensitive.Typing common.rules Δ x (.sigma ground ground) := a
      have v : FormationSensitive.Typing common.rules Δ y (.sigma ground ground) := b
      rw [good _ _ (.fstElim u) (.fstElim v) fg]
      split
      · exact fg
      exact Conv.mapCompatible Tm.snd (fun e => .congSnd e) eq

theorem programs (Δ : Tower.Ctx m) (good : Compatible tag Δ) :
    TypedSimulation.Programs common.rules serviceSignature Δ Eq (op tag) (op tag) :=
  TypedSimulation.lift _ _ _ _ _ _ (preserves tag Δ) (preserves tag Δ) (congruent tag Δ good)

/-- Exact equality of the resulting store is among the promised
    observations. A single insertion then tests compatibility. -/
theorem programs_iff (Δ : Tower.Ctx m) :
    TypedSimulation.Programs common.rules serviceSignature Δ Eq (op tag) (op tag) ↔
      Compatible tag Δ := by
  refine ⟨?_,programs tag Δ⟩
  intro all x y tx ty eq
  have good := (TypedSimulation.iff_programs _ _ _ _ _ _
    (preserves tag Δ) (preserves tag Δ)).mpr all
  have ok : OperationFormation common.rules serviceSignature (.inr .add) :=
    ((formation .add).includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations
  have result := good _ x y (false,0) (false,0) [] ok tx ty eq rfl
  rw [op,op,List.forall₂_cons] at result
  have same := result.1.2.2.2
  simpa using same

/-- A key translation acts on the stored addresses and leaves the
    native bit unchanged. -/
def act (f : K → J) (s : Store K) : Store J := (s.1,s.2.map f)

def Reflects (f : K → J) := ∀ x y, f (tag x) = f y → tag x = y

omit [DecidableEq K] [DecidableEq J] in
theorem Reflects.iff_mem {f : K → J} (h : Reflects tag f) (x : Tower.Tm m) (L : Multiset K) :
    f (tag x) ∈ L.map f ↔ tag x ∈ L := by
  constructor
  · intro yes
    obtain ⟨y,mem,eq⟩ := Multiset.mem_map.mp yes
    rwa [h x y eq.symm]
  exact Multiset.mem_map_of_mem f

theorem Reflects.erase {f : K → J} (h : Reflects tag f) (x : Tower.Tm m) (L : Multiset K) :
    (L.erase (tag x)).map f = (L.map f).erase (f (tag x)) := by
  by_cases mem : tag x ∈ L
  · obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem mem
    simp
  rw [Multiset.erase_of_notMem mem,Multiset.erase_of_notMem (mt (h.iff_mem _ _ _).mp mem)]

variable (next : Tower.Tm k → J) (τ : Sub Tower.Head m k) (f : K → J)

theorem commutes_iff :
    CommutesAt τ (act f) (op tag) (op next) ↔
      (∀ x, next (subst τ x) = f (tag x)) ∧ Reflects tag f := by
  constructor
  · intro same
    have natural (x : Tower.Tm m) : next (subst τ x) = f (tag x) := by
      simpa [op,act,reindexWorld] using same (.inr .add) x (false,0) []
    refine ⟨natural,?_⟩
    intro x a collision
    by_contra diff
    have miss : tag x ∉ ({a} : Multiset K) := by simpa using diff
    have out := same (.inr .withdraw) x (false,{a}) []
    simp [op,reindexWorld,act,natural,collision,Multiset.erase_singleton,
      Multiset.erase_of_notMem miss] at out
  rintro ⟨natural,h⟩ o x s p
  cases o with
  | inl o => cases o <;> rfl
  | inr o =>
    cases o with
    | add => simp [op,act,reindexWorld,natural]
    | withdraw => simp [op,act,reindexWorld,natural,h.erase tag]
    | read =>
      have keyEq : next (Tm.fst (subst τ x)) = f (tag x.fst) := natural x.fst
      by_cases yes : tag x.fst ∈ s.2 <;>
        simp [op,act,reindexWorld,read,keyEq,h.iff_mem tag,yes,subst]

theorem reindex_iff :
    (∀ (p : Code Tower.Head ServiceOp m) s path,
      p.worlds (op next) τ (act f s) path =
        (p.worlds (op tag) ids s path).map (reindexWorld τ (act f))) ↔
      (∀ x, next (subst τ x) = f (tag x)) ∧ Reflects tag f :=
  worlds_reindex_iff.trans (commutes_iff tag next τ f)

theorem identity_failure : ¬ Compatible id ctx.raw := by
  intro good
  exact ne_fst_pair older newer (good older LedgerVisibility.Controls.equivalentKey
    (.var 1) LedgerVisibility.Controls.key_ground (.symm _ _ (.rel _ _ (.betaSigmaFst _ _))))

theorem weakening :
    CommutesAt (renSub (wk : Ren m (m+1))) (act (rename wk)) (op id) (op id) := by
  rw [commutes_iff]
  constructor
  · intro x
    simp [subst_renSub]
  intro x y h
  exact rename_injective (r := wk) (Fin.succ_injective m) h

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ValueKeys
