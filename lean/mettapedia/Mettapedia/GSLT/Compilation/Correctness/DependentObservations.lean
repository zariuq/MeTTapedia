module

public import Mettapedia.GSLT.Compilation.Correctness.DependentRecords

/-!
# Reading a dependent answer modulo checked conversion

A replayed judgment retains its original argument terms. A caller
may ask for convertible terms, for example the value of an application
of a supplied section. Both tuples must form substitutions, and each
displayed term must check at the corresponding original type. Every
change of term has an independently checked conversion derivation.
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

open StructuralConversionCode (Code)
open FormationSensitive (ContextFormation Judgment)
open DependentFormation (formation)

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y

variable (e : Entry) (Δ : Context m) (Γ : Context n) (σ τ : Assignment m n)

def boundaries : List Check :=
  slots Δ Γ σ ++ slots Δ Γ τ ++
    List.ofFn fun i : Fin m => .field Γ (τ i) (subst σ (Δ.lookup i))

structure Agreement : Prop where
  context : ContextFormation (rules e) Γ
  original : FormationSensitive.CtxMor (rules e) Δ Γ σ
  displayed : FormationSensitive.CtxMor (rules e) Δ Γ τ
  typed : ∀ i, Judgment (rules e) Γ (τ i) (subst σ (Δ.lookup i))
  terms : ∀ i, Conv (rules e).headEq (σ i) (τ i) (rules e).computation

structure Conversion where
  formation : Receipts (boundaries Δ Γ σ τ)
  terms : Fin m → Code Tower.Head decoder.Code n

def verifyConversion (certificate : Conversion Δ Γ σ τ) : Bool :=
  replay e _ certificate.formation &&
    (List.finRange m).all fun i =>
      (certificate.terms i).check Tower.rules.headEq decoder.decode (σ i) (τ i)

theorem boundaries_iff : Valid e (boundaries Δ Γ σ τ) ↔
    (ContextFormation (rules e) Γ ∧ FormationSensitive.CtxMor (rules e) Δ Γ σ) ∧
    (ContextFormation (rules e) Γ ∧ FormationSensitive.CtxMor (rules e) Δ Γ τ) ∧
    ∀ i, Judgment (rules e) Γ (τ i) (subst σ (Δ.lookup i)) := by
  have append (a b : List Check) : Valid e (a ++ b) ↔ Valid e a ∧ Valid e b := by
    simp only [Valid,List.mem_append,or_imp,forall_and]
  rw [boundaries,append,append,slots_iff,slots_iff,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h i
    exact (formation _ _).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h q m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact (formation _ _).mpr (h i)

theorem conversion_iff :
    (∃ h, verifyConversion e Δ Γ σ τ h) ↔ Agreement e Δ Γ σ τ := by
  constructor
  · rintro ⟨h,ok⟩
    obtain ⟨typed,compared⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨⟨ctx,left⟩,⟨_,right⟩,fields⟩ :=
      (boundaries_iff e Δ Γ σ τ).mp ((replay_iff _ _).mp ⟨_,typed⟩)
    exact ⟨ctx,left,right,fields,fun i =>
      StructuralConversionCode.Code.check_sound (headEq := Tower.rules.headEq) decoder
        (List.all_eq_true.mp compared i (List.mem_finRange _))⟩
  · intro h
    obtain ⟨proof,ok⟩ := (replay_iff e _).mpr ((boundaries_iff _ _ _ _ _).mpr
      ⟨⟨h.context,h.original⟩,⟨h.context,h.displayed⟩,h.typed⟩)
    have witness := fun i =>
      (StructuralConversionCode.Code.conversion_iff_checked (headEq := Tower.rules.headEq) decoder).mp
        (h.terms i)
    choose codes valid using witness
    exact ⟨⟨proof,codes⟩,Bool.and_eq_true_iff.mpr ⟨ok,List.all_eq_true.mpr (fun i _ => valid i)⟩⟩

def proposeConversion (fuel : Nat) : Option (Conversion Δ Γ σ τ) := do
  let receipt ← propose e fuel (boundaries Δ Γ σ τ)
  let compare := fun i => StructuralConversionSearch.compare decoder (fun _ => none)
    (headEq := Tower.rules.headEq) fuel (σ i) (τ i)
  if available : ∀ i : Fin m, (compare i).isSome then
    let proof : Conversion Δ Γ σ τ := ⟨receipt,fun i => (compare i).get (available i)⟩
    if verifyConversion e Δ Γ σ τ proof then some proof else none
  else none

theorem proposal {fuel : Nat} {h} (ok : proposeConversion e Δ Γ σ τ fuel = some h) :
    Agreement e Δ Γ σ τ := by
  apply (conversion_iff _ _ _ _ _).mp
  unfold proposeConversion at ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  rename_i checked
  exact ⟨_,checked⟩

variable (L : Language) (q : Request L.judgments)

def displays (args : List (Term q.depth)) : Prop :=
  Formed L ∧ Derives L q ∧ ∃ values, args = forward values ∧
    Agreement L.entry (L.judgments.get q.goal.index).telescope q.context q.goal.values values

theorem display_iff (args : List (Term q.depth)) :
    displays L q args ↔
    ∃ declarationProof log values conversion,
      accept L q declarationProof log ∧
      vector (L.judgments.get q.goal.index).count args = some values ∧
      verifyConversion L.entry (L.judgments.get q.goal.index).telescope
        q.context q.goal.values values conversion := by
  simp only [displays,vector_iff,exists_and_left,exists_and_right,conversion_iff,accept_iff,and_assoc]

/-- A mode can expose any declared positions, in any order. -/
def project (values : Assignment m n) (positions : List (Fin m)) :=
  positions.map fun i => values i.rev

theorem tuple_iff (left right : Assignment m n) (inputs outputs : List (Fin m))
    (cover : ∀ i, i ∈ inputs ++ outputs) :
    project left inputs = project right inputs ∧ project left outputs = project right outputs ↔
      left = right := by
  constructor
  · rintro ⟨i,o⟩
    have same : project left (inputs ++ outputs) = project right (inputs ++ outputs) := by
      unfold project at *
      rw [List.map_append,List.map_append,i,o]
    funext j
    simpa only [Fin.rev_rev] using List.map_inj_left.mp same j.rev (cover j.rev)
  · rintro rfl
    exact ⟨rfl,rfl⟩

/-- Clients that collectively expose all positions observe the same
displayed answers. Choosing which fields are inputs does not alter
the proof or move a field in the dependent telescope. -/
theorem mode_iff
    (args : Assignment (L.judgments.get q.goal.index).count q.depth)
    (inputs outputs : List (Fin (L.judgments.get q.goal.index).count))
    (cover : ∀ i, i ∈ inputs ++ outputs) :
    (∃ shown, (project shown inputs = project args inputs ∧
        project shown outputs = project args outputs) ∧ displays L q (forward shown)) ↔
      displays L q (forward args) := by
  simp only [tuple_iff _ _ _ _ cover]
  constructor
  · rintro ⟨_,rfl,h⟩
    exact h
  · exact fun h => ⟨_,rfl,h⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.display_iff
