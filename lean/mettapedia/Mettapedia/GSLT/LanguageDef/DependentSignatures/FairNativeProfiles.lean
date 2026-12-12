module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.FairReceiptSearch
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.FairReceiptSearch
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Mathlib.Data.Finset.Defs
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundReachability
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.ReceiptCodecs
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec
/-! # Fair receipt sources for the authored native indexed examples

The ambient root-code grammar is explicit for each profile. Nat/Vec uses
a selected iota row with its scoped arguments. The tree profiles extend
their independently defined List or Vector roots with named declarations.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.FairNativeProfiles

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.OSLF.Binding.WireCodec
open ReceiptCodecs

abbrev heads := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec.WithScalars.towerHeadCodec
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec.binaryScalars

abbrev term (n : Nat) := throughPattern (PatternCodec.WithScalars.tmCodec PatternCodec.binaryScalars heads n)

def emptyCode : Codec Empty := ⟨Empty.elim,fun _ => none,fun e => nomatch e⟩
def name := throughPattern PatternCodec.binaryScalars.declaration

/-- Inherited, named unfolding, and declared reductions remain distinguishable. -/
def withDeclarations {B P : Nat → Type} (base : ∀ n, Codec (B n)) (declared : ∀ n, Codec (P n)) (n : Nat) :
    Codec (DeclarationConversionCode.RootCode B P n) where
  put
    | .inherited c => .pair (.atom 0) ((base n).put c)
    | .delta k => .pair (.atom 1) (name.put k)
    | .declared c => .pair (.atom 2) ((declared n).put c)
  get
    | .pair (.atom 0) d => ((base n).get d).map .inherited
    | .pair (.atom 1) d => (name.get d).map .delta
    | .pair (.atom 2) d => ((declared n).get d).map .declared
    | _ => none
  get_put c := by cases c <;> simp [Codec.get_put]

def tableCode (n : Nat) : Codec (SchemaTableConversionCode.Code Tower.Head n) :=
  (Codec.prod Codec.nat (Codec.list (term n))).mapped (fun c => (c.row,c.arguments))
    (fun (i,args) => some ⟨i,args⟩) (fun _ => rfl)

def vectorRoots := withDeclarations (fun _ => emptyCode) tableCode

def natVec : Symbols Tower.Head NativeNaturalVectorFamilies.Programs.decoder.Code := symbolsOf heads vectorRoots

def vectorTree : Symbols Tower.Head PositiveInductiveVectorTreeGuest.ResultFold.checkingDecoder.Code :=
  symbolsOf heads (withDeclarations vectorRoots (fun _ => emptyCode))

def indexedPut {n : Nat} : NativeIndexedFamilies.Intrinsic.IotaEvidenceCode n → Nat × List (Tower.Tm n)
  | .nil a m z s => (0,[a,m,z,s])
  | .cons a m z s h t => (1,[a,m,z,s,h,t])
  | .identity a p m r => (2,[a,p,m,r])

def indexedGet {n : Nat} : Nat × List (Tower.Tm n) → Option (NativeIndexedFamilies.Intrinsic.IotaEvidenceCode n)
  | (0,[a,m,z,s]) => some (.nil a m z s)
  | (1,[a,m,z,s,h,t]) => some (.cons a m z s h t)
  | (2,[a,p,m,r]) => some (.identity a p m r)
  | _ => none

def indexedCode (n : Nat) : Codec (NativeIndexedFamilies.Intrinsic.IotaEvidenceCode n) :=
  (Codec.prod Codec.nat (Codec.list (term n))).mapped indexedPut indexedGet (fun c => by cases c <;> rfl)

def relatorCode (n : Nat) : Codec (NativeRelatorRootConversionCode.Code n) where
  put
    | .indexed c => .pair (.atom 0) ((indexedCode n).put c)
    | .relNil s t r m z f => .pair (.atom 1) ((Codec.list (term n)).put [s,t,r,m,z,f])
    | .relCons s t r m z f sh th st tt he te => .pair (.atom 2) ((Codec.list (term n)).put [s,t,r,m,z,f,sh,th,st,tt,he,te])
  get
    | .pair (.atom 0) d => ((indexedCode n).get d).map .indexed
    | .pair (.atom 1) d => do
      let [s,t,r,m,z,f] ← (Codec.list (term n)).get d | none
      return .relNil s t r m z f
    | .pair (.atom 2) d => do
      let [s,t,r,m,z,f,sh,th,st,tt,he,te] ← (Codec.list (term n)).get d | none
      return .relCons s t r m z f sh th st tt he te
    | _ => none
  get_put c := by cases c <;> simp [Codec.get_put]

def searchTree : Symbols Tower.Head PositiveInductiveSearchTreeGuest.inventoryDecoder.Code :=
  symbolsOf heads (withDeclarations relatorCode (fun _ => emptyCode))

namespace NatVec
open NativeNaturalVectorFamilies
open CorpusSteps.Append (inventory)

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

abbrev objects {n : Nat} (Γ : Tower.Ctx n) (A : Tower.Tm n) :=
  fiber Programs.rules {e | e ∈ ([] : List (Schema Tower.Head))} {p | p ∈ inventory} Γ A

/-- Unseeded search for the full four-row authored inventory. Every positive
query at any formed display and context eventually becomes a permanent hit. -/
theorem full_inventory {n : Nat} (Γ : Tower.Ctx n) (A : Tower.Tm n) (formed : Formed Programs.rules Γ A)
    (x y : (objects Γ A).Term) :
    (objects Γ A).MultiStep x y ↔ ∃ k, ∀ j, k ≤ j →
      y.val ∈ FairReceiptSearch.endpoints Programs.decoder natVec [] inventory Γ A (fun _ => []) j x.val :=
  FairReceiptSearch.eventual_iff Programs.decoder natVec [] inventory Γ A formed
    (fun _ h => by cases h) CorpusSteps.Append.inventory_qualified (fun _ => []) x y

abbrev move := Receipts.Move Programs.decoder [] inventory (.nil : Tower.Ctx 0)
abbrev codec := moveCodec Programs.decoder natVec [] inventory (.nil : Tower.Ctx 0)

def proposed : Option move := do
  let c ← Hosting.propose Programs.decoder inventory (Γ := .nil) natTm Programs.choices 48 ⟨0,by decide +kernel⟩
    (fun _ => zeroTm)
  return Hosting.rootMove Programs.decoder c

/-- One optional useful candidate is tried at the first tick. The same
unseeded numbered-word lane is also run at that tick and every later tick. -/
def early := FairReceiptSearch.endpoints Programs.decoder natVec [] inventory .nil natTm
  (fun k => if k = 0 then proposed.toList else []) 0 (Programs.add zeroTm zeroTm)

theorem early_finds_addZero : zeroTm ∈ early := by decide +kernel

/-- Check a serialized candidate against the actual Nat/Vec scope and endpoint semantics. -/
def replay (word : List Binary.Alphabet) := (Binary.decodeWith codec word).bind (Receipts.Move.endpoints Programs.decoder natTm)

theorem supplied_readback (c : move) : replay (Binary.encodeWith codec c) = c.endpoints Programs.decoder natTm := by
  rw [replay,Binary.decodeWith_encodeWith,Option.bind_some]

private theorem include_rewrite {n : Nat} {P Q : List (Schema Tower.Head)} (sub : P ⊆ Q)
    (Γ : Tower.Ctx n) (a x y : Tower.Tm n) :
    (modulo Programs.rules {r | r ∈ ([] : List (Schema Tower.Head))} {r | r ∈ P} Γ a).Step x y →
    (modulo Programs.rules {r | r ∈ ([] : List (Schema Tower.Head))} {r | r ∈ Q} Γ a).Step x y := by
  rintro ⟨u,v,first,⟨r,hr,σ,typed,l,h,disp⟩,last⟩
  exact ⟨u,v,first,⟨r,sub hr,σ,typed,l,h,disp⟩,last⟩

/-- The actual AppendCons step eventually occurs even when no proposals are added. -/
theorem unseeded_append : ∃ k, ∀ j, k ≤ j → HostedAppend.finish ∈
    FairReceiptSearch.endpoints Programs.decoder natVec [] inventory .nil HostedAppend.type (fun _ => []) j HostedAppend.start := by
  have incl : HostedAppend.rows ⊆ inventory := by
    intro r h
    obtain rfl : r = CorpusSteps.Append.cons := List.mem_singleton.mp h
    exact List.Mem.tail _ (.tail _ (.tail _ (.head _)))
  exact FairReceiptSearch.step_eventual Programs.decoder natVec [] inventory .nil HostedAppend.type .nil
    HostedAppend.start HostedAppend.finish (include_rewrite incl _ _ _ _ HostedAppend.source_move)

theorem extra_symbol_refused (c : move) : replay (Binary.encodeWith codec c ++ [0]) = none := by
  rw [replay,Binary.decodeWith_trailing_refused _ _ _ rfl,Option.bind_none]

theorem loose_index_refused :
    (natVec.term 0).get ((natVec.term 1).put (.var 0)) = none := by decide +kernel

end NatVec

namespace SearchTree
open PositiveInductiveSearchTreeGuest PositiveInductiveSearchTreeElaboration.Branch
local instance : DecidableRel inventoryRules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred inventoryRules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (inventoryRules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel inventoryRules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel inventoryRules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

private theorem row_qualified : CorpusSteps.SearchTree.foldBranch.Qualified inventoryRules :=
  CorpusSteps.SearchTree.qualified

theorem all_branch_paths {n : Nat} (Γ : Tower.Ctx n) (A : Tower.Tm n) (formed : Formed inventoryRules Γ A)
    (x y : (fiber inventoryRules {r | r ∈ ([] : List (Schema Tower.Head))}
      {r | r ∈ [CorpusSteps.SearchTree.foldBranch]} Γ A).Term) :
    (fiber inventoryRules {r | r ∈ ([] : List (Schema Tower.Head))} {r | r ∈ [CorpusSteps.SearchTree.foldBranch]} Γ A).MultiStep x y ↔
      ∃ k, ∀ j, k ≤ j → y.val ∈ FairReceiptSearch.endpoints (R := inventoryRules) inventoryDecoder searchTree [] [CorpusSteps.SearchTree.foldBranch]
        Γ A (fun _ => []) j x.val :=
  FairReceiptSearch.eventual_iff (R := inventoryRules) inventoryDecoder searchTree [] [CorpusSteps.SearchTree.foldBranch] Γ A formed
    (fun _ h => by cases h) (fun r h => List.mem_singleton.mp h ▸ row_qualified) (fun _ => []) x y

/-- The actual constant-result fold is found at its converted caller display. -/
theorem unseeded_branch : ∃ k, ∀ j, k ≤ j →
    subst assignment CorpusSteps.SearchTree.foldBranch.right ∈
      FairReceiptSearch.endpoints (R := inventoryRules) inventoryDecoder searchTree [] [CorpusSteps.SearchTree.foldBranch] context (.var 3) (fun _ => []) j
        (subst assignment CorpusSteps.SearchTree.foldBranch.left) :=
  FairReceiptSearch.singleton_eventual (R := inventoryRules) inventoryDecoder searchTree context (.var 3) CorpusSteps.SearchTree.foldBranch
    result_endpoints.1.context _ _ CorpusSteps.SearchTree.branch_instance
end SearchTree

namespace VectorTree
open PositiveInductiveVectorTreeGuest ResultFold
local instance : DecidableRel checkingRules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred checkingRules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (checkingRules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel checkingRules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel checkingRules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

private theorem row_qualified : CorpusSteps.VectorTree.foldBranch.Qualified checkingRules :=
  ⟨CorpusSteps.VectorTree.qualified.left.monoSignature prior_extends,
    CorpusSteps.VectorTree.qualified.right.monoSignature prior_extends,.refl _⟩

theorem all_branch_paths {n : Nat} (Γ : Tower.Ctx n) (A : Tower.Tm n) (formed : Formed checkingRules Γ A)
    (x y : (fiber checkingRules {r | r ∈ ([] : List (Schema Tower.Head))}
      {r | r ∈ [CorpusSteps.VectorTree.foldBranch]} Γ A).Term) :
    (fiber checkingRules {r | r ∈ ([] : List (Schema Tower.Head))} {r | r ∈ [CorpusSteps.VectorTree.foldBranch]} Γ A).MultiStep x y ↔
      ∃ k, ∀ j, k ≤ j → y.val ∈ FairReceiptSearch.endpoints (R := checkingRules) checkingDecoder vectorTree [] [CorpusSteps.VectorTree.foldBranch]
        Γ A (fun _ => []) j x.val :=
  FairReceiptSearch.eventual_iff (R := checkingRules) checkingDecoder vectorTree [] [CorpusSteps.VectorTree.foldBranch] Γ A formed
    (fun _ h => by cases h) (fun r h => List.mem_singleton.mp h ▸ row_qualified) (fun _ => []) x y

/-- The actual constant-result fold is found at its converted caller display. -/
theorem unseeded_branch : ∃ k, ∀ j, k ≤ j →
    subst assignment CorpusSteps.VectorTree.foldBranch.right ∈
      FairReceiptSearch.endpoints (R := checkingRules) checkingDecoder vectorTree [] [CorpusSteps.VectorTree.foldBranch] context (.var 4) (fun _ => []) j
        (subst assignment CorpusSteps.VectorTree.foldBranch.left) :=
  FairReceiptSearch.singleton_eventual (R := checkingRules) checkingDecoder vectorTree context (.var 4) CorpusSteps.VectorTree.foldBranch
    result_endpoints.1.context _ _ CorpusSteps.VectorTree.branch_instance
end VectorTree

end Mettapedia.GSLT.LanguageDef.DependentSignatures.FairNativeProfiles
