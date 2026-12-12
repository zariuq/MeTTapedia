module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparableFiringFrame
public import Mettapedia.Languages.MeTTa.HE.AtomComparison
public import Mathlib.Data.List.Forall2

/-! # The existing HE literal atom observer on a partial class dictionary
The worklist walks two encoded atom trees and compares variable names
literally. No law about a native grounded callback is inferred from its name. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralComparisonAlignment
open Mettapedia.Logic.LP VariantMatching PartialTermComparison
variable {σ : LPSignature.{0,0,0,0}} {K : Type} [DecidableEq K] [DecidableEq σ.vars]

def leafEq {L : Type} (key : L → Option K) (a b : L) : Bool :=
  (key a).isSome && decide (key a = key b)

theorem leaf_exact {L : Type} (key : L → Option K) (a b : L) :
    leafEq key a b = true ↔ ∃ k, key a = some k ∧ key b = some k := by
  cases h : key a <;> cases j : key b <;> simp [leafEq,h,j,eq_comm]

abbrev Align (key : σ.constants → Option K) :=
  Alignment (σ := σ) (leafEq key) (fun a b => decide (a = b))

theorem aligned {key : σ.constants → Option K} {as bs pairs}
    (h : Align (σ := σ) key as bs pairs) : List.Forall₂ (Rel key) as bs := by
  induction h with
  | empty => exact .nil
  | names same _ ih =>
    obtain rfl := of_decide_eq_true same
    exact .cons (.var _) ih
  | constant hit _ ih =>
    obtain ⟨_,l,r⟩ := (leaf_exact ..).mp hit
    exact .cons (.const l r) ih
  | @application f a b rest tail pairs _ ih =>
    have children : List.Forall₂ (Rel key) (finToList a) (finToList b) := by
      simpa [List.take_append] using List.forall₂_take (σ.functionArity f) ih
    have tails : List.Forall₂ (Rel key) rest tail := by
      simpa [List.drop_append] using List.forall₂_drop (σ.functionArity f) ih
    apply List.Forall₂.cons _ tails
    apply Rel.app; intro i
    have at_ := children.get (i := i.val) (by simp) (by simp)
    simpa [finToList,List.get_eq_getElem] using at_

private theorem prepend {key : σ.constants → Option K} {a b : Term σ} (h : Rel key a b) :
    ∀ {xs ys pairs}, Align (σ := σ) key xs ys pairs → ∃ ps, Align key (a::xs) (b::ys) ps := by
  induction h with
  | var x => intro xs ys pairs tail; exact ⟨_,.names (decide_eq_true rfl) tail⟩
  | const l r =>
    intro xs ys pairs tail
    exact ⟨_,.constant ((leaf_exact ..).mpr ⟨_,l,r⟩) tail⟩
  | @app f a b _ ih =>
    intro xs ys pairs tail
    have walk : ∀ is : List (Fin (σ.functionArity f)), ∃ ps, Align key (is.map a ++ xs) (is.map b ++ ys) ps := by
      intro is; induction is with
      | nil => exact ⟨_,tail⟩
      | cons i _ rec => obtain ⟨_,h⟩ := rec; exact ih i h
    obtain ⟨ps,h⟩ := walk (List.finRange _)
    exact ⟨ps,.application h⟩

theorem batch_exact {key : σ.constants → Option K} {as bs : List (Term σ)} :
    (∃ ps, Align key as bs ps) ↔ List.Forall₂ (Rel key) as bs := by
  refine ⟨fun ⟨_,h⟩ => aligned h,?_⟩
  intro h; induction h with
  | nil => exact ⟨[],.empty⟩
  | cons h _ ih => obtain ⟨_,tail⟩ := ih; exact prepend h tail

open Mettapedia.Languages.MeTTa.HE.AtomComparison (literal compareLeaf)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.UnifyAtoms (encode Leaf)
abbrev atomSig := Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.UnifyAtoms.sig

def atomKey (k : GroundedValue → Option K) : Leaf → Option (String ⊕ K)
  | .sym n => some (.inl n)
  | .gnd g => (k g).map Sum.inr

private theorem lifted (k : GroundedValue → Option K) :
    compareLeaf (leafEq k) = leafEq (atomKey k) := by
  funext a b
  cases a with
  | sym x => cases b with
    | sym y => apply Bool.eq_iff_iff.mpr; simp [compareLeaf,leafEq,atomKey]
    | gnd y => cases h : k y <;> simp [compareLeaf,leafEq,atomKey,h]
  | gnd x => cases b with
    | sym y => cases h : k x <;> simp [compareLeaf,leafEq,atomKey,h]
    | gnd y => cases h : k x <;> cases j : k y <;> simp [compareLeaf,leafEq,atomKey,h,j]

theorem literal_exact (key : GroundedValue → Option K) (a b : Mettapedia.Languages.MeTTa.OSLFCore.Atom) :
    literal (leafEq key) a b = true ↔ Rel (σ := atomSig) (atomKey key) (encode a) (encode b) := by
  rw [Mettapedia.Languages.MeTTa.HE.AtomComparison.literal_exact,lifted]
  have names : (fun a b : String => a == b) = (fun a b => decide (a = b)) := by
    funext a b; apply Bool.eq_iff_iff.mpr; simp
  rw [names,batch_exact]; simp

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralComparisonAlignment
