module

public import Mettapedia.GSLT.Control.OperatorTemplates
public import Mettapedia.GSLT.LanguageDef.ScopedMatchingMaps

/-!
# Finite equality tests for operation interpretations

Apply a constructor to its distinct formal arguments. Commutation
with simultaneous substitution makes the value at this one open
term determine the operation at arbitrary operands.

The support bounds the labels with a nonidentity action and the
arities where an operation can have a defining expression. Above
that bound a supported label may still be renamed. Composition uses
the union of the two label supports and the larger arity bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment substitute substituteList_eq_map)
open OperatorTemplates (slots)
open LanguageDef (LanguageDefSymbolMap mapPattern mapPatternList_eq_map)

def genericApplication (c : String) (arity : Nat) :=
  Pattern.apply c ((List.range arity).map Pattern.bvar)

/-- Laws on the native structure shared by every signature.
They impose no bound on the number of constructors interpreted. -/
structure SyntaxAction (f : Pattern → Pattern) : Prop where
  substituteAt : ∀ σ : Assignment, ∀ x : Pattern,
    f (substitute σ x) = substitute (f ∘ σ) (f x)
  variableAt : ∀ x, f (.fvar x) = .fvar x
  indexAt : ∀ i, f (.bvar i) = .bvar i
  lambdaAt : ∀ h x, f (.lambda h x) = .lambda h (f x)
  groupAt : ∀ n hs x, f (.multiLambda n hs x) = .multiLambda n hs (f x)
  explicitAt : ∀ x y, f (.subst x y) = .subst (f x) (f y)
  collectionAt : ∀ k xs r, f (.collection k xs r) = .collection k (xs.map f) r

namespace SyntaxAction

variable {f g : Pattern → Pattern}

theorem identity : SyntaxAction id where
  substituteAt _ _ := rfl
  variableAt _ := rfl
  indexAt _ := rfl
  lambdaAt _ _ := rfl
  groupAt _ _ _ := rfl
  explicitAt _ _ := rfl
  collectionAt _ _ _ := by simp

theorem comp (a : SyntaxAction f) (b : SyntaxAction g) : SyntaxAction (g ∘ f) where
  substituteAt σ x := by rw [Function.comp_apply,a.substituteAt,b.substituteAt];rfl
  variableAt _ := by rw [Function.comp_apply,a.variableAt,b.variableAt]
  indexAt _ := by rw [Function.comp_apply,a.indexAt,b.indexAt]
  lambdaAt _ _ := by rw [Function.comp_apply,a.lambdaAt,b.lambdaAt];rfl
  groupAt _ _ _ := by rw [Function.comp_apply,a.groupAt,b.groupAt];rfl
  explicitAt _ _ := by rw [Function.comp_apply,a.explicitAt,b.explicitAt];rfl
  collectionAt _ _ _ := by rw [Function.comp_apply,a.collectionAt,b.collectionAt,List.map_map]

theorem symbolic (s : LanguageDefSymbolMap) : SyntaxAction (mapPattern s) where
  substituteAt σ x := LanguageDef.ScopedMatchingMaps.mapPattern_substitute _ x σ
  variableAt _ := rfl
  indexAt _ := rfl
  lambdaAt _ _ := rfl
  groupAt _ _ _ := rfl
  explicitAt _ _ := rfl
  collectionAt _ _ _ := by rw [mapPattern,mapPatternList_eq_map]

open OperatorTemplates in
theorem templates (rs : Action) : SyntaxAction (term rs) where
  substituteAt := substitution rs
  variableAt _ := rfl
  indexAt _ := rfl
  lambdaAt _ _ := rfl
  groupAt _ _ _ := rfl
  explicitAt _ _ := rfl
  collectionAt _ _ _ := by rw [term,args]

/-- Close every slot outside the context. Naturality and the variable
laws force the output to be invariant under that same closure. -/
theorem scopedAt (a : SyntaxAction f) {n : Nat} {x : Pattern} (yes : x.isWellScopedAt n) :
    (f x).isWellScopedAt n := by
  let close : Assignment := fun i => if i < n then .bvar i else .fvar ""
  have fixed : substitute close x = x :=
    (ContextSubstitution.substitute_congr_of_isWellScopedAt (second := Pattern.bvar)
      (fun i h => ite_eq_left h) yes).trans (ContextSubstitution.substitute_id x)
  have hits : ContextSubstitution.WellScopedAssignment (f x).looseBVarRange n (f ∘ close) := by
    intro i _
    simp only [Function.comp_apply,close]
    split
    · rename_i h; rw [a.indexAt]; exact decide_eq_true h
    · rw [a.variableAt];rfl
  have original : (f x).isWellScopedAt (f x).looseBVarRange :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le ..).mpr le_rfl
  have scopedImage := ContextSubstitution.substitute_wellScoped hits original
  rw [← a.substituteAt,fixed] at scopedImage
  exact scopedImage

theorem instantiate (c : String) (xs : List Pattern) :
    substitute (slots xs) (genericApplication c xs.length) = .apply c xs := by
  rw [genericApplication,substitute,substituteList_eq_map]
  apply congrArg (Pattern.apply c)
  apply List.ext_getElem (by simp)
  intro i _ ht
  simp [substitute,slots,List.getElem?_eq_getElem ht]

theorem determines (a : SyntaxAction f) (b : SyntaxAction g)
    (same : ∀ c n, f (genericApplication c n) = g (genericApplication c n)) :
    f = g := by
  funext p
  induction p using Pattern.inductionOn with
  | hbvar => rw [a.indexAt,b.indexAt]
  | hfvar => rw [a.variableAt,b.variableAt]
  | hlambda _ _ ih => rw [a.lambdaAt,b.lambdaAt,ih]
  | hmultiLambda _ _ _ ih => rw [a.groupAt,b.groupAt,ih]
  | hsubst _ _ left right => rw [a.explicitAt,b.explicitAt,left,right]
  | hcollection k xs r ih => rw [a.collectionAt,b.collectionAt,List.map_congr_left ih]
  | happly c xs ih =>
    have operands : f ∘ slots xs = g ∘ slots xs := by
      funext i
      simp only [Function.comp_apply,slots]
      cases atI : xs[i]? with
      | none => exact (a.indexAt _).trans (b.indexAt _).symm
      | some x => exact ih x (List.mem_of_getElem? atI)
    rw [← instantiate c xs,a.substituteAt,b.substituteAt,same,operands]

#print axioms scopedAt
#print axioms determines

end SyntaxAction

/-- Additional finite bounds for comparing actions on all raw terms. -/
structure OperationSupport (f : Pattern → Pattern) extends SyntaxAction f where
  symbols : List String
  bound : Nat
  rename : String → String
  fixed : ∀ c ∉ symbols, rename c = c
  defaultAt : ∀ c n, c ∉ symbols ∨ bound ≤ n →
    f (genericApplication c n) = genericApplication (rename c) n

namespace OperationSupport

variable {f g : Pattern → Pattern}

def identity : OperationSupport id where
  symbols := []
  bound := 0
  rename := id
  fixed _ _ := rfl
  defaultAt _ _ _ := rfl
  toSyntaxAction := .identity

def comp (a : OperationSupport f) (b : OperationSupport g) : OperationSupport (g ∘ f) where
  symbols := a.symbols ++ b.symbols
  bound := max a.bound b.bound
  rename := b.rename ∘ a.rename
  fixed c h := by
    rw [List.mem_append,not_or] at h
    rw [Function.comp_apply,a.fixed _ h.1,b.fixed _ h.2]
  defaultAt c n h := by
    have first : c ∉ a.symbols ∨ a.bound ≤ n :=
      h.imp (fun out seen => out (List.mem_append_left _ seen)) (fun le => (max_le_iff.mp le).1)
    have last : a.rename c ∉ b.symbols ∨ b.bound ≤ n := by
      rcases h with out | le
      · rw [List.mem_append,not_or] at out
        rw [a.fixed _ out.1]
        exact .inl out.2
      · exact .inr (max_le_iff.mp le).2
    rw [Function.comp_apply,Function.comp_apply,a.defaultAt _ _ first,b.defaultAt _ _ last]
  toSyntaxAction := a.toSyntaxAction.comp b.toSyntaxAction

def symbolic (s : LanguageDefSymbolMap) (keys : List String)
    (fixes : ∀ c ∉ keys, s.constructor c = c) : OperationSupport (mapPattern s) where
  symbols := keys
  bound := 0
  rename := s.constructor
  fixed := fixes
  defaultAt c n _ := by
    simp [genericApplication,mapPattern,mapPatternList_eq_map,List.map_map,Function.comp_def]
  toSyntaxAction := .symbolic s

section Templates
open OperatorTemplates

def height : Action → Nat
  | [] => 0
  | r :: rs => max (r.arity+1) (height rs)

theorem low {rs : Action} {r : Rule} (here : r ∈ rs) : r.arity < height rs := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    rw [height]
    rcases List.mem_cons.mp here with rfl | later
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
    · exact lt_of_lt_of_le (ih later) (le_max_right ..)

def templates (rs : Action) : OperationSupport (term rs) where
  symbols := rs.map Rule.symbol
  bound := height rs
  rename := id
  fixed _ _ := rfl
  defaultAt c n h := by
    have missing : lookup rs c n = none := by
      apply List.find?_eq_none.mpr
      intro r mem found
      obtain ⟨eq,arity⟩ := Bool.and_eq_true_iff.mp found
      exact h.elim (fun out => out (List.mem_map.mpr ⟨_,mem,beq_iff_eq.mp eq⟩))
        (fun le => (Nat.not_lt_of_ge le) (beq_iff_eq.mp arity ▸ low mem))
    simp [genericApplication,term,args,List.map_map,Function.comp_def,build,missing]
  toSyntaxAction := .templates rs

end Templates

def equal (a : OperationSupport f) (b : OperationSupport g) : Bool :=
  (a.symbols ++ b.symbols).all fun c =>
    (List.range (max a.bound b.bound + 1)).all fun n =>
      f (genericApplication c n) == g (genericApplication c n)

theorem equal_iff (a : OperationSupport f) (b : OperationSupport g) : equal a b ↔ f = g := by
  constructor
  · intro test
    apply SyntaxAction.determines a.toSyntaxAction b.toSyntaxAction
    intro c n
    by_cases inside : c ∈ a.symbols ++ b.symbols
    · have read (j : Nat) (hj : j ≤ max a.bound b.bound) :
          f (genericApplication c j) = g (genericApplication c j) :=
        beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp test _ inside)
          j (List.mem_range.mpr (Nat.lt_succ_of_le hj)))
      rcases le_or_gt n (max a.bound b.bound) with le | lt
      · exact read n le
      · have first := read (max a.bound b.bound) le_rfl
        rw [a.defaultAt _ _ (.inr (le_max_left ..)),b.defaultAt _ _ (.inr (le_max_right ..))] at first
        rw [a.defaultAt _ _ (.inr (le_trans (le_max_left ..) lt.le)),
          b.defaultAt _ _ (.inr (le_trans (le_max_right ..) lt.le)),(Pattern.apply.inj first).1]
    · rw [List.mem_append,not_or] at inside
      rw [a.defaultAt _ _ (.inl inside.1),b.defaultAt _ _ (.inl inside.2),
        a.fixed _ inside.1,b.fixed _ inside.2]
  · rintro rfl
    simp [equal]

#print axioms equal_iff

end OperationSupport
end Mettapedia.GSLT.Control
