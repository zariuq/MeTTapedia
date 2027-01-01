module

public import Mettapedia.GSLT.Compilation.Correctness.CaptureComparison

/-!
# Admitting implicit weakening at all result positions

This check uses the stored pattern, the typed input and output slots
and the actual body dependencies. It can accept a constant body under
a permutation that would change a body referring to a parameter.
The depth table may include premise sites or only the left pattern.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CaptureComparison

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep OccurrenceDependencies
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots
open ScopedPatterns TypedTemplate ScopedPremiseCorrespondence

variable {l : LanguageDef.Source} {f : FreeTypeContext} {A Γ Δ : List TypeExpr} {s : TypeExpr}
    {bs : Bindings} {r : RewriteRule} {b : RuleBindingSpec} {sites : Pattern}
    {x : String} {path : List ℕ} {kind : Option CollType}
    {origins : String → List TypeExpr}

def allows (l : LanguageDef.Source) (f : FreeTypeContext) (A Δ : List TypeExpr)
    (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings) (sites : Pattern)
    (x : String) (path : List ℕ) (Γ : List TypeExpr) (s : TypeExpr) (kind : Option CollType) : Bool :=
  (TypedTemplate.Check.read l f A Δ r b bs x path Γ s kind).any fun c =>
    (disagreement sites c x).isNone

theorem allows_iff :
    allows l f A Δ r b bs sites x path Γ s kind ↔
      ∃ c : Cell l f A Γ s, TypedTemplate.Check.read l f A Δ r b bs x path Γ s kind = some c ∧
        applyBindingsScoped sites bs Γ.length (.fvar x) = c.output.val := by
  rw [allows,Option.any_eq_true]
  apply exists_congr
  intro c
  apply and_congr_right
  intro checked
  rw [Option.isNone_iff_eq_none,variable_iff sites c
    ((TypedTemplate.Check.read_iff c).mp checked).2.1.found]

/-- At a sequence slot, equality of all the inserted elements and
elimination of the remainder are both necessary. -/
theorem allows_tail {k : CollType} :
    allows l f A Δ r b bs sites x path Γ s (some k) ↔
      ∃ (c : Cell l f A Γ s) (xs : List Pattern),
        TypedTemplate.Check.read l f A Δ r b bs x path Γ s (some k) = some c ∧
        c.output.val = .collection k xs none ∧ restSplice sites bs Γ.length k (some x) = (xs,none) := by
  rw [allows,Option.any_eq_true]
  constructor
  · rintro ⟨c,read,ok⟩
    obtain ⟨_,origin,_,_,ready⟩ := (TypedTemplate.Check.read_iff c).mp read
    obtain ⟨t,_,xs,shape⟩ := ready k rfl
    exact ⟨c,_,read,shape,(remainder_iff sites c origin.found shape).mp
      (Option.isNone_iff_eq_none.mp ok)⟩
  · rintro ⟨c,xs,read,shape,actual⟩
    have origin := ((TypedTemplate.Check.read_iff c).mp read).2.1
    exact ⟨c,read,Option.isNone_iff_eq_none.mpr ((remainder_iff sites c origin.found shape).mpr actual)⟩

def Safe (l : LanguageDef.Source) (f : FreeTypeContext) (A : List TypeExpr)
    (origins : String → List TypeExpr) (r : RewriteRule) (b : RuleBindingSpec)
    (bs : Bindings) (sites : Pattern) : Test :=
  fun x path Γ s kind => allows l f A (origins x) r b bs sites x path Γ s kind

theorem implicit_result (decl : r.bindings = some b)
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext) (Safe l f A origins r b bs sites)
      [] [] r.right s) :
    OpenPatternWellSorted l f A s (applyBindingsScoped sites bs 0 r.right) ∧
    ruleReduct? r bs .schematic = some (applyBindingsScoped sites bs 0 r.right) ∧
    emit (RequestInputs.result .schematic r) bs = some (applyBindingsScoped sites bs 0 r.right) := by
  have full : Covers l (FreeTypeContext.ofList r.typeContext)
      (Supplies l f A (together (implicitReader sites bs) A.length (bodies r b bs A)
        (resultArgs r b bs))) [] [] r.right s := by
    refine ok.map ?_
    intro name pos locals sort k accepted
    obtain ⟨c,read,equal⟩ := allows_iff.mp accepted
    obtain ⟨_,origin,args,room,shape⟩ := (TypedTemplate.Check.read_iff c).mp read
    exact paired (origin.result decl args room) shape
      (agrees sites origin.found ((variable_iff sites c origin.found).mpr equal) pos)
  have stated : Covers l (FreeTypeContext.ofList r.typeContext) (Declared l f A r b bs) [] [] r.right s := by
    refine ok.map ?_
    intro name pos locals sort k accepted
    obtain ⟨c,read,_⟩ := allows_iff.mp accepted
    exact ⟨c,((TypedTemplate.Check.read_iff c).mp read).2⟩
  obtain ⟨v,direct,step,compiled⟩ := declared_result decl typed canon stated
  obtain ⟨w,instanceOf⟩ := realize typed canon full
  have common : some v.val = some w.val := direct.symm.trans (instanceOf false)
  have raw : some (applyBindingsScoped sites bs 0 r.right) = some w.val :=
    (evaluate sites bs [] 0 r.right).symm.trans (instanceOf true)
  rw [Option.some.inj (raw.trans common.symm)]
  exact ⟨v.property,step,compiled⟩

/-- The legacy rule applier is the special case that consults the left
pattern alone. This is a semantic test for its use on a given binding. -/
theorem rule_application (decl : r.bindings = some b)
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext) (Safe l f A origins r b bs r.left)
      [] [] r.right s) :
    ruleReduct? r bs .schematic = some (applyRuleBindings r bs) :=
  (implicit_result decl typed canon ok).2.1

end Mettapedia.GSLT.Compilation.Correctness.CaptureComparison
