module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OccurrenceScope

/-!
# Both sides and the type use only available public addresses

Signature entries account for mentions in their own types and
transparent bodies. Equations can introduce further terms. Record
owners and the two literal owners have separate requirements. With
these conditions on the signature, every typed conversion respects
the same scope even when a let or an argument is substituted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open FamilyControls (Directory)
open _root_.Lean (DefinitionSafety)

namespace PrintedNames

structure Signature {N : Type} (d : Directory N) (past : List N)
    (t : Theory) (s : DefinitionSafety) : Prop where
  head : ∀ ⦃n ci⦄, t.visible.lookup n = some ci → constAllowed s ci →
    d.names n ∈ past ∧ Within d past ci.type
  delta : ∀ ⦃n ci v⦄, t.visible.lookup n = some ci → constAllowed s ci →
    ci.deltaValue? = some v → Within d past v
  extra : ∀ ⦃eq⦄, t.equations eq → eqAllowed s eq →
    Within d past eq.lhs ∧ Within d past eq.rhs ∧ Within d past eq.type
  numbers : t.visible.lookup natName = some natInductInfo → d.numbers ∈ past
  texts : t.revision = .v436 → (∃ ci, t.visible.lookup stringName = some ci ∧ constAllowed s ci) →
    d.texts ∈ past
  field : ∀ ⦃n U A np ni nn all ctor recFlag reflFlag risk⦄,
    t.allow Features.projections n = true →
    t.visible.lookup n = some (.inductInfo n U A np ni nn all [ctor] recFlag reflFlag risk) →
    (d.fields n).1 ∈ past

variable {N : Type} {d : Directory N} {past : List N} {t : Theory} {s : DefinitionSafety}
    {U : Nat} {Γ : List LocalDecl} {x y T : Expr}

theorem Within.pair (a : Within d past x) (b : Within d past y) :
    occurrences d x ++ occurrences d y ⊆ past :=
  List.append_subset.mpr ⟨a,b⟩

theorem Within.triple (a : Within d past x) (b : Within d past y) (c : Within d past T) :
    occurrences d x ++ (occurrences d y ++ occurrences d T) ⊆ past :=
  List.append_subset.mpr ⟨a,b.pair c⟩

theorem Within.product {A B : Expr} (fn : Within d past (.forallE A B)) :
    Within d past A ∧ Within d past B :=
  List.append_subset.mp fn

theorem Signature.terms (sig : Signature d past t s) (proof : Revision.Derives t U s Γ x y T)
    (ctx : Context d past Γ) :
    Within d past x ∧ Within d past y ∧ Within d past T := by
  induction proof with
  | bvar hit => exact ⟨List.nil_subset _,List.nil_subset _,ctx.type hit⟩
  | bvarZeta hit => exact ⟨List.nil_subset _,ctx.value hit⟩
  | symm _ ih =>
    obtain ⟨a,b,c⟩ := ih ctx
    exact ⟨b,a,c⟩
  | trans _ _ left right => exact ⟨(left ctx).1,(right ctx).2.1,(left ctx).2.2⟩
  | sortDF => exact ⟨List.nil_subset _,List.nil_subset _,List.nil_subset _⟩
  | constDF hit ok =>
    obtain ⟨name,ty⟩ := sig.head hit ok
    have head := List.cons_subset.mpr ⟨name,List.nil_subset _⟩
    exact ⟨head,head,ty.levels _⟩
  | appDF _ _ fn arg =>
    obtain ⟨f,g,ty⟩ := fn ctx
    obtain ⟨a,b,_⟩ := arg ctx
    exact ⟨f.pair a,g.pair b,ty.product.2.fill a 0⟩
  | lamDF _ _ dom body =>
    obtain ⟨a,b,_⟩ := dom ctx
    obtain ⟨left,right,ty⟩ := body (ctx.cdecl a)
    exact ⟨a.pair left,b.pair right,a.pair ty⟩
  | forallEDF _ _ dom body =>
    obtain ⟨a,b,_⟩ := dom ctx
    obtain ⟨left,right,_⟩ := body (ctx.cdecl a)
    exact ⟨a.pair left,b.pair right,List.nil_subset _⟩
  | defeqDF _ _ dom terms => exact ⟨(terms ctx).1,(terms ctx).2.1,(dom ctx).2.1⟩
  | beta _ _ body arg =>
    obtain ⟨a,_,dom⟩ := arg ctx
    obtain ⟨e,_,ty⟩ := body (ctx.cdecl dom)
    exact ⟨List.append_subset.mpr ⟨dom.pair e,a⟩,e.fill a 0,ty.fill a 0⟩
  | eta _ fn =>
    obtain ⟨f,_,ty⟩ := fn ctx
    exact ⟨List.append_subset.mpr ⟨ty.product.1,List.append_subset.mpr ⟨f.shift 1 0,List.nil_subset _⟩⟩,f,ty⟩
  | proofIrrel _ _ _ _ left right | unique _ _ _ _ left right _ =>
    exact ⟨(left ctx).1,(right ctx).1,(left ctx).2.2⟩
  | delta hit ok val =>
    obtain ⟨name,ty⟩ := sig.head hit ok
    exact ⟨List.cons_subset.mpr ⟨name,List.nil_subset _⟩,(sig.delta hit ok val).levels _,ty.levels _⟩
  | extra law ok =>
    obtain ⟨a,b,ty⟩ := sig.extra law ok
    exact ⟨a.levels _,b.levels _,ty.levels _⟩
  | letDF _ _ _ dom val body =>
    obtain ⟨a,b,_⟩ := dom ctx
    obtain ⟨v,w,_⟩ := val ctx
    obtain ⟨u,z,ty⟩ := body (ctx.ldecl a v)
    exact ⟨v.triple a u,w.triple b z,ty.fill v 0⟩
  | zeta _ _ val body =>
    obtain ⟨v,_,dom⟩ := val ctx
    obtain ⟨e,_,ty⟩ := body (ctx.ldecl dom v)
    exact ⟨v.triple dom e,e.fill v 0,ty.fill v 0⟩
  | natLitDF found _ ctor =>
    exact ⟨List.cons_subset.mpr ⟨sig.numbers found,List.nil_subset _⟩,(ctor ctx).2⟩
  | strLitDF rev found _ ctor =>
    exact ⟨List.cons_subset.mpr ⟨sig.texts rev found,List.nil_subset _⟩,(ctor ctx).2⟩
  | projDF enabled found _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ obj _ ty =>
    obtain ⟨left,right,_⟩ := obj ctx
    have owner := sig.field enabled found
    exact ⟨List.cons_subset.mpr ⟨owner,left⟩,List.cons_subset.mpr ⟨owner,right⟩,(ty ctx).1⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lhs rhs =>
    exact ⟨(lhs ctx).1,(rhs ctx).1,(lhs ctx).2.2⟩
  | structEta _ _ _ _ _ _ _ _ lhs rhs =>
    exact ⟨(lhs ctx).1,(rhs ctx).1,(lhs ctx).2.2⟩

end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
