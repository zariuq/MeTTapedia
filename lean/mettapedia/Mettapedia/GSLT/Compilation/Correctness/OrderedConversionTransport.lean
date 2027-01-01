module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionImages

/-!
# Replay of an interpreted typed conversion receipt

The two local type readers and conversion readers are independent.
A successful pair of checks gives two emitted computations and fixes
the whole ordered query log and conversion boundary list of the second.
The receiving search can establish equality of boundary terms. It
cannot replace the requested tuple, redex, contractum or return match.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Receipts

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open TypedOccurrences (Sites)
open TypedConversion (Columns Step Recorded Conversion)
open TypedConversion renaming Tree → Receipt
open TypedFirings (compile)
open ScopedPremiseCorrespondence (answer)
open OpenTypingSearch (Test)

variable {L K : LanguageDef.Source} {S : Sites L} {T : Sites K}
    {E F : RelationEnv} {X Y : Setoid Pattern} {I J : Type}

def branch (env : RelationEnv) (sites : Sites L) (policy : Columns)
    (free : FreeTypeContext) (convert : Conversion X)
    (Γ : List TypeExpr) (a b : TypeExpr) (x y : Pattern) (w : Receipt sites.Site) :
    Test (Step (TypedConversion.source env sites) policy (HasType L free) X Γ a b x y w) :=
  (TypedConversion.Replay.step (TypedConversion.machine (compile env sites))
    policy (OpenTypingSearch.typed L free) convert Γ a b x y w).via
    (TypedConversion.step_iff ..)

def transport (f : Image) (site : S.Site → T.Site) (E F : RelationEnv) (policy : Columns)
    (free : FreeTypeContext) (left : Conversion X) (right : Conversion Y)
    (Γ : List TypeExpr) (a b : TypeExpr) (x y : Pattern) (w : Receipt S.Site) :=
  (branch E S policy free left Γ a b x y w).both
    (branch F T policy free right Γ a b (f.plan.term x) (f.plan.term y) (f.tree site w))

theorem accepted_iff (f : Image) (site : S.Site → T.Site) (E F : RelationEnv) (policy : Columns)
    (free : FreeTypeContext) (left : Conversion X) (right : Conversion Y)
    (Γ : List TypeExpr) (a b : TypeExpr) (x y : Pattern) (w : Receipt S.Site) :
    (∃ n, (transport f site E F policy free left right Γ a b x y w).run n) ↔
      Step (TypedConversion.source E S) policy (HasType L free) X Γ a b x y w ∧
      Step (TypedConversion.source F T) policy (HasType K free) Y Γ a b
        (f.plan.term x) (f.plan.term y) (f.tree site w) := by
  let test := transport f site E F policy free left right Γ a b x y w
  constructor
  · rintro ⟨n,h⟩
    exact test.sound n h
  · intro yes
    obtain ⟨n,found⟩ := test.complete yes
    exact ⟨n,found _ le_rfl⟩

abbrev index (S : Sites L) (i : S.Site) := (S.index i).val

def Run (E : RelationEnv) (L : LanguageDef.Source) (X : Setoid Pattern)
    (x : Pattern) (w : Witness) (y : Pattern) (p : ConversionReads.Ports) :=
  Recorded E L X (.call (.inl x)) (answer (w,y)) p

theorem Run.step {x y : Pattern} {w : Witness} {p : ConversionReads.Ports}
    (h : Run E L X x w y p) : StepValid E L x w y (.equational X) :=
  ConversionReads.root_iff.mpr ⟨p,TypedConversion.Recorded.trace_iff.mp h⟩

variable (f : Image) (site : S.Site → T.Site) (E F : RelationEnv)
    (policy : Columns) (free : FreeTypeContext)
    (Γ : List TypeExpr) (a b : TypeExpr) (x y : Pattern) (w : Receipt S.Site)

/-- With the declaration ordinals aligned, the selected receipt
projects to the very same proof transformer as a native interpretation. -/
theorem committed (left : Conversion X) (right : Conversion Y)
    (source : S.direct) (target : T.direct)
    (sites : ∀ i, index T (site i) = f.plan.site (index S i))
    {n : Nat} (hit : (transport f site E F policy free left right Γ a b x y w).run n) :
    let d := w.witness (index S)
    Run E L X x d y w.ports ∧
    Run F K Y (f.plan.term x) (f.plan.proof d) (f.plan.term y) (f.ports w.ports) := by
  obtain ⟨old,new⟩ := (transport f site E F policy free left right Γ a b x y w).sound n hit
  refine ⟨TypedConversion.runStep source w old,?_⟩
  have observed : Run F K Y (f.plan.term x) ((f.tree site w).witness (index T))
      (f.plan.term y) (f.tree site w).ports := TypedConversion.runStep target _ new
  rw [Image.witness f site _ _ sites,Image.port_order] at observed
  exact observed

theorem emitted (source : S.direct) (target : T.direct)
    (sites : ∀ i, index T (site i) = f.plan.site (index S i))
    (hints next : List Pattern)
    {n : Nat} (hit : (transport f site E F policy free
      (TypedConversion.conditional E L hints) (TypedConversion.conditional F K next)
      Γ a b x y w).run n) (order : Nat → Bool) :
    let d := w.witness (index S)
    ScopedContexts.fires .equational order (ScopedContexts.compile E L) x d y ∧
    ScopedContexts.fires .equational order (ScopedContexts.compile F K)
      (f.plan.term x) (f.plan.proof d) (f.plan.term y) ∧
    Run F K (equivalentSetoid F K) (f.plan.term x) (f.plan.proof d)
      (f.plan.term y) (f.ports w.ports) := by
  obtain ⟨old,new⟩ := committed f site E F policy free Γ a b x y w _ _ source target sites hit
  exact ⟨(ScopedContexts.fires_iff ..).mpr old.step,(ScopedContexts.fires_iff ..).mpr new.step,new⟩

#print axioms accepted_iff
#print axioms committed
#print axioms emitted

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Receipts
