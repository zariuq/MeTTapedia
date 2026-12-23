module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ColumnTransport

/-!
# Permuting, selecting and forgetting arguments

The image of a movement can use a different argument of the target
constructor. It can also be the active argument itself, or a term that
does not mention it. These cases are checked on open terms. No step
is assumed to survive when the image forgets the moving argument.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

variable {A B : Program} {n m : Nat} {a : ActionOf A B} {c d : Column} {active : Bool}
    {X x Y y : A.State}

/-- The declaration can be visible through an import or a preceding
part of the local declaration list. -/
def Visible (A : Program) (c : Column) :=
  ∃ (pos : Option Nat) (e : Entry), A.root.entry.atPosition pos = some e ∧ c.head ∈ e.view

theorem visible_field (here : c ∈ columns A.root) : Visible A c :=
  ⟨none,A.root.entry,rfl,((listed c).mp here).1⟩

theorem visible_position {j : Nat} (here : atPosition A j = some c) : Visible A c := by
  obtain ⟨s,_,_,_,read,_⟩ := located here
  exact ⟨some s.afterObjects,Port.field_visible read⟩

def Carries (a : ActionOf A B) (active : Bool) (c : Column) :=
  ∀ {X x Y y : A.State}, Opening c X x Y y → SameFibre X Y →
    Passage active (a.state x) (a.state y) (a.state X) (a.state Y)

private theorem convert {s t : Term n} (a : ActionOf A B)
    (eq : Conv Tower.rules.headEq s t Tower.rules.computation) :
    Conv Tower.rules.headEq (expand a.val.symbols s) (expand a.val.symbols t) Tower.rules.computation :=
  ConstantExpansion.conv_expand (source := Tower.rules.computation) a.val.symbols
    (fun bad => bad.elim) eq

theorem unused (h : Region B) (absent : c.slot ∉ (body a c).support) : Carries a active c := by
  intro X x Y y inside types
  cases inside with
  | @atSlot n m Γ hs v w Δ ks p q V W u z σ τ left right off inner =>
    have eq := (Program.sameFibre_iff (P := A) (x := ⟨_,V⟩) (y := ⟨_,W⟩) rfl rfl).mp types
    apply Passage.constant
    have same := erased (v := v) (w := w) a absent off
    have matchBody : Alternatives B (reduced a c v σ) (reduced a c w τ) :=
      ⟨.computation (convert a eq),by rw [same]; exact .same _⟩
    exact Stationary.of_related h.retypes
      (((displays a left).trans matchBody).trans (displays a right).symm)

theorem placed (h : Region B) (here : d ∈ available B active)
    (f : Placement a c d (body a c)) : Carries a active c := by
  intro X x Y y inside types
  cases inside with
  | @atSlot n m Γ hs v w Δ ks p q V W u z σ τ left right off inner =>
    have eq := (Program.sameFibre_iff (P := A) (x := ⟨_,V⟩) (y := ⟨_,W⟩) rfl rfl).mp types
    have r := formed a V left
    have s := formed a W right
    have o : Opening d (P := B) ⟨_,r⟩ (a.state ⟨_,u⟩) ⟨_,s⟩ (a.state ⟨_,z⟩) :=
      .atSlot (f.useAt σ) (f.useAt τ) (f.at_substitution σ) (f.at_substitution τ)
        (f.apart off) (f.lift inner)
    have common := (Program.sameFibre_iff (P := B) (x := ⟨_,r⟩) (y := ⟨_,s⟩) rfl rfl).mpr (convert a eq)
    exact (o.passage h here common).display h (displays a left).symm (displays a right).symm

def selects (a : ActionOf A B) (c : Column) : Bool :=
  match c.head.before.result with
  | .const name => decide (c.sort = .const name ∧ c.width = 0 ∧ body a c = .var c.slot)
  | _ => false

private theorem selection {Γ : Context n} {hs : List (Call A.root.judgments n)}
    {v : Endpoint n} {σ : Assignment c.head.before.arity n}
    (source : A.root.Formed) (here : Visible A c) (yes : selects a c)
    (typed : AtPoint A.root ⟨_,Γ,hs,v⟩) (read : unpack c.head v.value = some σ) :
    Alternatives B (a.val.endpoint ⟨subst σ c.sort,σ c.slot⟩) (a.val.endpoint v) := by
  obtain ⟨_,_,site,mem⟩ := here
  unfold selects at yes
  split at yes <;> try contradiction
  rename_i name result
  obtain ⟨sort,_,one⟩ := of_decide_eq_true yes
  have common := column_sort source site mem result typed read
  refine ⟨.computation ?_,?_⟩
  · rw [OpenAction.endpoint,OpenAction.endpoint,sort,subst]
    exact convert a common
  · have intro := (displays a read).symm.value
    simp only [reduced,one,subst] at intro
    exact intro

theorem selected (h : Region B) (source : A.root.Formed) (here : Visible A c)
    (yes : selects a c) : Carries a active c := by
  have width : c.width = 0 := by
    unfold selects at yes
    split at yes <;> first | contradiction | exact (of_decide_eq_true yes).2.1
  intro X x Y y inside _
  cases inside with
  | @atSlot n m Γ hs v w Δ ks p q V W u z σ τ left right off inner =>
    rw [width] at inner
    cases inner
    exact (Passage.same (active := active) (a.state ⟨_,u⟩) (a.state ⟨_,z⟩)).display h
      (selection source here yes V left) (selection source here yes W right)

/-- A finite test for the argument cases that require no added context. -/
def direct (a : ActionOf A B) (active : Bool) (c : Column) :=
  decide (c.slot ∉ (body a c).support) || selects a c ||
    (available B active).any fun d => fitsAt a c d (body a c)

theorem direct_carries (h : Region B) (source : A.root.Formed) (here : Visible A c)
    (checked : direct a active c) : Carries a active c := by
  simp only [direct,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,fitsAt_iff] at checked
  rcases checked with (absent | sel) | ⟨d,mem,⟨f⟩⟩
  · exact unused h absent
  · exact selected h source here sel
  · exact placed h mem f

/-- An equation at one typed argument. The outer and inner
equations each have their own common sort. No state in the middle
of a path ever needs to be retyped. -/
def Congruent (a : ActionOf A B) (c : Column) : Prop :=
  ∀ {X x Y y : A.State}, Opening c X x Y y → Level X Y →
    Stationary (a.state x) (a.state y) → Stationary (a.state X) (a.state Y)

private theorem at_image (a : ActionOf A B) (level : Level x y) :
    Level (a.state x) (a.state y) := by
  obtain ⟨v,h⟩ := level
  exact ⟨expand a.val.symbols v,by
    change a.val.point y.val = _
    rw [h]; rfl⟩

/-- A direct placement, a projection and a forgotten argument all
respect equations. None of the three requires that distinct collection
members have distinct images. -/
theorem direct_congruent (clear : distinct B.root) (source : A.root.Formed)
    (here : Visible A c) (yes : direct a false c) : Congruent a c := by
  intro X x Y y opened level stationary
  have inside := stationary.equation (at_image a opened.level)
  cases opened with
  | @atSlot n m Γ hs v w Δ ks p q V W u z σ τ left right off inner =>
    have types := (Program.level_iff (P := A) (x := ⟨_,V⟩) (y := ⟨_,W⟩) rfl rfl).mp level
    have same := congrArg (expand a.val.symbols) types
    apply Stationary.of_equation
    change B.sourceGraph.Equiv
      ⟨_,OpenAction.Typed.point a.property V⟩ ⟨_,OpenAction.Typed.point a.property W⟩
    simp only [direct,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,fitsAt_iff] at yes
    rcases yes with (absent | sel) | ⟨d,mem,⟨f⟩⟩
    · have eq := erased (v := v) (w := w) a absent off
      have middle : Alternatives B (reduced a c v σ) (reduced a c w τ) :=
        ⟨.computation (by rw [reduced,reduced,same]; exact .refl _),by rw [eq]; exact .same _⟩
      have shown := ((displays a left).trans middle).trans (displays a right).symm
      exact Alternatives.equation (ha := OpenAction.Typed.point a.property V)
        (hb := OpenAction.Typed.point a.property V) (fun _ => Iff.rfl)
          (.refl _) shown rfl same (.refl _)
    · have width : c.width = 0 := by
        unfold selects at sel
        split at sel <;> first | contradiction | exact (of_decide_eq_true sel).2.1
      rw [width] at inner
      cases inner
      have input := (Program.level_iff (P := A) (x := ⟨_,u⟩) (y := ⟨_,z⟩) rfl rfl).mp
        (Opening.level (c := c) (X := ⟨_,V⟩) (Y := ⟨_,W⟩)
          (.atSlot σ τ left right off (by rw [width];rfl)))
      have one := selection (a := a) (c := c) (σ := σ) (v := v) source here sel V left
      have two := selection (a := a) (c := c) (σ := τ) (v := w) source here sel W right
      exact Alternatives.equation (P := B)
        (a := a.val.endpoint ⟨subst σ c.sort,σ c.slot⟩)
        (b := a.val.endpoint ⟨subst τ c.sort,τ c.slot⟩)
        (c := a.val.endpoint v) (d := a.val.endpoint w)
        (ha := OpenAction.Typed.point a.property u)
        (hb := OpenAction.Typed.point a.property z) (fun _ => Iff.rfl)
        one two (congrArg (expand a.val.symbols) input) same inside
    · have l := formed a V left
      have r := formed a W right
      have turn : Opening d (P := B) ⟨_,l⟩ (a.state ⟨_,u⟩) ⟨_,r⟩ (a.state ⟨_,z⟩) :=
        .atSlot (f.useAt σ) (f.useAt τ) (f.at_substitution σ) (f.at_substitution τ)
          (f.apart off) (f.lift inner)
      have sameType := (Program.level_iff (P := B) (x := ⟨_,l⟩) (y := ⟨_,r⟩) rfl rfl).mpr same
      exact Alternatives.equation (ha := l) (hb := r) (fun _ => Iff.rfl)
        (displays a left).symm (displays a right).symm same same (turn.convert clear mem sameType inside)

#print axioms direct_congruent

#print axioms direct_carries

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column
