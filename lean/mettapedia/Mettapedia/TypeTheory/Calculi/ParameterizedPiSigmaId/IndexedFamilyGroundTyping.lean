module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionInterpretation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyGround
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.InductiveDeclarations
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Preservation

/-!
# Typing ground constructor expressions

A checked interpretation of the constructor types suffices to type
each ground witness at its computed indices, also in an open target
context. Conversion is used at the type of the whole application and
at the domain of every recursive field. It is not assumed of the
constructor expression or determined by an extensional comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource.Ground

open Paths TypedEquality TypedEquality.Normalization
open ProductRecursion (send numeral)
open ConstantSubstitution (interpret liftValues)

variable {m n count : ℕ} {axes : List (Axis 0)} {b : Base.{0} 0}
    {Γ : Context 0 n} {e : Values b Γ} {σ : Sub Nat n 0}

inductive SlotReading : {u : Slot 0} → u.Info → Raw → Prop where
  | number (k : ℕ) : SlotReading (u := .number) k (numeral k)
  | other (t : Raw) : SlotReading (u := .other) PUnit.unit t

def Reads (e : Values b Γ) (σ : Sub Nat n 0) : Prop :=
  ∀ i, SlotReading (numbers e i) (σ i)

theorem Reads.access (h : Reads e σ) {u : Slot 0} (a : Access Γ u) :
    SlotReading (a.atEnv (numbers e)) (subst σ a.raw) := by
  induction a with
  | localAt i => exact h i
  | left _ ih | right _ ih => cases ih

theorem Reads.push (h : Reads e σ) {u : Slot 0} {x : u.Value b} {t : Raw}
    (ok : SlotReading (u.numbers b x) t) :
    Reads (extendValues e x) (consSub t σ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ok
  | succ i => exact h i

theorem Reads.reduces (h : Reads e σ) (x : Index Γ) :
    ProductRecursion.Reduces (subst σ x.raw) (numeral (x.atEnv (numbers e))) := by
  apply Index.of_request
  intro a _
  have ok := h.access a
  generalize subst σ a.raw = t, a.atEnv (numbers e) = i at ok ⊢
  cases ok
  exact .refl

variable {H L : Type} [UniverseLevel.LevelOrder L] {S : Setting H L}
    {v : ConstantSubstitution.Values H m} {level : Nat → H}

/-- Only a declaration of natural numbers and the general hypotheses
of the preservation theorem are used from the receiving calculus. -/
structure Basis (S : Setting H L) (v : ConstantSubstitution.Values H m) where
  num : DeclName
  zero : DeclName
  succ : DeclName
  recName : DeclName
  names : ProductRecursion.Names v zero succ recName
  type : v `Nat = .const num
  natural : ∃ (R₀ R₁ R₂ : Rules H) (u l : H),
    DeclaresInductive S R₀ R₁ R₂ num u [(zero,[]),(succ,[.recursive])] recName l
  facts : FormFacts S.R S.roles
  roots : RootPreserving S.R
  heads : HeadPreserving S.R

def translated (level : Nat → H) (v : ConstantSubstitution.Values H m) (t : Raw) :=
  send level v Fin.elim0 t

variable (level v)

def applied (c : DeclName) (xs : List ℕ) : Tm H m :=
  translated level v (applyArgs (.const c) (xs.map numeral))

variable {level v}

theorem num_type {Δ : Ctx H m} (hv : Basis S v) (k : ℕ) :
    Typed S.R Δ (translated level v (numeral k)) (.const hv.num) := by
  obtain ⟨_,_,_,_,_,decl⟩ := hv.natural
  induction k with
  | zero =>
    have known := decl.ctorDeclared (List.mem_cons_self ..)
    obtain ⟨_,hu,t⟩ := decl.ctorTyped (List.mem_cons_self ..)
    rw [translated,numeral,send,Tm.mapHead,interpret,hv.names.zero]
    exact .const known (Derivable.mono decl.sub₁ t) hu
  | succ k ih =>
    have member : (hv.succ,[Field.recursive]) ∈ [(hv.zero,[]),(hv.succ,[Field.recursive (Head := H)])] :=
      List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have known := decl.ctorDeclared member
    obtain ⟨_,hu,t⟩ := decl.ctorTyped member
    have step : Typed S.R Δ (.const hv.succ) (.pi (.const hv.num) (.const hv.num)) :=
      .const known (Derivable.mono decl.sub₁ t) hu
    rw [translated,numeral,send,Tm.mapHead,Tm.mapHead,interpret,interpret,hv.names.succ]
    exact .appElim step ih

theorem no_parameters (Γ : Context 0 n) : parameters Γ = [] := by
  unfold parameters
  apply List.filterMap_eq_nil_iff.mpr
  intro i _
  cases Γ i with
  | parameter j | family j _ => exact j.elim0
  | _ => rfl

theorem Reads.target (h : Reads e σ) (xs : Target Γ axes) (head : Tm Nat n) (out : Raw)
    (start : ProductRecursion.Reduces (subst σ head) out) :
    ProductRecursion.Reduces (subst σ (applyArgs head xs.terms))
      (applyArgs out ((vector b (xs.run e)).map numeral)) := by
  induction xs generalizing head out with
  | done => exact start
  | @next a as x xs ih =>
    cases a with
    | item i | sequence i => exact i.elim0
    | number =>
      change Index Γ at x
      simp only [Target.terms,vector,List.map_cons,applyArgs_cons]
      apply ih
      rw [subst]
      exact (ProductRecursion.operator _ start).trans
        (ProductRecursion.argument _ (h.reduces x))

theorem computed (level : Nat → H)
    (hv : Basis S v) (h : Reads e σ) (name : DeclName) (xs : Target Γ axes) :
    Reduces S.R (translated level v (subst σ (xs.raw name)))
      (applied v level name (vector b (xs.run e))) := by
  rw [Target.raw,no_parameters,List.nil_append]
  obtain ⟨_,_,_,_,_,decl⟩ := hv.natural
  refine ProductRecursion.steps (R := (S.R).computation) (headEq := (S.R).headEq) hv.names
    ?_ level (h.target xs _ _ .refl)
  rintro _ _ _ ⟨_,_,_,_,_,_,_,a,b,c,d,rfl,rfl⟩
  exact decl.iota a b c d

variable {Δ : Ctx H m}

theorem reduces_type (hv : Basis S v) (ok : CtxFormed S.R Δ)
    {A B : Tm H m} (h : IsType S.R Δ A) (red : Reduces S.R A B) : TypeEq S.R Δ A B := by
  obtain ⟨u,hu,typed⟩ := h
  exact ⟨_,hu,(Reduces.preserve (S := S) hv.facts hv.roots hv.heads ok red typed).2⟩

theorem domain_type (ok : CtxFormed S.R Δ)
    {A t : Tm H m} {B : Tm H (m+1)}
    (h : Typed S.R Δ t (.pi A B)) : IsType S.R Δ A := by
  obtain ⟨u,hu,typed⟩ := Typed.isType (S := S) h ok
  obtain ⟨_,_,_,a,ha,_,_,_,_⟩ := Typed.generation typed
  exact ⟨_,ha,a⟩

theorem apply_field {u x : Raw} {A : Tm Nat n} {B : Tm Nat (n+1)}
    (op : Typed S.R Δ (translated level v u) (translated level v (subst σ (.pi A B))))
    (arg : Typed S.R Δ (translated level v x) (translated level v (subst σ A))) :
    Typed S.R Δ (translated level v (.app u x)) (translated level v (subst (consSub x σ) B)) := by
  rw [← inst0_subst_liftSub x σ]
  simp only [translated,send,subst,Tm.mapHead,Tm.mapHead_inst0,interpret,ConstantSubstitution.interpret_inst0] at *
  exact .appElim op arg

theorem at_domain {u : Raw} {A : Tm Nat n} {B : Tm Nat (n+1)}
    (ok : CtxFormed S.R Δ)
    (op : Typed S.R Δ (translated level v u) (translated level v (subst σ (.pi A B)))) :
    IsType S.R Δ (translated level v (subst σ A)) := by
  simp only [translated,send,subst,Tm.mapHead,interpret] at *
  exact domain_type ok op

variable {roles : Roles 0} (level v)
    (name : DeclName) (label : Fin count → DeclName)
    (d : Rows roles axes count)

/-- The hypotheses supplied by a signature interpretation are
only the types of its primitive constructors. -/
def Constructors (Q : Rules H) (Δ : Ctx H m) :=
  ∀ tag, Typed Q Δ (v (label tag))
    (translated level v ((d tag).raw name))

variable {level v name label d}

theorem blank (ρ : Sub Nat 0 0) (t : Tm Nat 0) : subst ρ t = t := by
  have eq : ρ = ids := funext fun i => i.elim0
  rw [eq,subst_ids]

theorem Witness.typed {i : Indices b axes} (w : Witness b d i)
    (ok : CtxFormed S.R Δ) (hv : Basis S v) (basis : Constructors v level name label d S.R Δ) :
    Typed S.R Δ (translated level v (w.term label)) (applied v level name (vector b i)) := by
  refine Witness.rec
    (motive_1 := fun j q => Typed S.R Δ (translated level v (q.term label))
      (applied v level name (vector b j)))
    (motive_2 := fun r e j s => ∀ σ, Reads e σ → ∀ u : Raw,
       Typed S.R Δ (translated level v u) (translated level v (subst σ (r.raw name))) →
       Typed S.R Δ (translated level v (applyArgs u (s.terms label)))
         (applied v level name (vector b j)))
    ?_ ?_ ?_ ?_ w
  · intro tag j fields ih
    rw [Witness.term]
    apply ih ids (fun i => i.elim0)
    rw [blank]
    exact basis tag
  · intro n Γ e t σ agree u typed
    rw [Supply.terms,applyArgs]
    rw [Row.raw] at typed
    have formed := Typed.isType (S := S) typed ok
    exact Typed.convType typed (reduces_type hv ok formed (computed level hv agree name t))
  · intro _ _ e _ _ x rest ih ρ h u typed
    erw [Supply.terms,applyArgs_cons]
    erw [Row.raw,Argument.raw,Domain.raw] at typed
    refine ih (consSub (numeral x) ρ) (h.push (.number x)) _ (apply_field typed ?_)
    change Typed S.R Δ _ (v `Nat)
    rw [hv.type]
    exact num_type hv _
  · intro _ _ e _ _ target child rest witness ih ρ h u typed
    erw [Supply.terms,applyArgs_cons]
    rw [Row.raw,Argument.raw] at typed
    refine ih (consSub (child.term label) ρ) (h.push (.other _)) _ (apply_field typed ?_)
    have equal := reduces_type hv ok (at_domain ok typed) (computed level hv h name target)
    exact Typed.convType witness equal.symm

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource.Ground
