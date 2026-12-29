module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderAlignment
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorTelescope
public import Mettapedia.Languages.Lean.Spec.FamilyAssignment
import all Init.Data.Repr
import all Lean.Level

/-!
# Constructor positions after inserting the type formers

The common parameters, family variables and later fields share one
context. External references skip exactly the family variables, while
recursive fields retain the actual positions of their heads.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ConstructorPositions

open CodedDerivations
open OrdinaryTerms (Aligned Bound)
open Files (Names)
open HeaderScope (owners parameters place)
open HeaderAlignment (later no_gap)
open ScopedConstructors (Owners liftOwners)
open ConstructorTelescope (position)
open FormationSpine (Header)
open Spec (InductiveType InductDecl)
open _root_.Lean (Name)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω Δ : List (Ty H Empty)} {source target : Scope (Names N) Ω}
    {U n k j : Nat} {ps : List Spec.Expr} {ts : List InductiveType}
    {h : Header (Names N) Ω Δ} {d : InductDecl}

set_option smartUnfolding true

theorem offset (h : Header (Names N) Ω Δ) (x : Var Ω expr) :
    position N (place h x) = position N x + parameters h + (owners h).length := by
  induction h with
  | stop => rfl
  | parameter _ _ ih | former _ _ ih =>
    rw [place,ih]
    simp only [position,CommonABT.index,parameters,owners,List.length_cons]
    omega

/-- Under a sequence of formers their public positions and their
de Bruijn indices have opposite order. -/
theorem reversed (bare : parameters h = 0) {x : Var Δ expr} (hit : (owners h)[j]? = some x) :
    position N x = (owners h).length - 1 - j := by
  induction h generalizing j with
  | stop => cases hit
  | parameter => cases bare
  | former _ tail ih =>
    rw [owners] at hit ⊢
    rw [List.length_cons]
    cases j with
    | zero =>
      cases Option.some.inj hit
      rw [offset,show parameters tail = 0 from bare]
      change 0 + 0 + _ = _
      omega
    | succ j =>
      have prior := ih bare (j := j) hit
      omega

theorem formers (aligned : Aligned M external U n target)
    (gap : ScopeShift.Gap source target k 0)
    (encoded : PublicHeader.formers source ts = some ⟨Δ,h⟩) :
    (∃ dest, Aligned M external U (n + ts.length) dest ∧
      ScopeShift.Gap (HeaderScope.push h source) dest (k + ts.length) 0) ∧
    ∀ i x, (owners h)[i]? = some x → i < ts.length ∧ position N x = ts.length - 1 - i := by
  obtain ⟨bare,count⟩ := PublicHeader.number_formers encoded
  refine ⟨?_,fun i x hit => ⟨count ▸ (List.getElem?_eq_some_iff.mp hit).1,?_⟩⟩
  · clear bare count
    induction ts generalizing Ω Δ n k with
    | nil =>
      rw [PublicHeader.formers] at encoded
      cases encoded
      exact ⟨target,aligned,gap⟩
    | cons ty ts ih =>
      rw [PublicHeader.formers] at encoded
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
      obtain ⟨a,_,⟨_,tail⟩,atTail,eq⟩ := encoded
      cases eq
      rw [List.length_cons,← Nat.add_assoc,← Nat.add_assoc,Nat.add_right_comm n,
        Nat.add_right_comm k]
      exact ih (source := FamilyIndices.outside source) (target := target.push) (h := tail)
        (OrdinaryTerms.push M aligned) (later gap) atTail
  · rw [reversed bare hit,count]

theorem header (aligned : Aligned M external U n source)
    (encoded : PublicHeader.write source ps ts = some ⟨Δ,h⟩) :
    (∃ dest, Aligned M external U (n + ps.length + ts.length) dest ∧
      ScopeShift.Gap (HeaderScope.push h source) dest ts.length 0) ∧
    ∀ i x, (owners h)[i]? = some x → i < ts.length ∧ position N x = ts.length - 1 - i := by
  induction ps generalizing Ω Δ n with
  | nil =>
    have result := formers (ts := ts) aligned (no_gap _) encoded
    simpa only [List.length_nil,Nat.add_zero,Nat.zero_add] using result
  | cons _ ps ih =>
    rw [PublicHeader.write] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨_,_,⟨_,tail⟩,atTail,eq⟩ := encoded
    cases eq
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm n ps.length]
    exact ih (source := source.push) (h := tail) (OrdinaryTerms.push M aligned) atTail

/-- A field introduces an ordinary binder above the family variables.
Their positions continue to refer to the same block members. -/
structure Layout (M : Places N) (external : Name → N) (d : InductDecl)
    (env : Scope (Names N) Ω) (ns : Owners Ω) (k : Nat) : Prop where
  written : ∃ dest, Aligned M external d.uvars (d.nparams + d.ntypes + k) dest ∧
    ScopeShift.Gap env dest d.ntypes k
  owner : ∀ ⦃i x⦄, ns[i]? = some x → i < d.ntypes ∧ position N x = k + (d.ntypes - 1 - i)

variable {ns : Owners Ω}

theorem initial (aligned : Aligned M external d.uvars 0 source)
    (ordinary : d.norig = d.ntypes)
    (encoded : PublicHeader.render source d = some ⟨Δ,h⟩) :
    Layout M external d (HeaderScope.push h source) (owners h) 0 := by
  rw [PublicHeader.render,ordinary,InductDecl.ntypes,List.take_length] at encoded
  obtain ⟨words,positions⟩ := header aligned encoded
  constructor
  · simpa only [Nat.zero_add,Nat.add_zero,InductDecl.nparams,InductDecl.ntypes] using words
  · intro i x hit
    rw [Nat.zero_add]
    exact positions i x hit

theorem Layout.add (input : Layout M external d source ns k) :
    Layout M external d source.push (liftOwners ns) (k+1) := by
  obtain ⟨dest,aligned,gap⟩ := input.written
  constructor
  · rw [← Nat.add_assoc]
    exact ⟨dest.push,OrdinaryTerms.push M aligned,gap.push⟩
  · intro i x hit
    rw [liftOwners,List.getElem?_map] at hit
    obtain ⟨y,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨bound,index⟩ := input.owner mem
    refine ⟨bound,?_⟩
    change position N y + 1 = _
    omega


open HeaderContexts (atTerm)
open LocalSyntax (Reads)
open Spec.ProductFormation (fillGap values_length)
open ConstructorTelescope (Inputs)

variable {D : ConstantTable.Table} {x y : Spec.Expr} {a : T (Names N) Ω expr}
    {is ys : List Spec.Expr} {ts : List (T (Names N) Ω expr)}

abbrev depth (d : InductDecl) (k : Nat) := d.nparams + d.ntypes + k

theorem Layout.term (layout : Layout M external d source ns k)
    (bound : Bound M D external d.uvars x) (written : source.write x = some a)
    (read : Reads D d.uvars (depth d k) (atTerm M a) y) :
    y = x.liftN d.ntypes k := by
  obtain ⟨env,aligned,gap⟩ := layout.written
  exact OrdinaryTerms.agree M aligned (OrdinaryTerms.under_lift M bound _ _)
    ((gap.write x).trans written) read

theorem Layout.restore (layout : Layout M external d source ns k)
    (bound : Bound M D external d.uvars x) (written : source.write x = some a)
    (read : Reads D d.uvars (depth d k) (atTerm M a) y) :
    y.substAll (Spec.ProductFormation.values d) 0 k = x := by
  rw [layout.term bound written read,← values_length d,fillGap]

theorem Layout.inputs (layout : Layout M external d source ns k)
    (bound : ∀ i ∈ is, Bound M D external d.uvars i)
    (written : List.Forall₂ (fun e t => source.write e = some t) is ts)
    (read : Inputs M D d.uvars (depth d k) ts ys) :
    ys.map (fun x => x.substAll (Spec.ProductFormation.values d) 0 k) = is := by
  induction written generalizing ys with
  | nil => cases read; rfl
  | cons first _ ih =>
    cases read with
    | cons word tail =>
      exact congrArg₂ List.cons (layout.restore (bound _ List.mem_cons_self) first word)
        (ih (fun _ m => bound _ (List.mem_cons_of_mem _ m)) tail)

theorem Layout.result (layout : Layout M external d source ns k)
    {i : Nat} {owner : Var Ω expr}
    (atIndex : ns[i]? = some owner)
    (bound : ∀ j ∈ is, Bound M D external d.uvars j)
    (written : List.Forall₂ (fun e t => source.write e = some t) is ts)
    (read : Reads D d.uvars (depth d k) (atTerm M (Returned.indices (.var owner) ts)) y) :
    y.substAll (Spec.ProductFormation.values d) 0 k = d.typeApp i k is := by
  obtain ⟨valid,whereAt⟩ := layout.owner atIndex
  obtain ⟨ys,seen,rfl⟩ := ConstructorTelescope.result M read
  rw [whereAt,Spec.FamilyAssignment.substAll_appN,layout.inputs bound written seen,
    Spec.Expr.substAll_bvar,ite_eq_right (by omega),Nat.add_sub_cancel_left,
    Spec.ProductFormation.at_family d i valid,Option.map_some,Option.getD_some,
    Spec.ProductFormation.family_shift,Spec.ProductFormation.family_appended]

end ConstructorPositions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
