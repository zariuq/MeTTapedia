module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorSorts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering constructor domains and the result application

Each value pushed for a field changes the positions of all earlier
hypotheses. The returned family head is recovered in the final
context and its arguments retain their order.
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

namespace ConstructorTelescope

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers)
open LocalSyntax (Reads universeAt)
open LevelAgreement (written)
open Files (Names Issued)
open Ordinary (From)
open OrdinaryLibrary (Supplies)
open UnseenValues (convert sortAt sameLevel)
open LocalJudgments (Typed)
open Lean4Lean (VLevel)
open HeaderContexts (Supports atTerm)

variable {N : Type} (M : Places N) {Ω Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : DeclarationOrder.Library N} {D : ConstantTable.Table} {U : Nat}
    {Γ : List Spec.Expr} {a : T (Names N) Ω expr} {A : Spec.Expr}
    {l : T (Names N) Ω level}

open Determined (Telescope)
open EquationPermission (elimination unbounded)
open ParametricSource (ParameterTerms)
open ConstructorFields (Obligations)
open AppliedFamily (appAt)

abbrev Inputs (M : Places N) (D : ConstantTable.Table) (U n : Nat)
    (raw : List (T (Names N) Ω expr)) (xs : List Spec.Expr) :=
  List.Forall₂ (fun term e => Reads D U n (atTerm M term) e) raw xs

variable {xs : List (T (Names N) Ω expr)} {n : Nat}
    {x : Var Ω expr} {τ : Telescope (Names N) Ω}
    {v : VLevel} {e : T (Names N) Ω elimination}

theorem arguments (read : Reads D U n (atTerm M (Returned.indices a xs)) A) :
    ∃ (head : Spec.Expr) (is : List Spec.Expr), Reads D U n (atTerm M a) head ∧
      Inputs M D U n xs is ∧ A = head.appN is := by
  induction xs generalizing a with
  | nil => exact ⟨_,[],read,.nil,rfl⟩
  | cons y ys ih =>
    obtain ⟨_,is,first,tail,rfl⟩ := ih (a := appAt noSorts a y) read
    cases first with
    | app f b => exact ⟨_,_::is,f,.cons b tail,rfl⟩

abbrev position (N : Type) (x : Var Ω expr) := CommonABT.index (S := ParameterTerms Terms (Names N)) x

theorem result (read : Reads D U n (atTerm M (Returned.indices (.var x) xs)) A) :
    ∃ is, Inputs M D U n xs is ∧ A = (Spec.Expr.bvar (position N x)).appN is := by
  obtain ⟨head,is,owner,inputs,rfl⟩ := arguments M read
  cases owner with
  | var => exact ⟨is,inputs,rfl⟩

abbrev Domains := List (Spec.Expr × VLevel)

inductive Spelling (M : Places N) (D : ConstantTable.Table) (U : Nat) (v : VLevel) :
    {Ω : List (Ty H Empty)} → Nat → Telescope (Names N) Ω → Domains → List Spec.Expr → Prop
  | result {Ω : List (Ty H Empty)} {n : Nat} {raw is} :
      Inputs M D U n (Ω := Ω) raw is → Spelling M D U v n (.result raw) [] is
  | add {Ω : List (Ty H Empty)} {n : Nat} {a : T (Names N) Ω expr}
      {τ : Telescope (Names N) (expr :: Ω)} {fs : Domains} {is : List Spec.Expr}
      {A : Spec.Expr} {u : VLevel} :
      Reads D U n (atTerm M a) A → u.WF U → (v ≈ VLevel.zero ∨ u ≤ v) →
      Spelling M D U v (n+1) τ fs is → Spelling M D U v n (.add a τ) ((A,u)::fs) is

def Formed (D : ConstantTable.Table) (U : Nat) : List Spec.Expr → Domains → Prop
  | _,[] => True
  | Γ,(domain,u) :: fs =>
    Typed D U (Γ.map .cdecl) domain domain (.sort u) ∧ Formed D U (domain :: Γ) fs

def End (Γ : List Spec.Expr) (fs : Domains) := (fs.map Prod.fst).reverse ++ Γ

def returned (owner : Nat) (fs : Domains) (is : List Spec.Expr) :=
  (Spec.Expr.bvar (fs.length + owner)).appN is

/-- At the last field the result index expressions are evaluated in
the same context in which the full constructor result was checked. -/
theorem derive (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    (levelEq : atTerm M l = universeAt Γ.length v)
    (permitted : e = unbounded → v ≈ VLevel.zero)
    (yes : Obligations (Issued old) hs x l e τ) :
    ∃ fs is, Spelling M D U v Γ.length τ fs is ∧ Formed D U Γ fs ∧
      (ConstructorSorts.Restricted e → ∀ u ∈ fs.map Prod.snd, u ≤ v) ∧
      Typed D U ((End Γ fs).map .cdecl)
        (returned (position N x) fs is) (returned (position N x) fs is) (.sort v) := by
  induction τ generalizing Γ with
  | result is =>
    obtain ⟨out,_,read,_,domain,typed⟩ := HeaderContexts.type_of M lib ctx
      (a := Returned.indices (.var x) is) (l := l) yes
    obtain rfl := LocalSyntax.universe_injective (domain.symm.trans levelEq)
    obtain ⟨args,inputs,rfl⟩ := result M read
    refine ⟨[],args,.result inputs,True.intro,(fun _ _ m => nomatch m),?_⟩
    simpa only [returned,List.length_nil,Nat.zero_add,End,List.map_nil,List.reverse_nil,
      List.nil_append] using typed
  | add a tail ih =>
    obtain ⟨⟨u,typed,boundProof⟩,rest⟩ := yes
    obtain ⟨A,k,read,good,dom,check⟩ := HeaderContexts.type_of M lib ctx typed
    have allowed := ConstructorSorts.bounded M lib ctx dom levelEq permitted boundProof
    obtain ⟨fs,is,view,fields,upper,raw⟩ :=
      ih (HeaderContexts.bind M ctx read) (ConstructorSorts.carry M levelEq A)
        (fun eq => permitted (ConstructorSorts.back eq)) rest
    refine ⟨(A,k)::fs,is,.add read good allowed.1 view,⟨check,fields⟩,?_,?_⟩
    · intro restrict value atPos
      rcases List.mem_cons.mp atPos with rfl | m
      · exact allowed.2 restrict
      · exact upper restrict.enter _ m
    have next : position N ((.succ x : Var (expr :: _) expr)) = position N x + 1 := rfl
    simp only [next,returned,End,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.add_right_comm fs.length 1 (position N x),
      Nat.add_assoc] at raw ⊢
    exact raw


theorem formed_domains {fs : Domains} (typed : Formed D U Γ fs) {t : Spec.Revision.Theory}
    (seen : ConstantTable.Available D t .safe) :
    (Spec.Revision.familyJ t .safe).TelWF U Γ (fs.map Prod.fst) := by
  induction fs generalizing Γ with
  | nil => trivial
  | cons field fs ih =>
    obtain ⟨A,u⟩ := field
    exact ⟨⟨u,typed.1 t _ seen⟩,ih typed.2⟩

theorem close {fs : Domains} {B : Spec.Expr} (typed : Formed D U Γ fs)
    (last : Typed D U ((End Γ fs).map .cdecl) B B (.sort v)) :
    ∃ k, Typed D U (Γ.map .cdecl) (Spec.Expr.forallTel (fs.map Prod.fst) B)
      (Spec.Expr.forallTel (fs.map Prod.fst) B) (.sort k) := by
  induction fs generalizing Γ with
  | nil => exact ⟨_,last⟩
  | cons field fs ih =>
    obtain ⟨A,u⟩ := field
    obtain ⟨dom,rest⟩ := typed
    have finish : End Γ ((A,u)::fs) = End (A::Γ) fs := by
      rw [End,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      rfl
    rw [finish] at last
    obtain ⟨w,body⟩ := ih rest last
    exact ⟨.imax u w,fun t s ok => .forallEDF (dom t s ok) (body t s ok)⟩

open FormationSpine (Header lift enter)
open Ordinary (params)
open DeclaredFeatures (recTy)

theorem shift_level {xs : List Spec.Expr} {t : Spec.Revision.Theory}
    {h : Header (Names N) Ω Δ} (formed : HeaderTelescope.Spells M D U v t Γ h xs)
    (read : atTerm M l = universeAt Γ.length v) :
    atTerm M (lift h l) = universeAt (xs.reverse ++ Γ).length v := by
  induction formed with
  | stop => exact read
  | parameter _ _ _ ih | former _ _ _ _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (ConstructorSorts.carry M read _)

theorem at_row {t : Spec.Revision.Theory} {fields : List Spec.Expr}
    {header : Header (Names N) (params U) Ω}
    {l₀ : T (Names N) (params U) level} {mode : T (Names N) (params U) elimination}
    {r : T (Names N) (params U) recTy}
    {members : List (InductiveFiles.Family (Names N) Ω)} {f : InductiveFiles.Family (Names N) Ω}
    (lib : Supplies M D old)
    (checked : InductiveFiles.Checks old l₀ mode r header members)
    (levelEq : atTerm M l₀ = universeAt 0 v)
    (headerRead : HeaderTelescope.Spells M D U v t [] header fields)
    (ctx : Supports M D U fields.reverse (enter header (Ordinary.context N U)))
    (member : f ∈ members) (ctor : τ ∈ f.constructors) :
    ∃ fs is, Spelling M D U v fields.reverse.length τ fs is ∧ Formed D U fields.reverse fs ∧
      (ConstructorSorts.Restricted mode → ∀ u ∈ fs.map Prod.snd, u ≤ v) ∧
      Typed D U ((End fields.reverse fs).map .cdecl)
        (returned (position N f.head) fs is) (returned (position N f.head) fs is) (.sort v) := by
  have move := shift_level M headerRead levelEq
  rw [List.append_nil] at move
  have permitted := ConstructorSorts.proposition M (Γ := []) lib (LocalSoundness.parameters M U)
    (h := header) checked.1 checked.2.2.2.1 levelEq
  obtain ⟨fs,is,words,formed,upper,last⟩ := derive M lib ctx move (ConstructorSorts.through_header (h := header) permitted)
    (((checked.2.1 _ member).2 _ ctor).2)
  exact ⟨fs,is,words,formed,fun h => upper (h.header header),last⟩

end ConstructorTelescope
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
