module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackApplications
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a quotient computation in the original context

The partial application determines the five submitted arguments.
Their types come from traversing the actual canonical lift signature.
The sixth argument is recovered from the independent typing premise.
A quotient header alone cannot justify the equation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

open Spec.ProjectionWalk (Through)
open Spec (canonicalQuotLiftType quotName quotLiftName quotMkName quotEqn)
open TypedProjection (Typed)
open ReadbackTerms (Pair)
open QuotientReduction (specLiftInvType specLiftDomain specLiftPartial specLiftRedex
  liftDomain liftPartial liftRedex QuotLiftArgs EqAllowedAt)
open QuotientMembers (quotientSchemeRaw quotHead classHead liftHead appExpr)
open UnseenValues (const headSays)

namespace ReadbackQuotient

noncomputable section

variable {N : Type} {U i : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {R : Book N U} {h e : T (Names N) Ω head} {l m : T (Names N) Ω level}
    {ed : T (Names N) Ω QuotientAgreement.edition}
    {A B D f p x z : Expr} {α β rel fn proof a : TermAt N Ω}
    {t : Revision.Theory} {s : DefinitionSafety} {u v : VLevel}

theorem cons {xs : List Expr} :
    Through (Typed t U s Γ) i (.forallE A B) (x::xs) z ↔
      Revision.Derives t U s Γ x x A ∧ Through (Typed t U s Γ) (i+1) (B.inst x) xs z := by
  constructor
  · intro step
    cases step with
    | enter arg rest => exact ⟨arg,rest⟩
  · exact fun ⟨arg,rest⟩ => .enter arg rest

theorem done : Through (Typed t U s Γ) i A [] z ↔ z = A :=
  ⟨by intro h; cases h; rfl,by rintro rfl; exact .stop⟩

private theorem close_gap (x y : Expr) (n i : Nat) (le : i ≤ n) :
    (x.liftN (n + 1)).inst y i = x.liftN n :=
  Expr.inst_liftN_gap x y n 0 i (Nat.zero_le _) (by omega)

set_option smartUnfolding true in
set_option maxHeartbeats 1000000 in
theorem arguments :
    Through (Typed t U s Γ) 0 (canonicalQuotLiftType.instL [u,v]) [A,D,B,f,p] z ↔
      Revision.Derives t U s Γ A A (.sort u) ∧
      Revision.Derives t U s Γ D D (.forallE A (.forallE A.lift (.sort .zero))) ∧
      Revision.Derives t U s Γ B B (.sort v) ∧
      Revision.Derives t U s Γ f f (.forallE A B.lift) ∧
      Revision.Derives t U s Γ p p (specLiftInvType v A D B f) ∧ z = specLiftDomain u A D B := by
  simp only [canonicalQuotLiftType,Expr.instL,VLevel.inst,List.map_cons,List.map_nil]
  rw [cons]
  simp [Expr.inst,Expr.instVar,Expr.liftN_zero,cons,close_gap,done,specLiftDomain,specLiftInvType]

theorem reduction (closed : Spec.EnvClosed t.visible t.equations) (inst : t.revision.Installed t.env)
    (safe : EqAllowedAt t s) (law : t.equations quotEqn) (left : u.WF U) (right : v.WF U)
    (walk : Through (Typed t U s Γ) 0 (canonicalQuotLiftType.instL [u,v]) [A,D,B,f,p] z)
    (arg : Revision.Derives t U s Γ x x A) :
    z = specLiftDomain u A D B ∧
    Revision.Derives t U s Γ (specLiftRedex u v A D B f p x) (.app f x) B := by
  obtain ⟨ty,related,target,fn,respects,eq⟩ := arguments.mp walk
  exact ⟨eq,(QuotientReduction.quotient_reduction_derives closed inst safe law left right
    ⟨ty,related,target,fn,respects,arg⟩).2⟩

/-- Only the five argument checks on this actual partial application
are required, at their dependent domains. -/
structure License (R : Book N U) (env : Scope (Names N) Ω) (Γ : List LocalDecl)
    (h : T (Names N) Ω head) (u v : VLevel) : Prop where
  closed : Spec.EnvClosed R.theory.visible R.theory.equations
  installed : R.theory.revision.Installed R.theory.env
  safety : EqAllowedAt R.theory R.safety
  registered : R.theory.equations quotEqn
  quotient : R.names quotName
  constructor : R.names quotMkName
  typeHead : env.constantAt quotName [u] = quotHead h
  classHead : env.constantAt quotMkName [u] = QuotientMembers.classHead h
  domains : ∀ ⦃A D B f p⦄,
    Revision.Derives R.theory U R.safety Γ (specLiftPartial u v A D B f p)
      (specLiftPartial u v A D B f p) (specLiftDomain u A D B) →
    ∃ z, Through (Typed R.theory U R.safety Γ) 0 (canonicalQuotLiftType.instL [u,v]) [A,D,B,f,p] z

def Directory (R : Book N U) (L : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ h e l m ed c ls⦄,
    L.path R.root env hs Γ → R.Context env hs Γ L →
    From (Issued R.old) ⟨Ω,hs,headSays h (quotientSchemeRaw e l ed)⟩ →
    R.names c → (∀ u ∈ ls, u.WF U) → env.constantAt c ls = liftHead h m →
    ∃ u v, c = quotLiftName ∧ ls = [u,v] ∧ License R env Γ h u v

theorem name {c : Name} (active : P c) (input : u.WF U) (eq : env.constantAt c [u] = h) :
    Reads U P env (const h) (.const c [u]) :=
  ⟨List.forall_mem_singleton.mpr input,active,by rw [Scope.write,eq]⟩

open ReadbackScope (Structural)
variable {L : ReadbackScope.Reader N U R.names} [Structural L]

theorem compute (book : Directory R L) (path : L.path R.root env hs Γ)
    (ctx : R.Context env hs Γ L)
    (line : From (Issued R.old) ⟨Ω,hs,headSays h (quotientSchemeRaw e l ed)⟩)
    (element : Pair (D := L) U R.names R.theory R.safety env Γ a a α)
    (partialApp : Pair (D := L) U R.names R.theory R.safety env Γ
      (liftPartial h m α rel β fn proof) (liftPartial h m α rel β fn proof) (liftDomain h α rel β)) :
    Pair (D := L) U R.names R.theory R.safety env Γ (liftRedex h m α rel β fn proof a) (appExpr fn a) β := by
  obtain ⟨x,_,val,ty,element⟩ := ReadbackTerms.diagonal ctx.toState element
  obtain ⟨_,_,part,dom,typed⟩ := ReadbackTerms.diagonal ctx.toState partialApp
  have slots := ctx.distinct.left
  obtain ⟨_,p,rfl,four,wp⟩ := Structural.parts (D := L) slots part
  obtain ⟨_,f,rfl,three,wf⟩ := Structural.parts (D := L) slots four
  obtain ⟨_,B,rfl,two,wB⟩ := Structural.parts (D := L) slots three
  obtain ⟨_,D,rfl,one,wD⟩ := Structural.parts (D := L) slots two
  obtain ⟨_,A,rfl,op,wA⟩ := Structural.parts (D := L) slots one
  obtain rfl := L.unique ty wA ctx.distinct
  obtain ⟨c,ls,rfl,chosen,levels,key⟩ := Structural.atHead (D := L) slots op
  obtain ⟨_,canonical⟩ := key.recursorAt
  obtain ⟨u,v,rfl,rfl,ok⟩ := book path ctx line chosen levels canonical
  have source := levels u List.mem_cons_self
  have target := levels v (List.mem_cons_of_mem _ List.mem_cons_self)
  have quotient := L.accepts path slots (name ok.quotient source ok.typeHead)
  have constructor := L.accepts path slots (name ok.constructor source ok.classHead)
  have domain := L.product
    (L.app (L.app quotient wA) wD) (L.lift wB)
  obtain rfl := L.unique dom domain ctx.distinct
  obtain ⟨_,walk⟩ := ok.domains typed
  have right := (reduction ok.closed ok.installed ok.safety ok.registered source target walk element).2
  have classValue := L.app
    (L.app (L.app constructor wA) wD) val
  exact ⟨_,_,_,L.app part classValue,L.app wf val,wB,right⟩

theorem Directory.steps (book : Directory R L) (C : GuardedPremises.Interpretation (Names N)) :
    R.Steps C CoreReadback.quotient L := by
  change R.Steps C QuotientReduction.liftPositions L
  unfold Book.Steps
  rw [Introductions.selected QuotientReduction.liftOfClass_read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (QuotientReduction.liftOfClass_use hs σ θ).mpr fun ⟨line,element,application⟩ =>
    R.keep (QuotientReduction.liftOfClass_from line.1 element.1 application.1) ?_
  intro env Γ path ctx
  exact compute book path ctx line.1 (R.use element path ctx) (R.use application path ctx)

end
end ReadbackQuotient
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
