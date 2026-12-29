module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedConversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SelectedSpine
public import Mettapedia.Languages.Lean.Spec.DependentAgreement
public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceTransport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticContext
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Open comparisons and public heads in a mixed library

Use the selected fragment of the authored program needed by each contributor. Resolve imported heads at their actual names and universe arguments, retaining the ordinary local interpretation for open proofs.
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

namespace MixedAnswers

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (headSays saying sameHead const convert sortAt)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open AppliedFamily (field appAt)
open Elimination (inside)
open ContextualAssumptions (Locals letFacts)
open ContextualAnswer (Selected)
open SelectedSpine (Answer Host TermAt Written)
open Spec (Expr LocalDecl ConstInfo Revision)
open Spec.Revision (Theory)
open _root_.Lean (DefinitionSafety)
open Lean4Lean (VLevel)

variable {N : Type} {M : Places N} {t : Theory} {U : Nat}
    {old small : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {s : DefinitionSafety}
    {x y z a c A B A' : Expr} {u v : VLevel} {j : J (Names N) Ω}

noncomputable section

/-- A selected answer on any ordered subset of the available lines.
Each premise can come from its own interpreter. -/
def Observation (old : Library N) (hs : Facts Judged (Names N) Ω) (j : J (Names N) Ω) :=
  ∃ (F : Host N) (used : Library N), (used.map Prod.fst).Nodup ∧ (∀ e ∈ used, e ∈ old) ∧
    Selected F (Issued used) ⟨Ω,hs,j⟩

theorem observe (M : Places N) (ordered : (small.map Prod.fst).Nodup)
    (keep : ∀ e ∈ small, e ∈ old) (proof : From (Issued small) ⟨Ω,hs,j⟩) :
    Observation old hs j := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  exact ⟨F,small,ordered,keep,ContextualAnswer.run M F proof⟩

theorem Observation.read (M : Places N) (locals : Locals hs)
    (object : ContextualAnswer.position ⟨Ω,hs,j⟩ < LogicRange.judgmentCount)
    (localGoal : aboutArticles (ContextualAnswer.position ⟨Ω,hs,j⟩) = false)
    (answer : Observation old hs j) : From (Issued old) ⟨Ω,hs,j⟩ := by
  obtain ⟨F,used,ordered,keep,selected⟩ := answer
  exact SelectedSpine.reuse keep (ContextualAnswer.derive M F (Files.declaresOnce M ordered)
    (ContextualAssumptions.admitted M (fun _ m => (locals _ m).allowed M)) object localGoal selected)

/-- Both heads use the same public name. The chosen spellings of that
name can denote a member, constructor or recursor of an indexed block.
Only the two premises of constant introduction are queried. -/
def Imported (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (n : Lean.Name) (ls ms : List VLevel) (A : Expr) :=
  ∃ written value, env.write A = some written ∧
    Observation old hs (headSays (env.constantAt n ls) (saying written value)) ∧
    Observation old hs (sameHead (env.constantAt n ls) (env.constantAt n ms))

/-- The receiving name directory spells all three positions. A
failed lookup cannot be replaced with a fresh variable. -/
def Spelled (env : Scope (Names N) Ω) (x y A : Expr)
    (P : TermAt N Ω → TermAt N Ω → TermAt N Ω → Prop) :=
  ∃ l r T, env.write x = some l ∧ env.write y = some r ∧ env.write A = some T ∧ P l r T

def Compared (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (x y A : Expr) :=
  Spelled env x y A fun a b T => From (Issued old) ⟨Ω,hs,convert a b T⟩

theorem Imported.source (M : Places N) (locals : Locals hs) {n : Lean.Name} {ls ms : List VLevel}
    (ok : Imported old env hs n ls ms A) : Compared old env hs (.const n ls) (.const n ms) A := by
  obtain ⟨written,value,eq,said,same⟩ := ok
  have declaration := said.read M locals (by
    change UnseenValues.saysJudgment < LogicRange.judgmentCount
    decide +kernel) (by kernel_rfl)
  have equal := same.read M locals (by
    change ConstantInformation.sameJudgment < LogicRange.judgmentCount
    decide +kernel) (by kernel_rfl)
  exact ⟨_,_,_,by rw [Scope.write],by rw [Scope.write],eq,HeadInstantiation.constant_step declaration equal⟩

/-- Where an ordinary sublibrary suffices the reference derivation
can be recovered from the selected answer in that smaller library. -/
def Local (M : Places N) (old : Library N) (env : Scope (Names N) Ω)
    (hs : Facts Judged (Names N) Ω) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (Γ : List LocalDecl) (x y A : Expr) :=
  ∃ used D, (∀ e ∈ used, e ∈ old) ∧ OrdinaryLibrary.Supplies M D used ∧
    LocalJudgments.Context D U Γ (LevelAgreement.written noParameters M hs) ∧
    ConstantTable.Available D t s ∧ Spelled env x y A fun a b T =>
      Written M D U Γ.length a x ∧ Written M D U Γ.length b y ∧
        Written M D U Γ.length T A ∧ Answer used hs a b T

theorem Local.recover (locals : Locals hs) (ok : Local M old env hs t U s Γ x y A) :
    Compared old env hs x y A ∧ Revision.Derives t U s Γ x y A := by
  obtain ⟨_,_,keep,supply,ctx,available,a,b,T,ea,eb,eT,ra,rb,rT,res⟩ := ok
  have src := SelectedSpine.reuse keep (res.derived M locals)
  have checked := res.comparison supply locals ctx
  exact ⟨⟨a,b,T,ea,eb,eT,src⟩,checked.at_terms ra rb rT t s available⟩

theorem Compared.weaken (h : Compared small env hs x y A) (keep : ∀ e ∈ small, e ∈ old) :
    Compared old env hs x y A := by
  obtain ⟨_,_,_,l,r,w,p⟩ := h
  exact ⟨_,_,_,l,r,w,SelectedSpine.reuse keep p⟩

theorem Compared.receive (M : Places N) (F : Host N) (h : Compared old env hs x y A) :
    Spelled env x y A (fun l r T => Selected F (Issued old) ⟨Ω,hs,convert l r T⟩) := by
  obtain ⟨_,_,_,l,r,w,p⟩ := h
  exact ⟨_,_,_,l,r,w,ContextualAnswer.run M F p⟩

theorem Compared.at_sort (h : Compared old env hs x y (.sort u)) :
    ∃ l r, env.write x = some l ∧ env.write y = some r ∧
      From (Issued old) ⟨Ω,hs,convert l r (sortAt noSorts (env.universeAt u))⟩ := by
  obtain ⟨_,_,_,l,r,w,p⟩ := h
  rw [Scope.write] at w
  cases w
  exact ⟨_,_,l,r,p⟩

theorem Compared.app (fn : Compared old env hs x y (.forallE A B))
    (arg : Compared old env hs a c A) :
    Compared old env hs (.app x a) (.app y c) (B.inst a) := by
  obtain ⟨_,_,_,l,r,w,p⟩ := fn
  obtain ⟨_,_,_,i,k,v,q⟩ := arg
  obtain ⟨_,_,dom,read,rfl⟩ := EveryProduct.written_field.mp w
  obtain rfl := Option.some.inj (v.symm.trans dom)
  refine ⟨_,_,_,?_,?_,ScopeSubstitution.plug read i,
    ApplicationJudgment.derive (pageOf logicText).derivesBy_closed p q⟩
  · rw [Scope.write,l,i]; rfl
  · rw [Scope.write,r,k]; rfl

theorem Compared.change (types : Compared old env hs A B (.sort u))
    (body : Compared old env hs x y A) :
    Compared old env hs x y B := by
  obtain ⟨_,_,a,b,p⟩ := types.at_sort
  obtain ⟨_,_,_,l,r,w,q⟩ := body
  obtain rfl := Option.some.inj (a.symm.trans w)
  exact ⟨_,_,_,l,r,b,FieldSorting.change_type (pageOf logicText).derivesBy_closed p q⟩

/-- Only use a body with the exact domain the outer comparison spells. -/
def Under (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (A x y B : Expr) :=
  ∃ d, env.write A = some d ∧ Compared old env.push (inside hs d) x y B

theorem Under.at_term {d : TermAt N Ω} (p : Under old env hs A x y B) (read : env.write A = some d) :
    Compared old env.push (inside hs d) x y B := by
  obtain ⟨_,w,h⟩ := p
  obtain rfl := Option.some.inj (read.symm.trans w)
  exact h

theorem Compared.abstracted (dom : Compared old env hs A A' (.sort u))
    (body : Under old env hs A x y B) :
    Compared old env hs (.lam A x) (.lam A' y) (.forallE A B) := by
  obtain ⟨_,_,a,b,p⟩ := dom.at_sort
  obtain ⟨_,_,_,l,r,w,q⟩ := body.at_term a
  refine ⟨_,_,_,?_,?_,?_,BinderDischarge.abstracted (pageOf logicText).derivesBy_closed p q⟩
  · rw [Scope.write,a,l]; rfl
  · rw [Scope.write,b,r]; rfl
  · rw [Scope.write,a,w]; rfl

theorem Compared.cut (dom : Compared old env hs A A (.sort u))
    (body : Under old env hs A x y B) (arg : Compared old env hs a a A) :
    Compared old env hs (x.inst a) (y.inst a) (B.inst a) := by
  obtain ⟨_,_,d,d',p⟩ := dom.at_sort
  obtain rfl := Option.some.inj (d.symm.trans d')
  obtain ⟨_,_,_,l,r,w,q⟩ := body.at_term d
  obtain ⟨_,_,_,i,k,v,h⟩ := arg
  obtain rfl := Option.some.inj (d.symm.trans v)
  obtain rfl := Option.some.inj (i.symm.trans k)
  exact ⟨_,_,_,ScopeSubstitution.plug l i,ScopeSubstitution.plug r i,ScopeSubstitution.plug w i,
    BinderDischarge.cut (pageOf logicText).derivesBy_closed p q h⟩

theorem Compared.congruence (dom : Compared old env hs A A (.sort u))
    (family : Under old env hs A B B (.sort v)) (body : Under old env hs A x y B)
    (args : Compared old env hs a c A) :
    Compared old env hs (x.inst a) (y.inst c) (B.inst a) := by
  obtain ⟨_,_,d,d',p⟩ := dom.at_sort
  obtain rfl := Option.some.inj (d.symm.trans d')
  obtain ⟨_,_,_,l,r,w,q⟩ := body.at_term d
  obtain ⟨_,_,i,j,h⟩ := (family.at_term d).at_sort
  obtain rfl := Option.some.inj (w.symm.trans i)
  obtain rfl := Option.some.inj (w.symm.trans j)
  obtain ⟨_,_,_,f,g,u',arg⟩ := args
  obtain rfl := Option.some.inj (d.symm.trans u')
  exact ⟨_,_,_,ScopeSubstitution.plug l f,ScopeSubstitution.plug r g,ScopeSubstitution.plug w f,
    BinderDischarge.congruence (pageOf logicText).derivesBy_closed (v := env.universeAt v) p h q arg⟩

/-- Start with the universe parameters, then extend the two contexts
together. No local fact arrives from an independent lookup table. -/
inductive Aligned (N : Type) : {Ω : List (Ty H Empty)} → Scope (Names N) Ω →
    Facts Judged (Names N) Ω → List LocalDecl → Prop where
  | start {n} {base : Scope (Names N) (Ordinary.params n)} :
      (∀ i, base.localAt i = none) → Aligned N base (Ordinary.context N n) []
  | bind {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
      {Γ : List LocalDecl} {A : Expr} {a : TermAt N Ω} :
      Aligned N env hs Γ → env.write A = some a →
      Aligned N env.push (inside hs a) (.cdecl A :: Γ)
  | letE {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
      {Γ : List LocalDecl} {A v : Expr} {a w : TermAt N Ω} :
      Aligned N env hs Γ → env.write A = some a → env.write v = some w →
      Aligned N env.push (letFacts hs a w) (.ldecl A v :: Γ)

theorem Aligned.locals (ok : Aligned N env hs Γ) : Locals hs := by
  induction ok with
  | start => exact ContextualAssumptions.initial _ _
  | bind _ _ ih => exact ih.inside _
  | letE _ _ _ ih => exact ih.letE _ _

theorem Aligned.outside (ok : Aligned N env hs Γ) {i : Nat} (high : Γ.length ≤ i) :
    env.localAt i = none := by
  induction ok generalizing i with
  | start empty => exact empty i
  | bind _ _ ih | letE _ _ _ ih =>
    cases i with
    | zero => cases high
    | succ i =>
      simp only [Scope.push,ih (Nat.le_of_succ_le_succ high),Option.map_none]

theorem Aligned.lookup (ok : Aligned N env hs Γ) {i : Nat} (seen : Spec.LocalTyLookup Γ i A) :
    ∃ a b, env.localAt i = some a ∧ env.write A = some b ∧ Elimination.bindsAt noSorts a b ∈ hs := by
  induction seen generalizing Ω with
  | zeroC =>
    cases ok with
    | bind _ ty => exact ⟨_,_,rfl,ArithmeticContext.lift ty,List.mem_cons_self⟩
  | zeroL =>
    cases ok with
    | letE _ ty _ =>
      exact ⟨_,_,rfl,ArithmeticContext.lift ty,List.mem_cons_of_mem _ List.mem_cons_self⟩
  | succ _ ih =>
    cases ok with
    | bind prior _ =>
      obtain ⟨a,b,slot,read,here⟩ := ih prior
      exact ⟨under a,_,by simp only [Scope.push,slot,Option.map_some],ArithmeticContext.lift read,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,here,rfl⟩)⟩
    | letE prior _ _ =>
      obtain ⟨a,b,slot,read,here⟩ := ih prior
      exact ⟨under a,_,by simp only [Scope.push,slot,Option.map_some],ArithmeticContext.lift read,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,here,rfl⟩))⟩

theorem Aligned.value (ok : Aligned N env hs Γ) {i : Nat} (seen : Spec.LocalValLookup Γ i x A) :
    ∃ a v b, env.localAt i = some a ∧ env.write x = some v ∧ env.write A = some b ∧
      ContextualAssumptions.valueAt noSorts a v b ∈ hs := by
  induction seen generalizing Ω with
  | zero =>
    cases ok with
    | letE _ ty val =>
      exact ⟨_,_,_,rfl,ArithmeticContext.lift val,ArithmeticContext.lift ty,List.mem_cons_self⟩
  | succ _ ih =>
    cases ok with
    | bind prior _ =>
      obtain ⟨a,v,b,slot,val,ty,here⟩ := ih prior
      exact ⟨under a,_,_,by simp only [Scope.push,slot,Option.map_some],
        ArithmeticContext.lift val,ArithmeticContext.lift ty,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,here,rfl⟩)⟩
    | letE prior _ _ =>
      obtain ⟨a,v,b,slot,val,ty,here⟩ := ih prior
      exact ⟨under a,_,_,by simp only [Scope.push,slot,Option.map_some],
        ArithmeticContext.lift val,ArithmeticContext.lift ty,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,here,rfl⟩))⟩

theorem Aligned.atLet (ok : Aligned N env hs Γ) {i : Nat} (seen : Spec.LocalValLookup Γ i x A) :
    Compared old env hs (.bvar i) x A := by
  obtain ⟨_,_,_,slot,val,ty,member⟩ := ok.value seen
  exact ⟨_,_,_,by rw [Scope.write,slot],val,ty,
    ScopedConversion.lookup (pageOf logicText).derivesBy_closed member⟩

theorem Aligned.variableAt (ok : Aligned N env hs Γ) {i : Nat} (seen : Spec.LocalTyLookup Γ i A) :
    Compared old env hs (.bvar i) (.bvar i) A := by
  obtain ⟨_,_,slot,w,member⟩ := ok.lookup seen
  exact ⟨_,_,_,by rw [Scope.write,slot],by rw [Scope.write,slot],w,LocalBinding.lookup member⟩

theorem Aligned.no_escape (ok : Aligned N env hs Γ) {i : Nat} (high : Γ.length ≤ i) :
    ¬ Compared old env hs (.bvar i) y A := by
  rintro ⟨_,_,_,left,_⟩
  rw [Scope.write,ok.outside high] at left
  cases left

theorem Compared.product (dom : Compared old env hs A A' (.sort u))
    (body : Under old env hs A x y (.sort v))
    (levels : env.universeAt (.imax u v) =
      ProjectionInputs.productAt noSorts (env.universeAt u) (env.universeAt v)) :
    Compared old env hs (.forallE A x) (.forallE A' y) (.sort (.imax u v)) := by
  obtain ⟨_,_,a,b,p⟩ := dom.at_sort
  obtain ⟨_,_,l,r,q⟩ := (body.at_term a).at_sort
  refine ⟨_,_,_,?_,?_,?_,ProductJudgment.derive (pageOf logicText).derivesBy_closed
    (v := env.universeAt v) p q⟩
  · rw [Scope.write,a,l]; rfl
  · rw [Scope.write,b,r]; rfl
  · rw [Scope.write,levels]

theorem Compared.eta (fn : Compared old env hs x x (.forallE A B)) :
    Compared old env hs (.lam A (.app x.lift (.bvar 0))) x (.forallE A B) := by
  obtain ⟨_,_,_,l,r,w,p⟩ := fn
  obtain rfl := Option.some.inj (l.symm.trans r)
  obtain ⟨_,_,a,_,rfl⟩ := EveryProduct.written_field.mp w
  refine ⟨_,_,_,?_,l,w,ScopedConversion.expand (pageOf logicText).derivesBy_closed p⟩
  rw [Scope.write,a,ScopeShift.apply_fresh l]
  rfl

theorem Compared.proofIrrel (atZero : env.universeAt .zero = UnseenValues.zeroAt noSorts)
    (p : Compared old env hs A A (.sort .zero)) (h : Compared old env hs x x A)
    (k : Compared old env hs y y A) : Compared old env hs x y A := by
  obtain ⟨_,_,a,b,formation⟩ := p.at_sort
  obtain rfl := Option.some.inj (a.symm.trans b)
  rw [atZero] at formation
  obtain ⟨_,_,_,l,l',c,left⟩ := h
  obtain ⟨_,_,_,r,r',d,right⟩ := k
  obtain rfl := Option.some.inj (l.symm.trans l')
  obtain rfl := Option.some.inj (r.symm.trans r')
  obtain rfl := Option.some.inj (a.symm.trans c)
  obtain rfl := Option.some.inj (a.symm.trans d)
  exact ⟨_,_,_,l,r,a,ScopedConversion.proofIrrel (pageOf logicText).derivesBy_closed formation left right⟩

/-- The value and the domain of the left definition are precisely
the observations in force during the open comparison. -/
theorem Compared.bind {d w : TermAt N Ω} (ty : env.write A = some d) (value : env.write a = some w)
    (dom : Compared old env hs A A' (.sort u)) (val : Compared old env hs a c A)
    (body : Compared old env.push (letFacts hs d w) x y B) :
    Compared old env hs (.letE A a x) (.letE A' c y) (B.inst a) := by
  obtain ⟨_,_,l,r,formation⟩ := dom.at_sort
  obtain ⟨_,_,_,i,k,v,values⟩ := val
  obtain ⟨_,_,_,b,e,t,terms⟩ := body
  obtain rfl := Option.some.inj (ty.symm.trans l)
  obtain rfl := Option.some.inj (ty.symm.trans v)
  obtain rfl := Option.some.inj (value.symm.trans i)
  refine ⟨_,_,_,?_,?_,ScopeSubstitution.plug t value,
    ScopedConversion.bind (pageOf logicText).derivesBy_closed formation values terms⟩
  · rw [Scope.write,ty,value,b]; rfl
  · rw [Scope.write,r,k,e]; rfl

theorem Compared.zeta {d w : TermAt N Ω} (ty : env.write A = some d) (value : env.write a = some w)
    (val : Compared old env hs a a A) (body : Compared old env.push (letFacts hs d w) x x B) :
    Compared old env hs (.letE A a x) (x.inst a) (B.inst a) := by
  obtain ⟨_,_,_,i,k,v,values⟩ := val
  obtain ⟨_,_,_,b,e,t,terms⟩ := body
  obtain rfl := Option.some.inj (ty.symm.trans v)
  obtain rfl := Option.some.inj (value.symm.trans i)
  obtain rfl := Option.some.inj (value.symm.trans k)
  obtain rfl := Option.some.inj (b.symm.trans e)
  refine ⟨_,_,_,?_,ScopeSubstitution.plug b value,ScopeSubstitution.plug t value,
    ScopedConversion.reduce (pageOf logicText).derivesBy_closed values terms⟩
  rw [Scope.write,ty,value,b]; rfl

end

end MixedAnswers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
