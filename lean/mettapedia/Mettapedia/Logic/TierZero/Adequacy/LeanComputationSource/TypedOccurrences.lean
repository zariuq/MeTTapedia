module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IssuedOccurrences
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications

/-!
# Names of typed terms with generated constant heads

The directory may use a fallback name for a malformed universe
vector. Only a genuine typed use of a constant is required to name
an issued declaration. Structural generation supplies this evidence
for each subterm, including the annotation and the value of a let.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (T)
open Files (Names)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name DefinitionSafety)

namespace PrintedNames

noncomputable section

open IndependentWitnesses (Entry)
open TypeGeneration (Generation)
open ReadbackTerms (Entered)

structure Supported {N : Type} {Ω : List (Ty H Empty)} (past : List N)
    (t : Theory) (U : Nat) (s : DefinitionSafety) (env : Scope (Names N) Ω) : Prop where
  bound : ∀ i w, env.localAt i = some w → used w = []
  level : ∀ l, used (env.universeAt l) = []
  name : ∀ ⦃n ls ci⦄, Entry t U s n ls ls ci → used (env.constantAt n ls) ⊆ past
  field : ∀ ⦃n⦄, t.allow Features.projections n = true →
    used (env.recordAt n).1 ⊆ past ∧ used (env.recordAt n).2 = []
  number : t.visible.lookup natName = some natInductInfo →
    ∀ n, used (env.literalAt (.natVal n)) ⊆ past
  text : t.revision = .v436 → (∃ ci, t.visible.lookup stringName = some ci ∧ constAllowed s ci) →
    ∀ v, used (env.literalAt (.strVal v)) ⊆ past

variable {N : Type} {Ω : List (Ty H Empty)} {past : List N} {env : Scope (Names N) Ω}
    {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {t : Theory}
    {P : Name → Prop} {x y A : Expr} {w : T (Names N) Ω expr}

theorem Supported.bind (ready : Supported past t U s env) :
    Supported past t U s env.push where
  bound := by
    intro i word hit
    cases i with
    | zero => cases hit; rfl
    | succ i =>
      obtain ⟨v,present,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact (shift _).trans (ready.bound _ _ present)
  level l := (shift _).trans (ready.level l)
  name _ _ _ hit := by rw [Scope.push,shift]; exact ready.name hit
  field _ hit := by
    simp only [Scope.push,shift]
    exact ready.field hit
  number hit n := by rw [Scope.push,shift]; exact ready.number hit n
  text version hit v := by rw [Scope.push,shift]; exact ready.text version hit v

private theorem empty_support {xs : List N} (free : xs = []) : xs ⊆ past := by
  rw [free]
  exact List.nil_subset _

theorem Supported.typed (ready : Supported past t U s env) (ok : Generation t s)
    (ctx : Entered .introduced U P t s Γ)
    (d : Revision.Derives t U s Γ x x A) (read : env.write x = some w) : used w ⊆ past := by
  induction x generalizing Ω Γ A with
  | bvar =>
    rw [ready.bound _ _ read]
    exact List.nil_subset _
  | sort l =>
    rw [Scope.write] at read
    cases read
    exact List.append_subset.mpr ⟨empty_support (ready.level l),List.nil_subset _⟩
  | const n ls =>
    rw [Scope.write] at read
    cases read
    obtain ⟨_,shape,_⟩ := (ok.recover ctx d).1
    cases shape with
    | constant hit safe scope _ valid size eq =>
      exact List.append_subset.mpr ⟨ready.name ⟨hit,safe,scope,valid,valid,eq.length_eq.symm.trans size,
        ReferenceConversion.reflexive _⟩,List.nil_subset _⟩
  | lit l =>
    rw [Scope.write] at read
    cases read
    obtain ⟨_,shape,_⟩ := (ok.recover ctx d).1
    cases shape with
    | number n hit => exact List.append_subset.mpr ⟨ready.number hit n,List.nil_subset _⟩
    | text v rev hit => exact List.append_subset.mpr ⟨ready.text rev hit v,List.nil_subset _⟩
  | app _ _ a b =>
    rw [Scope.write] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,left,_,right,rfl⟩ := read
    obtain ⟨_,_,fn,arg,_⟩ := ok.application ctx d
    exact List.append_subset.mpr ⟨a ready ctx fn left,List.append_subset.mpr
      ⟨b ready ctx arg right,List.nil_subset _⟩⟩
  | lam _ _ a b | forallE _ _ a b =>
    rw [Scope.write] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,left,_,right,rfl⟩ := read
    obtain ⟨_,shape,path⟩ := (ok.recover ctx d).1
    clear path
    cases shape
    rename_i dom body
    exact List.append_subset.mpr ⟨a ready ctx dom left,
      List.append_subset.mpr ⟨b ready.bind (.formed ctx dom) body right,List.nil_subset _⟩⟩
  | letE _ _ _ a b c =>
    rw [Scope.write] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,left,_,mid,_,right,rfl⟩ := read
    obtain ⟨_,shape,_⟩ := (ok.recover ctx d).1
    cases shape with
    | define dom val body =>
      exact List.append_subset.mpr ⟨b ready ctx val mid,List.append_subset.mpr
        ⟨a ready ctx dom left,List.append_subset.mpr
          ⟨c ready.bind (.defined ctx val) body right,List.nil_subset _⟩⟩⟩
  | proj n i _ ih =>
    rw [Scope.write] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,obj,rfl⟩ := read
    obtain ⟨_,_,pick,_⟩ := ok.projection ctx d
    have present := ih ready ctx pick.subject obj
    obtain ⟨_,view,_⟩ := pick
    cases view with
    | read grant =>
      obtain ⟨name,index⟩ := ready.field grant
      exact List.append_subset.mpr ⟨name,List.append_subset.mpr ⟨empty_support index,
        List.append_subset.mpr ⟨empty_support (position (N := N) (Γ := Ω) i),
          List.append_subset.mpr ⟨present,List.nil_subset _⟩⟩⟩⟩

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
