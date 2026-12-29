module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicReconstruction

/-!
# Elimination at the one-member exceptions

An empty column or a single eta-enabled constructor can justify
large elimination at an open level. For the K case the unique
constructor has no fields. Its indices were printed outside the
fresh former, so its result is a genuine application of that former
to older expressions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open FieldIndices (Scope)
open Articles (Judged)
open Files (Names Issued)
open Ordinary (From)
open GuardedPremises (Facts)
open UnseenValues (expr level sameLevel)
open Elimination (inside under ask whereAt)
open EquationPermission (policy)
open InductiveFiles (Family)
open FormationSpine (Header wrap)
open Determined (Telescope)
open ScopedConstructors (readFields)
open SelectedSpine (TermAt)
open FamilyIndices (outside)
open DeclarationOrder (Library)

namespace FamilyReading

noncomputable section

inductive Exception (ty : InductiveType) (tag : Option Bool) (a : Features) : Prop
  | empty : a.k = false → a.impredicative = false → a.large = true →
      ty.ctors = [] → tag = none → Exception ty tag a
  | record : a.k = false → a.impredicative = false → a.large = true →
      ty.ctors.length = 1 → tag = some true → Exception ty tag a
  | index {c : Spec.Constructor} : a.k = true → ty.ctors = [c] → c.fields = [] → Exception ty tag a

variable {N : Type} {Ω Δ : List (Ty H Empty)} {old : Library N}
    {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω} {l : T (Names N) Ω level}
    {d : InductDecl} {ty : InductiveType} {tag : Option Bool} {a : Features}
    {ys : List Expr} {args : List (TermAt N (expr :: Ω))}

def contents (h : Header (Names N) Ω Δ) (ms : List (Family (Names N) Δ)) :=
  wrap h (whereAt noSorts (ConstructorLookup.tableOfRows (ms.map Family.row)))

theorem older_indices
    (read : List.Forall₂ (fun e t => (outside env).write e = some t) ys args)
    {f : TermAt N (expr :: Ω)}
    (prior : From (Issued old) ⟨Ω,hs,AppliedFamily.ask f⟩) :
    From (Issued old) ⟨Ω,hs,AppliedFamily.ask (Returned.indices f args)⟩ := by
  induction read generalizing f with
  | nil => exact prior
  | cons first _ ih =>
    rw [FamilyIndices.outside_write] at first
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp first
    exact ih ((AppliedFamily.introduces (pageOf logicText).derivesBy_closed).next prior)

theorem Exception.terminal (reason : Exception ty tag a) (t : TermAt N Ω)
    {cs : List (Telescope (Names N) (expr :: Ω))}
    (input : List.Forall₂ (fun (c : Spec.Constructor) ts =>
      readFields c.ret (outside env) [.zero] c.fields = some ts) ty.ctors cs)
    (zero : a.k = true → From (Issued old) ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩) :
    From (Issued old) ⟨Ω,hs,ask l (contents (.former t .stop) [⟨.zero,tag,cs⟩]) (policy .v438 a)⟩ := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  cases reason with
  | empty off bounded large none unmarked =>
    rw [none] at input
    cases input
    subst tag
    simp only [policy,EquationPermission.kind,EquationPermission.annotate,
      off,bounded,large,Bool.false_eq_true,↓reduceIte]
    exact Elimination.introduces closed (.void false)
  | record off bounded large single marked =>
    have size := input.length_eq.symm.trans single
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp size
    subst tag
    simp only [policy,EquationPermission.kind,EquationPermission.annotate,
      off,bounded,large,Bool.false_eq_true,↓reduceIte]
    exact Elimination.introduces closed .expand
  | @index c on unique noFields =>
    rw [unique] at input
    cases input with
    | cons first rest =>
      cases rest
      rw [noFields,readFields,Option.map_eq_some_iff] at first
      obtain ⟨xs,read,rfl⟩ := first
      have applied := older_indices (hs := hs) (ScopedConstructors.aligned read)
        (AppliedFamily.introduces closed).root
      let g := Returned.indices (.var .zero) xs
      have single := Elimination.introduces closed (Elimination.Requires.constant
        (t := t) (e := EquationPermission.kind a) (c := g) (zero on) applied)
      rw [policy,ite_eq_left on]
      cases tag with
      | none => exact single
      | some b =>
        cases b
        · exact Elimination.introduces closed (.structureK (w := ConstructorLookup.flag false) single)
        · exact Elimination.introduces closed (.structureK (w := ConstructorLookup.flag true) single)

variable {h : Header (Names N) Ω Δ} {ms : List (Family (Names N) Δ)}
    {ps : List Expr} {mark : Nat → Option Bool}

theorem Exception.applies (reason : Exception ty (mark 0) a) (only : d.types = [ty])
    (encoded : PublicHeader.write env ps [ty] = some ⟨Δ,h⟩)
    (members : MemberRendering.rows (HeaderScope.push h env) (HeaderScope.owners h) mark d = some ms)
    (zero : a.k = true → From (Issued old) ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩) :
    From (Issued old) ⟨Ω,hs,ask l (contents h ms) (policy .v438 a)⟩ := by
  induction ps generalizing Ω Δ with
  | nil =>
    rw [PublicHeader.write,PublicHeader.formers] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨t,_,⟨_,_⟩,remaining,eq⟩ := encoded
    cases eq
    rw [PublicHeader.formers] at remaining
    cases remaining
    have read := MemberRendering.rows_iff.mp members
    rw [only,List.zipIdx_cons,List.zipIdx_nil] at read
    cases read with
    | @cons _ m _ _ first rest =>
      cases rest
      obtain ⟨owner,tag,ctors⟩ := first
      cases m with
      | mk x b cs =>
        change some (.zero : Mettapedia.OSLF.Binding.Var (expr :: Ω) expr) = some x at owner
        change b = mark 0 at tag
        obtain rfl := Option.some.inj owner
        subst b
        exact reason.terminal t ctors zero
  | cons A ps ih =>
    rw [PublicHeader.write] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨w,_,⟨_,tail⟩,atTail,eq⟩ := encoded
    cases eq
    have use := ih (h := tail) (env := env.push) (l := under l) (hs := inside hs w)
      atTail members (fun on => Substitutive.more (MixedTransport.move old)
        (Substitutive.weaken (MixedTransport.move old) [expr] (zero on)) (fun _ m => .tail _ m))
    rw [← policy_under] at use
    exact Elimination.introduces (pageOf logicText).derivesBy_closed (.parameter use)

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
