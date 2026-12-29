module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticContext
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdditionImport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DecisionReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Order and equality over independently contributed expressions

The result type and the two answers may depend on the receiver's context. Each open equation can use its own selection of earlier declarations. A caller supplies the two arguments independently.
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

namespace RelationImport

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert)
open Arithmetic (digits Statement Written numeral Operation)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open MixedAnswers (Observation Compared Spelled Aligned)
open IndependentWitnesses (Piece)
open SelectedSpine (Host TermAt)
open Spec (Revision LocalDecl Expr)
open Spec.Revision (Theory)
open Spec.Revision.LiteralFunctions
open Spec.NatLitArith (natE litE zeroE succE binTy)
open _root_.Lean (DefinitionSafety)
open NumericReading (numeralsAt computesAt numeralAt appliedAt)
open NumericImport (Family Installed natural zero successor)
open Elimination (inside)
open AppliedFamily (appAt)
open RelationReading (Relation test bothZero rightSucc leftSucc cancel)
open ArithmeticContext (app lift written_before)
open AdditionImport (at_terms)

variable {N : Type} {t : Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {s : DefinitionSafety} {x y f g : Expr}
    {env : Scope (Names N) Ω} {h : T (Names N) Ω head} {M : Places N}
    {d : T (Names N) Ω digits} {m n : Nat} {fn arg : TermAt N Ω} {r : Relation} {R yes no : Expr} {rel positive negative : TermAt N Ω}

noncomputable section

structure Plan (M : Places N) (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (r : Relation) (f R yes no : Expr) : Prop where
  signature : Piece M old t U s env hs Γ f f (relationType R)
  zz : Piece M old t U s env hs Γ (apply₂ f zeroE zeroE) yes R
  zs : Piece M old t U s env.push (inside hs (natural env))
    (.cdecl natE::Γ) (apply₂ f.lift zeroE (succE (.bvar 0))) (r.atZero yes no).lift R.lift
  sz : Piece M old t U s env.push (inside hs (natural env))
    (.cdecl natE::Γ) (apply₂ f.lift (succE (.bvar 0)) zeroE) no.lift R.lift
  ss : Piece M old t U s env.push.push (inside (inside hs (natural env)) (under (natural env)))
    (.cdecl natE::.cdecl natE::Γ)
    (apply₂ f.lift.lift (succE (.bvar 1)) (succE (.bvar 0))) (current f) R.lift.lift

/-- All four comparisons are made in the same context or genuine
extensions of it. Both result expressions have to come from the
original scope, even when only one occurs outside a binder. -/
theorem formation (plan : Plan M old t U s env hs Γ r f R yes no) (ok : Aligned N env hs Γ)
    (family : Family old env hs h) :
    ∃ fn rel positive negative,
      env.write f = some fn ∧ env.write R = some rel ∧ env.write yes = some positive ∧
      env.write no = some negative ∧
      From (Issued old) ⟨Ω,hs,computesAt noSorts h (test r rel positive negative) fn⟩ ∧
      Cases t U s Γ f R yes (r.atZero yes no) no := by
  obtain ⟨⟨fn,_,_,mapped,_⟩,typed⟩ := plan.signature.assemble ok
  have one := ok.bind (A := natE) (a := natural env) rfl
  have two := one.bind (A := natE) (a := under (natural env)) rfl
  obtain ⟨zz,a⟩ := plan.zz.assemble ok
  obtain ⟨zs,b⟩ := plan.zs.assemble one
  obtain ⟨sz,c⟩ := plan.sz.assemble one
  obtain ⟨ss,d⟩ := plan.ss.assemble two
  obtain ⟨positive,rel,wyes,wR⟩ : ∃ v u, env.write yes = some v ∧ env.write R = some u := by
    obtain ⟨_,_,_,_,i,j,_⟩ := zz
    exact ⟨_,_,i,j⟩
  obtain ⟨negative,wno⟩ : ∃ v, env.write no = some v := by
    obtain ⟨_,_,_,_,i,_⟩ := sz
    obtain ⟨_,result,_⟩ := written_before i
    exact ⟨_,result⟩
  have high := lift (lift mapped)
  refine ⟨fn,rel,positive,negative,mapped,wR,wyes,wno,?_,typed,a,b,c,d⟩
  refine RelationReading.form r (family.natural_numbers M ok.locals)
    (at_terms zz (app (app mapped rfl) rfl) wyes wR) ?_
    (at_terms sz (app (app (lift mapped) rfl) rfl) (lift wno) (lift wR)) ?_
  · cases r
    · exact at_terms zs (app (app (lift mapped) rfl) rfl) (lift wno) (lift wR)
    · exact at_terms zs (app (app (lift mapped) rfl) rfl) (lift wyes) (lift wR)
  · exact at_terms ss (app (app high rfl) rfl) (app (app high rfl) rfl) (lift (lift wR))

theorem typed (ok : Basis t U s Γ) (law : Cases t U s Γ f R yes (r.atZero yes no) no)
    (m n : Nat) :
    Revision.Derives t U s Γ (call f m n) (if r.ask m n then yes else no) R := by
  cases r
  · exact equality ok law m n
  · exact order ok law m n

theorem congruent (fn : Compared old env hs f f (relationType R))
    (left : Compared old env hs x (litE m) natE) (right : Compared old env hs y (litE n) natE) :
    Compared old env hs (apply₂ f x y) (call f m n) R := by
  have first := fn.app left
  change Compared _ _ _ _ _ (.forallE natE (R.lift.lift.inst x 1)) at first
  have same : R.lift.lift.inst x 1 = R.lift := by
    unfold Expr.lift
    rw [Expr.liftN_liftN_merge R 1 1 0 0 (by decide) (by decide)]
    exact Expr.inst_liftN_gap R x 1 0 1 (by decide) (by decide)
  rw [same] at first
  have second := first.app right
  rwa [Expr.inst_lift_self] at second

theorem evaluated (M : Places N) (ok : Aligned N env hs Γ) (family : Family old env hs h)
    (wf : env.write f = some fn) (wR : env.write R = some rel)
    (wy : env.write yes = some positive) (wn : env.write no = some negative)
    (law : From (Issued old)
      ⟨Ω,hs,computesAt noSorts h (test r rel positive negative) fn⟩) (m n : Nat) :
    Compared old env hs (call f m n) (if r.ask m n then yes else no) R := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have lower (x y : Nat) (lt : x < y) : From (Issued old)
      ⟨Ω,hs,(Statement.less (numeral x) (numeral y)).judgment⟩ :=
    (Ordinary.from_iff C _).mpr ((Arithmetic.derives_iff_holds noParameters M C
      NumericConversion.published (NumericConversion.localFacts ok.locals) (.less x y)).mpr lt)
  have l := family.call wf m n
  cases r
  · change Compared _ _ _ _ (if Nat.beq m n then _ else _) _
    rcases Nat.lt_trichotomy m n with lo|eq|hi
    · have diff : Nat.beq m n = false := Bool.eq_false_iff.mpr (fun z => Nat.ne_of_lt lo (Nat.eq_of_beq_eq_true z))
      rw [diff,ite_eq_right (by decide : ¬ false = true)]
      exact ⟨_,_,_,l,wn,wR,DecisionReading.different .smaller law (lower m n lo)⟩
    · subst n
      rw [Nat.beq_refl m,ite_eq_left rfl]
      exact ⟨_,_,_,l,wy,wR,DecisionReading.same law (numeral m)⟩
    · have diff : Nat.beq m n = false := Bool.eq_false_iff.mpr (fun z => Nat.ne_of_gt hi (Nat.eq_of_beq_eq_true z))
      rw [diff,ite_eq_right (by decide : ¬ false = true)]
      exact ⟨_,_,_,l,wn,wR,DecisionReading.different .larger law (lower n m hi)⟩
  · change Compared _ _ _ _ (if Nat.ble m n then _ else _) _
    by_cases small : m ≤ n
    · rw [Nat.ble_eq.mpr small,ite_eq_left rfl]
      obtain ⟨difference,proof⟩ := (NumericAnswers.canonical_le noParameters M C NumericConversion.published
        (NumericConversion.localFacts ok.locals) m n).mpr small
      exact ⟨_,_,_,l,wy,wR,DecisionReading.at_most (d := difference) law ((Ordinary.from_iff C _).mpr proof)⟩
    · rw [ite_eq_right (fun same => small (Nat.ble_eq.mp same))]
      exact ⟨_,_,_,l,wn,wR,DecisionReading.different .above law (lower n m (Nat.lt_of_not_ge small))⟩

theorem decide_call (plan : Plan M old t U s env hs Γ r f R yes no) (ok : Aligned N env hs Γ)
    (family : Family old env hs h) (installed : Installed t)
    (left : Piece M old t U s env hs Γ x (litE m) natE)
    (right : Piece M old t U s env hs Γ y (litE n) natE) :
    let a := if r.ask m n then yes else no
    Compared old env hs (apply₂ f x y) a R ∧ Revision.Derives t U s Γ (apply₂ f x y) a R := by
  obtain ⟨_,_,_,_,wf,wR,wy,wn,source,law⟩ := formation plan ok family
  obtain ⟨a,p⟩ := left.assemble ok
  obtain ⟨b,v⟩ := right.assemble ok
  exact ⟨MixedTransport.transitive (congruent (plan.signature.assemble ok).1 a b)
      (evaluated M ok family wf wR wy wn source m n),
    .trans (case_congr law.typed p v) (typed installed.basis law m n)⟩

end

end RelationImport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
