module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessRules

/-! # Source authority for named BETA and selected AXIOM

A name row has its own source spelling and a typed canonical handle. All
edges and canonical residents can be inspected before asking for a BETA.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

structure NameCell (v : Vocabulary) (g : Graph) (i : Id) (key : NamedKey) (src : SourceTerm) where
  id : Id
  row : g.named[i]? = some ⟨key,id⟩
  term : CanonicalTerm
  source : term.term = src.toDB []
  resident : Resident v g id term

inductive NamedLayout (v : Vocabulary) (g : Graph) : Id → SourceTerm → Prop
  | var {n ty d i} (t : TypeAt v g d ty) (c : NameCell v g i (.var n d) (.var n ty)) :
      NamedLayout v g i (.var n ty)
  | const {k sym t ty i} (find : v.constants.findIdx? (Const.same · sym) = some k)
      (d : TypeAt v g t ty) (c : NameCell v g i (.const k t) (.const sym ty)) : NamedLayout v g i (.const sym ty)
  | app {i f x ft at'} (l : NamedLayout v g f ft) (r : NamedLayout v g x at')
      (c : NameCell v g i (.app f x) (.app ft at')) : NamedLayout v g i (.app ft at')
  | abs {i n t ty b body} (d : TypeAt v g t ty) (l : NamedLayout v g b body)
      (c : NameCell v g i (.abs n t b) (.abs n ty body)) : NamedLayout v g i (.abs n ty body)

theorem NamedLayout.cell {v g i t} (n : NamedLayout v g i t) : ∃ k, Nonempty (NameCell v g i k t) := by
  cases n <;> exact ⟨_,⟨by assumption⟩⟩

private theorem redexShape {s : SourceTerm} (valid : TrivialBetaRedex s) :
    ∃ n ty b, s = .app (.abs n ty b) (.var n ty) := by
  cases s <;> try contradiction
  case app f a =>
    cases f <;> cases a <;> try contradiction
    case abs.var n t b m u =>
      obtain ⟨rfl,rfl⟩ := valid
      exact ⟨_,_,_,rfl⟩

/-- The receiving graph checks the named guard and issues the exact source
beta conclusion, including for a body with repeated uses and shadowing. -/
theorem beta_complete {v g id} {s : CheckedSourceTerm} {result : Theorem} (h : Healthy g) (roles : Roles v g)
    (layouts : NamedLayout v g id s.source) (source : checkSourceBeta s = some result) (allowed : Array Id) :
    ∃ out k, fireWith graphBinding allowed g (.beta id) [] = some (out,⟨[],k,[]⟩) ∧
      Healthy out ∧ Extends g out ∧ Nonempty (Resident v out k result.sequent.concl) := by
  obtain ⟨red,(reduced : CanonicalTerm),eq,contracted,constructed,parts⟩ := (checkSourceBeta_eq_some_iff ..).mp source
  obtain ⟨n,t,b,spelling⟩ := redexShape red
  have named : NamedLayout v g id (.app (.abs n t b) (.var n t)) := spelling ▸ layouts
  cases named with | app fn arg root =>
    cases fn with | abs dom body fnCell =>
      cases arg with | var argTy varCell =>
        obtain ⟨_,⟨bodyCell⟩⟩ := body.cell
        have argId := dom.unique h.canonical argTy
        have nameRun : betaNamed? g id = some (root.id,bodyCell.id) := by
          simp [betaNamed?,root.row,fnCell.row,varCell.row,bodyCell.row,argId,guard]
        have src : s.canonical.term = (SourceTerm.app (.abs n t b) (.var n t)).toDB [] := by
          simp [CheckedSourceTerm.canonical,spelling]
        have same := CanonicalTerm.ext_term (root.source.trans src.symm)
        have bodySrc : reduced.term = b.toDB [] := by
          obtain ⟨_,_,arg,shape,rr⟩ := contracted
          rw [src] at shape
          simp only [SourceTerm.toDB,boundIndex] at shape
          obtain ⟨⟨_,bodyEq⟩,argEq⟩ := (DBTerm.app.inj shape).imp DBTerm.abs.inj (fun h => h)
          rw [← argEq,← bodyEq] at rr
          simpa [b.instantiateAt_toDB_singleton] using rr
        have bodySame : bodyCell.term = reduced := CanonicalTerm.ext_term (bodyCell.source.trans bodySrc.symm)
        obtain ⟨out,k,run,ext,health,_,rep⟩ := equal_source roles h
          (same ▸ root.resident) (bodySame ▸ bodyCell.resident) constructed.1
        have exactResult : result.sequent.concl = CanonicalTerm.equalityOfSameType s.canonical reduced constructed.1 :=
          parts.2.2.trans (CanonicalTerm.ext_term constructed.2)
        exact ⟨out,k,by simp [fireWith,graphBinding,nameRun,run],health,ext,exactResult.symm ▸ rep⟩

/-- Closed named grants keep their actual authority-slot address. -/
theorem axiom_complete {v g id idx} {q : Sequent} (roles : Roles v g)
    (grant : Resident v g id q.concl) (grants : Array Id) (slot : grants[idx]? = some id)
    (closed : q.hyp = ∅) (source : q.IsBool) :
    ∃ th, checkAxiom q = some th ∧ th.axioms = {q} ∧ th.sequent.hyp = ∅ ∧ th.sequent.concl = q.concl ∧
      fireWith graphBinding grants g (.axiom idx) [] = some (g,⟨[],id,[idx]⟩) := by
  have boolean := grant.isBoolean roles source.1
  exact ⟨Theorem.axiomResult q source,by simp [checkAxiom,(Sequent.isBoolB_eq_true_iff q).mpr source],
    rfl,closed,rfl,by simp [fireWith,slot,boolean]⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
