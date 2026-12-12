module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationAbstraction
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationAbstraction
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeExactOrdinary
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeExactOrdinary
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationPrimitives
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermSubstMeaning

/-! # Exact typed binder formation for simultaneous HOL term substitution

Every allocation made by the chronological rewrite is under an output whose
source row was selected. Reachability of source rows and the actual
simultaneous substitution supply the scope at each such physical output.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph
open HOLNativeInference HOLNativeCompleteness

def OutputImage (src out : Graph) (keep : Array Bool) (ids : Array Id) :=
  ∀ j, src.terms.size ≤ j → j < out.terms.size → ∃ i r, HOLNativeReachable.Seen keep i ∧
    ids[i]? = some r ∧ Below out r j

private theorem quiet (g : Graph) (i : Id) : Covered g g i := fun _ lo hi => (not_lt_of_ge lo hi).elim

open private insertion from Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationAbstraction

private theorem put_covered {n : TermNode} (p : putNode g n = (h,j)) : Covered g h j := by
  have ins := insertion g n
  rw [p] at ins
  exact ins

private theorem node_covered (written : rewriteNode src before typeId es ids i row = some (h,j)) :
    Covered before h j := by
  obtain ⟨key,ty,sz⟩ := row
  cases key with
  | free name dom =>
    obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp written
    cases hit : firstTerm src es name dom with
    | some val =>
      have eq : (before,val) = (h,j) := by simpa [hit] using next
      cases eq; exact quiet _ _
    | none =>
      by_cases same : t = dom
      · have eq : (before,i) = (h,j) := by simpa [hit,same] using next
        cases eq; exact quiet _ _
      · have make : mkFree before name t = some (h,j) := by simpa [hit,same] using next
        obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp make
        exact put_covered (Option.some.inj p)
  | const c d =>
    obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp written
    by_cases same : t=d
    · have eq : (before,i) = (h,j) := by simpa [same] using next
      cases eq; exact quiet _ _
    · have make : mkConst before c t = some (h,j) := by simpa [same] using next
      obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp make
      exact put_covered (Option.some.inj p)
  | bound n d =>
    obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp written
    by_cases same : t=d
    · have eq : (before,i) = (h,j) := by simpa [same] using next
      cases eq; exact quiet _ _
    · exact put_covered (by simpa [same] using next : putNode before ⟨.bound n t,t,n+1⟩ = (h,j))
  | app f a =>
    obtain ⟨f',_,r⟩ := Option.bind_eq_some_iff.mp written
    obtain ⟨a',_,r⟩ := Option.bind_eq_some_iff.mp r
    by_cases same : f=f' ∧ a=a'
    · have eq : (before,i) = (h,j) := by simpa [same] using r
      cases eq; exact quiet _ _
    · exact (appCode_covered (by simpa [same] using r : appCode before f' a' = some (h,j))).1
  | lam d b =>
    obtain ⟨t,_,r⟩ := Option.bind_eq_some_iff.mp written
    obtain ⟨b',_,r⟩ := Option.bind_eq_some_iff.mp r
    by_cases same : t=d ∧ b'=b
    · have eq : (before,i) = (h,j) := by simpa [same] using r
      cases eq; exact quiet _ _
    · exact lambda_covered (by simpa [same] using r : lambdaCode before t b' = some (h,j))

open private rewrittenNode from Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationPrimitives

theorem rewrite_image (ran : rewriteTerms src start typeId es keep = some (out,finalIds)) :
    OutputImage start out keep finalIds := by
  suffices z : finalIds.size = src.terms.size ∧ OutputImage start out keep finalIds from z.2
  apply rewriteTerms_induct (fun n g ids => ids.size = n ∧ OutputImage start g keep ids) _ _ ran
  · exact ⟨rfl,fun _ lo hi => (not_lt_of_ge lo hi).elim⟩
  · intro i current ids row next ids' read prev step
    obtain ⟨rfl,previous⟩ := prev
    by_cases active : HOLNativeReachable.Seen keep ids.size
    · have chosen : keep[ids.size]?.getD false = true := active
      simp only [rewriteRow,chosen,Bool.not_true,Bool.false_eq_true,↓reduceIte] at step
      obtain ⟨⟨h,r⟩,write,rest⟩ := Option.bind_eq_some_iff.mp step
      cases Option.some.inj rest
      refine ⟨by simp,?_⟩
      intro j lo hi
      by_cases existsAlready : j < current.terms.size
      · obtain ⟨i,k,kept,seen,b⟩ := previous _ lo existsAlready
        exact ⟨i,k,kept,by simpa [Array.getElem?_push,ne_of_lt (Array.getElem?_eq_some_iff.mp seen).1] using seen,b.later (rewrittenNode write).grows⟩
      · exact ⟨ids.size,r,active,by simp,node_covered write j (by omega) hi⟩
    · have off : keep[ids.size]?.getD false = false := Bool.eq_false_iff.mpr active
      have eq : (current,ids.push ids.size) = (next,ids') := by simpa [rewriteRow,off] using step
      cases eq
      refine ⟨by simp,?_⟩
      intro j lo hi
      obtain ⟨i,k,kept,seen,b⟩ := previous _ lo hi
      exact ⟨i,k,kept,by simpa [Array.getElem?_push,ne_of_lt (Array.getElem?_eq_some_iff.mp seen).1] using seen,b⟩

open private Readable readable_children algebra from Mettapedia.Logic.TierZero.Adequacy.HOLNativeExactOrdinary
open private issuedRoots from Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermSubstMeaning

/-- All fresh rows of an ordinary INST are structurally certified even when
the substituted term is shared below binders at different lexical depths. -/
theorem ordinary_checked (initial : checkTerms g = some summaries) (maps : Ordinary.SourceMaplets v g es entries)
    (input : Exact v g ms p t) (h : Healthy out)
    (fired : fireWith graphBinding gs g (.inst es) [p] = some (out,result)) :
    (checkTerms out).isSome = true := by
  have sub := (issuedRoots fired).2
  change substituteTerms g es (p.conclusion :: p.hypotheses) = _ at sub
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp sub
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  by_cases empty : es = []
  · subst es
    have eq : (g,p.conclusion :: p.hypotheses) = (out,result.conclusion :: result.hypotheses) := by simpa using tail
    rw [← (Prod.mk.inj eq).1,initial]; rfl
  · have active : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    simp only [active,Bool.false_eq_true,↓reduceIte] at tail
    obtain ⟨mask,got,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨after,ids⟩,ran,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨rs,_,last⟩ := Option.bind_eq_some_iff.mp tail
    have eq : (after,rs) = (out,result.conclusion :: result.hypotheses) := Option.some.inj last
    cases eq
    have original : ∀ i ∈ p.conclusion :: p.hypotheses, Readable v g i := by
      intro i member
      rcases List.mem_cons.mp member with rfl | m
      · obtain ⟨r⟩ := input.conclusion; exact ⟨_,_,r.source⟩
      · obtain ⟨_,_,⟨r⟩⟩ := input.hypotheses.1 _ m
        exact ⟨_,_,r.source⟩
    obtain ⟨_,_,action⟩ := OrdinaryMorphism.rewrite (algebra (checked_healthy initial).1 maps) got ran
    obtain ⟨done,checked⟩ := suffix_checked initial (HOLNativePreservation.fire_interns fired) h (by
      intro j lo hi
      obtain ⟨i,r,keep,atR,below⟩ := rewrite_image ran j lo hi
      obtain ⟨ctx,t,rd⟩ := HOLNativeReachable.compute_least got (Readable v g) original
        (fun _ ancestor _ child => readable_children ancestor child) i keep
      exact below.in_scope (scope_of_source (action i r atR keep ctx t rd)))
    simp [checked]

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
