module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmissionData
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessCompiler
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationAbstraction

/-! # Fresh terms of the authored emitter are covered by its returned source operand -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeCompleteness HOLNativeDemandFormation Compiler
open private concat insertion cap_lambda typeSameTerms from Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationAbstraction

mutual
  theorem emitType_terms (v : Vocabulary) (t : Ty) (g h : Graph) (i : Id)
      (run : (emitType v t).run g = some (i,h)) : h.terms = g.terms := by
    cases t with
    | var n =>
      change (mkType g (.var n)).map (fun p => (p.2,p.1)) = some (i,h) at run
      obtain ⟨⟨_,_⟩,built,eq⟩ := Option.map_eq_some_iff.mp run
      cases eq; exact typeSameTerms built
    | op sym args =>
      simp only [emitType,StateT.run,bind,StateT.bind,fetch,issue] at run
      obtain ⟨⟨_,_⟩,f,r⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp f
      cases eq
      obtain ⟨⟨ids,before⟩,xs,last⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨⟨_,_⟩,built,eq⟩ := Option.map_eq_some_iff.mp last
      cases eq
      exact (typeSameTerms built).trans (emitTypes_terms v args _ before ids xs)
  theorem emitTypes_terms (v : Vocabulary) (ts : List Ty) (g h : Graph) (ids : List Id)
      (run : (emitTypes v ts).run g = some (ids,h)) : h.terms = g.terms := by
    cases ts with
    | nil => cases Option.some.inj run; rfl
    | cons t ts =>
      obtain ⟨⟨i,m⟩,a,rest⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨is,h'⟩,b,done⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj done
      exact (emitTypes_terms v ts m _ is b).trans (emitType_terms v t g m i a)
end

private theorem typePrefix (same : h.terms = g.terms) (cover : Covered h out i) : Covered g out i :=
  fun j lo hi => cover j (same ▸ lo) hi

private theorem one (p : putNode before n = (out,i)) : Covered before out i := by
  have h := insertion before n
  rw [p] at h; exact h

theorem emitTerm_covered (v : Vocabulary)
    (growth : ∀ t g h env i, (emitTerm v env t).run g = some (i,h) → Interns g h)
    (t : DBTerm) (g h : Graph) (env : List Id) (i : Id)
    (run : (emitTerm v env t).run g = some (i,h)) : Covered g h i := by
  induction t generalizing g h env i with
  | const c ty =>
    obtain ⟨⟨k,old⟩,f,r⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp f; cases eq
    obtain ⟨⟨d,m⟩,ts,last⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨⟨_,_⟩,mk,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp mk
    exact typePrefix (emitType_terms _ _ _ _ _ ts) (one (Option.some.inj built))
  | free x =>
    obtain ⟨⟨d,m⟩,ts,last⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,mk,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp mk
    exact typePrefix (emitType_terms _ _ _ _ _ ts) (one (Option.some.inj built))
  | bound n =>
    obtain ⟨⟨d,m⟩,f,r⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp f; cases eq
    cases Option.some.inj r; exact insertion _ _
  | app f a lf ra =>
    obtain ⟨⟨j,m⟩,l,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨k,n⟩,r,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,built,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    obtain ⟨new,atK⟩ := appCode_covered built
    have e := (intern_appCode built).grows
    exact concat (lf _ _ _ _ l) (concat (ra _ _ _ _ r) new e (.right atK (.self _)))
      ((growth _ _ _ _ _ r).grows.trans e) (.left atK (.self _))
  | abs ty b ih =>
    obtain ⟨⟨d,m⟩,ts,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨j,before⟩,r,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,built,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    exact typePrefix (emitType_terms _ _ _ _ _ ts) (cap_lambda (ih _ _ _ _ r) built)

theorem compileNamed_covered (ok : compileNamed g key = some (out,i)) : Covered g out i := by
  cases key with
  | var | const =>
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    exact one (Option.some.inj ret)
  | app f a =>
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp tail
    exact (app_covered last).1
  | abs n d b =>
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp ok
    exact abstract_covered built

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
