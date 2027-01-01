module

public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch
public import Mettapedia.GSLT.Core.SemanticCoverage

/-!
# From a successor reader to answers modulo the equations of a GSLT

An OSLF diamond can be established during an unfinished visit. A terminal
state requires more. We relate the work queue to the authored multi-step
relation, first under a local lift for a general representation of states,
then for the existing quotient by the equations. Running on classes requires
an equality test on those classes and a successor reader. No decision
procedure for arbitrary presentations is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch

open Relation Ultrainfinite IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

universe u v
variable {S : GSLT.{u}} {T : GSLT.{v}}

/-- Even an unfinished row can establish the step-future diamond. -/
theorem Row.Valid.witness {x : S.Term} {r : Row S.Term}
    (v : r.Valid S.Step x) (test : S.Term → Bool)
    (yes : r.targets.any test = true) :
    gsltDiamond S (fun y => test y = true) x := by
  obtain ⟨y,h,ok⟩ := List.any_eq_true.mp yes
  exact (gsltDiamond_spec _ _ _).mpr ⟨y,v.sound y h,ok⟩

/-- Only under coverage can one also exclude every witness this way. -/
theorem Row.Valid.diamond {x : S.Term} {r : Row S.Term}
    (v : r.Valid S.Step x) (full : r.complete = true) (test : S.Term → Bool) :
    r.targets.any test = true ↔ gsltDiamond S (fun y => test y = true) x := by
  refine ⟨v.witness test, ?_⟩
  intro yes
  obtain ⟨y,h,ok⟩ := (gsltDiamond_spec _ _ _).mp yes
  exact List.any_eq_true.mpr ⟨y,v.covers full y h,ok⟩

theorem path_iff {a b : S.Term} :
    ReflTransGen S.Step a b ↔ S.MultiStep a b := by
  constructor
  · intro p
    induction p using ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head h _ ih => exact .step h ih
  · intro p
    induction p with
    | refl => exact .refl
    | step e _ ih => exact .head e ih

variable {key : S.Term → T.Term} {start : S.Term}

/-- Translation of an observed endpoint back to a source computation needs
no global exhaustion. The lift also keeps its final normality. -/
theorem Search.Valid.lift_form (cover : StepCover S T key) {s : Search T.Term}
    (v : s.Valid T.Step (key start)) {y : T.Term} (h : y ∈ s.forms) :
    ∃ t, S.MultiStep start t ∧ S.IsNormalForm t ∧ key t = y := by
  obtain ⟨path,normal⟩ := v.form h
  obtain ⟨t,rfl,p⟩ := cover.liftMultiStep (path_iff.mp path)
  exact ⟨t,p,(cover.normal_iff t).mpr normal,rfl⟩

theorem Search.Valid.forms_iff (cover : StepCover S T key) {s : Search T.Term}
    (v : s.Valid T.Step (key start)) (done : s.finished = true) (y : T.Term) :
    y ∈ s.forms ↔ ∃ t, S.MultiStep start t ∧ S.IsNormalForm t ∧ key t = y := by
  refine ⟨v.lift_form cover, ?_⟩
  rintro ⟨t,path,normal,rfl⟩
  exact (v.form_iff done _).mpr
    ⟨path_iff.mpr (cover.mapMultiStep path),(cover.normal_iff t).mp normal⟩

/-- The length of any finite list covering the reachable codes suffices.
Unreachable states need no finiteness hypothesis. -/
theorem run_covered [DecidableEq T.Term] (cover : StepCover S T key)
    (read : T.Term → Row T.Term)
    (ok : ∀ x, (read x).Valid T.Step x) (full : ∀ x, (read x).complete = true)
    (codes : List T.Term) (spans : ∀ t, S.MultiStep start t → key t ∈ codes)
    (budget : Nat) (enough : codes.length ≤ budget) :
    let s := Search.run read budget (Search.beginAt (key start))
    s.finished = true ∧
      ∀ y, y ∈ s.forms ↔ ∃ t, S.MultiStep start t ∧ S.IsNormalForm t ∧ key t = y := by
  intro s
  have reached : ∀ y, ReflTransGen T.Step (key start) y → y ∈ codes := by
    intro y path
    obtain ⟨t,rfl,p⟩ := cover.liftMultiStep (path_iff.mp path)
    exact spans t p
  have done : s.finished = true := (Search.finite read ok full codes reached budget enough).1
  have valid : s.Valid T.Step (key start) := Search.Valid.run Search.initial ok budget
  exact ⟨done,valid.forms_iff cover done⟩

/-- The bound counts distinct reachable classes if the supplied cover
lists each such class exactly once. It may be finite even with infinitely
many syntactic representatives. -/
theorem run_classes [DecidableEq (SemanticTerm S)]
    (read : SemanticTerm S → Row (SemanticTerm S))
    (ok : ∀ x, (read x).Valid (SemanticStep S) x)
    (full : ∀ x, (read x).complete = true)
    (codes : List (SemanticTerm S))
    (spans : ∀ t, S.MultiStep start t → Quotient.mk S.equations t ∈ codes)
    (budget : Nat) (enough : codes.length ≤ budget) :
    let s := Search.run read budget (Search.beginAt (Quotient.mk S.equations start))
    s.finished = true ∧
      ∀ x, Quotient.mk S.equations x ∈ s.forms ↔
        ∃ t, S.MultiStep start t ∧ S.IsNormalForm t ∧ S.Equiv t x := by
  intro s
  let _ : DecidableEq (semanticTheory S).Term := inferInstanceAs (DecidableEq (SemanticTerm S))
  obtain ⟨done,exactly⟩ := run_covered (start := start) (quotientProjection S).cover
    read ok full codes spans budget enough
  refine ⟨done,fun x => ?_⟩
  refine (exactly (Quotient.mk _ x)).trans ?_
  exact ⟨fun ⟨t,p,n,e⟩ => ⟨t,p,n,Quotient.exact e⟩,
    fun ⟨t,p,n,e⟩ => ⟨t,p,n,Quotient.sound e⟩⟩

end Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch
