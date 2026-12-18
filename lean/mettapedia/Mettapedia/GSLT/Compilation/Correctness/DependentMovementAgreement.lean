module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading

/-!
# Ordinary declarations in the dependent movement interpretation

For an inference containing only calls, fresh binders and local
assumptions, the movement interpreter opens the same goal, retains
the same typing checks, and invokes the same children in order.
The proof starts with the authored inference and permits any
proposals for implicit endpoint types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

variable (e : Entry) (guess : Suggestions)

theorem together_cons (x : Branch ds m) (ps : List (Branch ds m)) :
    @together ds m [x,together ps] = @together ds m (x :: ps) := by
  funext n σ Γ hs
  simp [together,Tasks.all]

def Agrees (p : Judgments.Premise) : Prop :=
  ∀ {n} (s : Scope n) (q : Condition ds n), condition e ds s.names s.types p = some q →
    premise e ds guess s (JudgmentFormation.premise p) = @some (Branch ds n) (ofCondition q)

theorem together_agrees (ps : List Judgments.Premise)
    (ih : ∀ p ∈ ps, Agrees (ds := ds) e guess p)
    (s : Scope n) {qs} (ok : conditions e ds s.names s.types ps = some qs) :
    premises e ds guess s (ps.map JudgmentFormation.premise) =
      @some (Branch ds n) (together (qs.map ofCondition)) := by
  induction ps generalizing qs with
  | nil =>
    cases ok
    rfl
  | cons p ps rest =>
    simp only [conditions,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨q,first,tail,later,rfl⟩ := ok
    have head := ih p List.mem_cons_self s q first
    have next := rest (fun a h => ih a (List.mem_cons_of_mem _ h)) later
    simp only [List.map_cons,premises,head,next,bind,pure,Option.bind_some,together_cons]

theorem ofList (qs : List (Condition ds n)) :
    List.ofFn (α := Branch ds n) (fun i => ofCondition (qs.get i)) = qs.map ofCondition := by
  have same := congrArg (List.map (@ofCondition ds n)) (List.ofFn_get qs)
  rw [List.map_ofFn] at same
  exact same

theorem agreement (p : Judgments.Premise) : Agrees (ds := ds) e guess p := by
  induction p using JudgmentFormation.premise.induct with
  | case1 c =>
    intro n s q ok
    simp only [condition,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨a,read,rfl⟩ := ok
    simp [JudgmentFormation.premise,premise,read,ofCondition]
  | case2 x a body ih =>
    intro n s q ok
    simp only [condition,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨t,view,b,domain,qs,more,rfl⟩ := ok
    have next := together_agrees e guess body ih (s.bind (some x) b) more
    have ty : s.sort a = some b := by simp [Scope.sort,view,domain]
    simp only [JudgmentFormation.premise,premise,ty,bind,pure,Option.bind_some,next,
      ofCondition,ofList]
  | case3 fact body ih =>
    intro n s q ok
    simp only [condition,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨a,h,qs,more,rfl⟩ := ok
    have next := together_agrees e guess body ih s more
    simp only [JudgmentFormation.premise,premise,h,bind,pure,Option.bind_some,next,
      ofCondition,ofList]
  | case4 =>
    intro n s q ok
    cases ok

theorem ordinary {r : JudgmentTelescopes.Rule} {old : Inference ds}
    (ok : inference e ds r = some old) (atSource : MovementTelescopes.Origin) :
    lower e ds guess ⟨atSource,.inference r,r.afterObjects.getD e.current.val⟩ = some (ofInference old) := by
  simp only [inference,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨current,active,ctx,bound,ps,scope,head,seen,rfl⟩ := ok
  let s : Scope ctx.size := ⟨ctx.context,ctx.names,ctx.sorts⟩
  have reached := together_agrees current guess r.premises (fun p _ => agreement current guess p) s scope
  simp only [lower,Entry.at_or_current,active,openClause,clause,bind,pure,Option.bind_some,bound,result,seen,ofInference]
  dsimp only [s] at reached
  rw [reached]
  rfl

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.ordinary
