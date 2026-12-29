module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingEndpoints
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeHistory

/-!
# Where the exposed typings come from

A definition is typed before the declaration. New computation
equations are typed at the intermediate signature. Thus induction on
the actual history supplies the two kinds of exposed terms without
requiring structural typings of any new declarations as input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open LeanDeclarations.Revised
open TypeFormation (stage Protected)
open _root_.Lean (DefinitionSafety Name)

namespace TypeGeneration

variable {t : Theory} {e : Event} {p : AxiomPolicy} {s : DefinitionSafety} {U : Nat}
    {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop}

theorem initial : Exposed .empty .safe where
  definition := by intro _ _ _ a; cases a
  rule := by rintro _ ⟨_,bad,_⟩; cases bad

theorem staged (valid : t.Valid) (step : Admits p t e) (stable : TypeFormation.Stable t e)
    (types : TypeFormation.Signature t .safe) (known : Exposed t .safe) :
    Exposed (stage t e) .safe := by
  have more := TypeFormation.extends_prior valid step
  constructor
  · intro name ci v found allowed body V ls wf size
    rw [TypeFormation.visible] at found
    rcases TypeFormation.origin valid step found with prior | ⟨c,member,rfl⟩
    · exact (known.definition prior allowed body wf size).grow more
    obtain ⟨n,A,source,typed⟩ := TypedSpine.fresh_body step member allowed body
    rw [source] at member
    have same : c.hideProof.type = A := congrArg (fun z : ConstInfo => z.hideProof.type)
      (List.mem_singleton.mp member)
    rw [same]
    have applied := (stable.body valid step source).apply valid wf size typed
    exact (endpoints valid.hidden types known applied .empty .empty).1.grow more
  · intro df hit safe V ls wf size
    obtain ⟨l,r⟩ := known.rule (TypeFormation.old valid hit) safe wf size
    exact ⟨l.grow more,r.grow more⟩

theorem advance (valid : t.Valid) (step : Admits p t e) (stable : TypeFormation.Stable t e)
    (protectedEq : Protected (e.commit t)) (types : TypeFormation.Signature t .safe)
    (known : Exposed t .safe) : Exposed (e.commit t) .safe := by
  have more := TypeFormation.finish t e
  have both := (step.step.preserves valid).1
  have prior := staged valid step stable types known
  constructor
  · intro n ci v hit safe body V ls wf size
    rw [← TypeFormation.visible] at hit
    exact (prior.definition hit safe body wf size).grow more
  · intro df active safe V ls wf size
    rcases (step.equations_iff valid).mp active with added | previous
    · have formed := TypeFormation.staged valid protectedEq step stable types
      have raw := TypeFormation.new_rule step added
      have left := raw.left
      have right := raw.right
      have risk : df.isUnsafe = false := Bool.eq_false_iff.mpr (fun bad => nomatch safe bad)
      rw [risk,ite_eq_right Bool.false_ne_true] at left right
      have stageValid := TypeFormation.lawful valid step
      have recover {x : Expr} (proof : Revision.Derives (stage t e) df.uvars .safe [] x x df.type) :=
        let applied := (stable.rule df added safe).apply stageValid wf size proof
        (endpoints stageValid.hidden formed prior applied .empty .empty).1.grow more
      exact ⟨recover left,recover right⟩
    obtain ⟨l,r⟩ := known.rule previous safe wf size
    exact ⟨l.grow both,r.grow both⟩

structure Generation (t : Theory) (s : DefinitionSafety) : Prop where
  closed : EnvClosed t.visible t.equations
  types : TypeFormation.Signature t s
  exposed : Exposed t s

theorem Generation.next (known : Generation t .safe) (valid : t.Valid) (step : Admits p t e)
    (stable : TypeFormation.Stable t e) (protectedEq : Protected (e.commit t)) :
    Generation (e.commit t) .safe :=
  ⟨(step.step.preserves valid).2.hidden,TypeFormation.advance valid protectedEq step stable known.types,
    advance valid step stable protectedEq known.types known.exposed⟩

theorem Generation.sequence {events : List Event} (known : Generation t .safe) (valid : t.Valid)
    (file : IndependentFamilies.Sequence p t events) (stable : TypeFormation.StableFile t events)
    (protectedEq : Protected (result t events)) : Generation (result t events) .safe := by
  induction file with
  | empty => exact known
  | @next t e es here rest ih =>
    rw [result,List.foldl_cons,Event.next_eq] at protectedEq ⊢
    have after := (here.step.preserves valid).2
    have atStep := protectedEq.restrict (rest.grows after).1
    refine ih (known.next valid here (stable [] e es rfl) atStep) after ?_ protectedEq
    intro before next after split
    have given := stable (e :: before) next after (by rw [split,List.cons_append])
    rw [result,List.foldl_cons,Event.next_eq] at given
    exact given

theorem Generation.of_history (run : Revision.History p t) (stable : ProjectionUniverses.Stable t)
    (protectedEq : Protected t) : Generation t .safe := by
  induction run with
  | empty => exact ⟨Theory.init.hidden,TypeFormation.initial,initial⟩
  | step prior step ih =>
    obtain ⟨_,here,rfl⟩ := step_iff.mp step
    have more := (here.step.preserves prior.valid).1
    exact (ih (stable.restrict more) (protectedEq.restrict more)).next prior.valid here
      (.projections stable) protectedEq

theorem history (run : Revision.History p t) (quiet : ProjectionFree.Inactive t)
    (protectedEq : Protected t) : Exposed t .safe :=
  (Generation.of_history run (.inactive quiet) protectedEq).exposed

structure Regular (t : Theory) (s : DefinitionSafety) : Prop where
  closed : EnvClosed t.visible t.equations
  quiet : ProjectionFree.Inactive t
  types : TypeFormation.Signature t s
  exposed : Exposed t s

theorem Regular.of_history (run : Revision.History p t) (quiet : ProjectionFree.Inactive t)
    (protectedEq : Protected t) : Regular t .safe :=
  ⟨run.valid.hidden,quiet,TypeFormation.history run quiet protectedEq,history run quiet protectedEq⟩

theorem Regular.generation (ok : Regular t s) : Generation t s :=
  ⟨ok.closed,ok.types,ok.exposed⟩

theorem Generation.entered (ok : Generation t s) (issued : ReadbackTerms.Entered .introduced U P t s Γ) :
    Values t U s Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at issued
  induction issued with
  | initial => exact .empty
  | external bad => cases eq.trans bad
  | formed _ _ ih | inhabited _ _ ih | domain _ _ ih => exact ih.extend ok.closed _ (by nofun)
  | defined prior typed ih =>
    have inside := TypeFormation.entered ok.closed ok.types (eq.symm ▸ prior)
    have ready := (endpoints ok.closed ok.types ok.exposed typed inside ih).1
    exact ih.extend ok.closed _ (by intro _ _ e; cases e; exact ready)

theorem Generation.recover (ok : Generation t s) (issued : ReadbackTerms.Entered .introduced U P t s Γ)
    (proof : Revision.Derives t U s Γ x y T) : Generated t U s Γ x T ∧ Generated t U s Γ y T :=
  endpoints ok.closed ok.types ok.exposed proof (TypeFormation.entered ok.closed ok.types issued)
    (ok.entered issued)

theorem Regular.entered (ok : Regular t s) (issued : ReadbackTerms.Entered .introduced U P t s Γ) :
    Values t U s Γ :=
  ok.generation.entered issued

theorem Regular.recover (ok : Regular t s) (issued : ReadbackTerms.Entered .introduced U P t s Γ)
    (proof : Revision.Derives t U s Γ x y T) : Generated t U s Γ x T ∧ Generated t U s Γ y T :=
  ok.generation.recover issued proof

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
