module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshOpeningAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FirstOrderLicence
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-! # Check the sufficient guarded exchange region on actual receipts
For the first-order term model every test of the regional replay diamond
is finite. Moving an occurrence through a guard is checked against all
joint solutions, not only syntactic inequality of the two written terms.
This decides that region, not independence of all possible programs. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeAdmission
open Mettapedia.Logic.LP
open JointFirings
open OneFrame (frames Terms)
open FiniteOpeningObservation (Event World FO)
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  {O : Type} [DecidableEq O] {P : Program (Terms (Term σ))}
local notation "X" => frames (FO σ)
abbrev F := FreshOpeningAdmission.Event

def solves (k : EquationStore (Term σ)) : Bool := (unifyTotalStructural k).isSome

theorem solves_exact (k : EquationStore (Term σ)) :
    solves k = true ↔ (X).Solvable (a := PUnit.unit) k := by
  rw [solves,unifyTotalStructural_eq_unifyTotal]
  constructor
  · intro h; obtain ⟨ans,hit⟩ := Option.isSome_iff_exists.mp h
    exact ⟨PUnit.unit,ans,unifyTotal_sound k ans hit⟩
  · rintro ⟨b,ans,hit⟩
    cases res : unifyTotal k with
    | none => exact False.elim ((unifyTotal_none_iff_not_unifiable k).mp res ⟨ans,hit⟩)
    | some => rfl

theorem incompatible (k : EquationStore (Term σ)) (p t : Term σ) :
    solves (k++[(p,t)]) = false ↔
      ∀ (b : PUnit) (θ : Subst σ), (X).Models (a := PUnit.unit) (b := b) θ k → θ.applyTerm p ≠ θ.applyTerm t := by
  constructor
  · intro no b θ env hit
    have yes := (solves_exact _).mpr ⟨b,θ,(Interface.Frames.models_append («X» := frames (FO σ)) θ k [(p,t)]).mpr ⟨env,
      fun pair hm => by obtain rfl := List.mem_singleton.mp hm; exact hit⟩⟩
    rw [yes] at no; cases no
  · intro deny; apply Bool.eq_false_iff.mpr; intro h
    obtain ⟨b,θ,all⟩ := (solves_exact _).mp h
    obtain ⟨env,test⟩ := (Interface.Frames.models_append («X» := frames (FO σ)) θ k [(p,t)]).mp all
    exact deny b θ env (test _ (List.mem_singleton_self _))

def fresh (s : FiniteOpeningObservation.World σ O) (f : F σ O P) := FreshOpeningAdmission.accepts (Scope.stateUnknowns s) (FreshOpeningAdmission.locals f) f.opening

def shapes (s : FiniteOpeningObservation.World σ O) (f : F σ O P) :=
  fresh s f && decide (f.selection.taken.Nodup ∧ f.selection.made.Nodup ∧ f.rule.body.take.length = f.selection.taken.length ∧
    f.rule.body.read.length = f.selection.read.length ∧ f.rule.body.produce.length = f.selection.made.length ∧ f.rule.collect.length = f.seen.length)

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem shapes_exact [Nontrivial (Term σ)] (s : FiniteOpeningObservation.World σ O) (f : F σ O P) : shapes s f = true ↔ f.Shapes X s := by
  simp only [shapes,Bool.and_eq_true,decide_eq_true_eq,fresh,FreshOpeningAdmission.exact_fresh,Firing.Shapes]

def ready (s : FiniteOpeningObservation.World σ O) (f : F σ O P) :=
  shapes s f && RootCommit.validate s.present f.selection &&
    (unifyTotalStructural (f.information X s)).any fun answer => FirstOrderLicence.firingChecks answer s f

theorem ready_exact [Nontrivial (Term σ)] (s : FiniteOpeningObservation.World σ O) (f : F σ O P) : ready s f = true ↔ f.Admits X s := by
  simp only [ready,unifyTotalStructural_eq_unifyTotal,Bool.and_eq_true,shapes_exact,RootCommit.validate_iff]
  cases hit : unifyTotal (f.information X s) with
  | none => simp [FirstOrderLicence.unsolvable_refuses s f hit]
  | some ans => rw [FirstOrderLicence.admits_iff_checked s f ans hit]; simp [and_assoc]

def joint (s : FiniteOpeningObservation.World σ O) (u v : Event σ O P) := u.firing.information X s ++ v.own X s

def safePort (s : FiniteOpeningObservation.World σ O) (u v : Event σ O P) (p : Term σ) :=
  (u.selection.taken.all fun o => !(solves (joint s u v ++ [(p,s.label o)]))) &&
  (u.selection.made.all fun o => !(solves (joint s u v ++ [(p,(GuardedNameExchange.after_ s u).label o)])))

def apart (s : FiniteOpeningObservation.World σ O) (u v : Event σ O P) :=
  (v.selection.taken ++ v.selection.read ++ v.selection.made).all (fun o => decide (o ∉ u.selection.taken ∧ o ∉ u.selection.made)) &&
    (v.firing.queryPatterns X).all (safePort s u v)

theorem apart_exact (s : FiniteOpeningObservation.World σ O) (u v : Event σ O P) : apart s u v = true ↔ RegionalReplay.Apart (FO σ) s u.firing v := by
  simp only [apart,safePort,Bool.and_eq_true,List.all_eq_true,List.mem_append,decide_eq_true_eq,Bool.not_eq_true',incompatible]
  constructor
  · rintro ⟨slots,guards⟩
    exact ⟨fun o h => slots o (by tauto),fun b θ env p hp o ho => (guards p hp).1 o ho b θ env,
      fun b θ env p hp o ho => (guards p hp).2 o ho b θ env⟩
  · intro h
    exact ⟨fun o mem => h.slots o (by tauto), fun p hp => ⟨fun o ho b θ env => h.removed b θ env p hp o ho,
      fun o ho b θ env => h.produced b θ env p hp o ho⟩⟩

def check (s : FiniteOpeningObservation.World σ O) (u v : Event σ O P) :=
  ready s u.firing && ready s v.firing && apart s u v && apart s v u &&
    fresh (GuardedNameExchange.after_ s u) v.firing && fresh (GuardedNameExchange.after_ s v) u.firing &&
    solves (joint s u v) && solves (joint s v u)

omit [DecidableEq O] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem fresh_exact [Nontrivial (Term σ)] (s : FiniteOpeningObservation.World σ O) (f : F σ O P) : fresh s f = true ↔ f.Fresh X s :=
  FreshOpeningAdmission.exact_fresh s f

theorem check_exact [Nontrivial (Term σ)] (s : FiniteOpeningObservation.World σ O) (u v : Event σ O P) :
    check s u v = true ↔ GuardedNameExchange.Independent s u v := by
  simp only [check,Bool.and_eq_true,ready_exact,apart_exact,fresh_exact,solves_exact,joint]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩; exact ⟨a,b,c,d,e,f,g,h⟩
  · intro h; exact ⟨⟨⟨⟨⟨⟨⟨h.left,h.right⟩,h.uv⟩,h.vu⟩,h.freshV⟩,h.freshU⟩,h.jointV⟩,h.jointU⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeAdmission
