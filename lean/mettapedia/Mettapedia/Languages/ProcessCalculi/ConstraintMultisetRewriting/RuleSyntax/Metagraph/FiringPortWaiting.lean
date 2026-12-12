module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FinitePortWaiting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPartProfile

/-! # Joint path observations at a selected firing
Ask against the selected input equations either before or after its tells,
as the discipline specifies. The query may inspect paths not captured by
the rule. Only for the recognized capture profile does entailment replace
the original checks; it does not replace shape, viability or take authority. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPortWaiting
open Mettapedia.Logic.LP ConjunctiveUnification JointPartRequests FiringPartRequests
open OneFrame (frames Terms)
open FiniteOpeningObservation (FO)
open MeTTaCalculus.OccurrenceCommits (Enabled)
variable {σ : LPSignature} {O : Type} [DecidableEq O] [DecidableEq σ.vars]
  [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] {P : Program (Terms (Term σ))}
local notation "X" => frames (FO σ)

def entry (timing : SetStore.AskTiming) (s : S σ O) (f : F σ O P) : PrincipalPart.Knowledge σ :=
  match timing with | .beforeTells => f.askInformation X s | .afterTells => f.information X s

def observe (policy : FinitePortWaiting.Supply σ) (timing : SetStore.AskTiming)
    (s : S σ O) (f : F σ O P) (qs : List (Request σ O)) :=
  FinitePortWaiting.askAll policy (data s) (entry timing s f) qs

theorem selected (policy : FinitePortWaiting.Supply σ) (timing : SetStore.AskTiming)
    {s : S σ O} {f : F σ O P} {ts qs : List (Port σ O)} (p : Profile s f ts qs) :
    logical timing s f ↔ f.Shapes X s ∧
      Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) ∧
      Unifiable (f.information X s) ∧ observe policy timing s f (qs.map Port.toRequest) = .entailed := by
  have full : (X).Solvable (a := PUnit.unit) (f.information X s) ↔ Unifiable (f.information X s) :=
    ⟨fun ⟨_,δ,m⟩ => ⟨δ,m⟩,fun ⟨δ,m⟩ => ⟨PUnit.unit,δ,m⟩⟩
  have inherit_ {δ : Subst σ} (m : Unifies δ (f.information X s)) : Unifies δ (f.askInformation X s) :=
    ((information p δ).mp m).1
  have obs := (FinitePortWaiting.answers policy (data s) (entry timing s f) (qs.map Port.toRequest)).2.1
  change observe policy timing s f (qs.map Port.toRequest) = .entailed ↔ _ at obs
  rw [obs]
  cases timing with
  | beforeTells =>
    unfold logical Firing.AdmitsBeforeTells
    rw [full]; apply and_congr_right; intro _; apply and_congr_right; intro _; apply and_congr_right
    intro viable
    obtain ⟨δ0,model⟩ := viable
    constructor
    · intro ready
      exact ⟨⟨δ0,inherit_ model⟩,fun δ m => (conditions p δ m).mp (ready PUnit.unit δ m)⟩
    · rintro ⟨_,ready⟩ _ δ m
      exact (conditions p δ m).mpr (ready δ m)
  | afterTells =>
    unfold logical Firing.Admits
    rw [full]; apply and_congr_right; intro _; apply and_congr_right; intro _; apply and_congr_right
    intro viable
    constructor
    · intro ready
      exact ⟨viable,fun δ m => (conditions p δ (inherit_ m)).mp (ready PUnit.unit δ m)⟩
    · rintro ⟨_,ready⟩ _ δ m
      exact (conditions p δ (inherit_ m)).mpr (ready δ m)

theorem undecided_is_not_admission (policy : FinitePortWaiting.Supply σ) (timing : SetStore.AskTiming)
    {s : S σ O} {f : F σ O P} {ts qs : List (Port σ O)} (p : Profile s f ts qs)
    (maybe_ : observe policy timing s f (qs.map Port.toRequest) = .undecided) : ¬logical timing s f := by
  intro valid
  have yes := ((selected policy timing p).mp valid).2.2.2
  rw [maybe_] at yes; contradiction

theorem publish (policy : FinitePortWaiting.Supply σ) (timing : SetStore.AskTiming)
    {s : S σ O} {f : F σ O P} {ts qs : List (Port σ O)} (p : Profile s f ts qs)
    (shape : f.Shapes X s) (uses : Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)))
    (viable : Unifiable (f.information X s)) (go : observe policy timing s f (qs.map Port.toRequest) = .entailed) :
    RuleDomains.Fires (E := OneFrame.ext (FO σ)) (.roots P) X s (f.result X s)
      (fun _ => true,fun _ _ _ => true) := by
  have admit := (selected policy timing p).mpr ⟨shape,uses,viable,go⟩
  have prior := (admission p timing).mp admit
  obtain ⟨_,_,_,ok⟩ := prior
  exact publishes p shape uses ok

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPortWaiting
