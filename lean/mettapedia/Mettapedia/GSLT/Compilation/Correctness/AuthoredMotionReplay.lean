module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionHints

/-!
# Replaying an ordered list of proposed inferences

A finite transcript can propose the sites directly. At each site the
table contains only judgments already received, in their original scopes.
A deep nested call need not search for equally deep conversions. The
two allowances can vary independently without changing the relation
enumerated by the step provider.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open JointDerivation
open RelationReads (Use)

namespace Replay

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)
  (conversions calls : Nat)

/-- Repeated answers for the same representative need a single
membership test. The derivations themselves are kept by the joint
return machine. The finite schedule rejoins the general enumeration
above the selected call depth. -/
def values : ScopedSearch.Supply := fun n x =>
  let rank := if n ≤ calls then conversions else n
  (ConditionalSearch.representatives [x] env lang rank x).eraseDups

theorem values_exact (x : Pattern) :
    Enumerates (fun n => values env lang conversions calls n x) ((equivalentSetoid env lang).r x) := by
  have full := ConditionalSearch.representatives_exact [x] env lang x
  constructor
  · intro n y mem
    exact full.sound _ y (List.mem_eraseDups.mp mem)
  · intro y found
    obtain ⟨k,seen⟩ := full.complete y found
    refine ⟨max k (calls+1),fun n h => List.mem_eraseDups.mpr ?_⟩
    rw [ite_eq_right (by omega : ¬ n ≤ calls)]
    exact seen n (by omega)

def moves (n : Nat) (x : Pattern) :=
  let present := values env lang conversions calls
  (present n x).flatMap fun a =>
    (ScopedSearch.rootsWith ⟨lang,env,.equational⟩ present [x] n a).flatMap (present n)

theorem moves_exact (x : Pattern) :
    Enumerates (fun n => moves env lang conversions calls n x) (StepModulo env lang x) := by
  let supply := values env lang conversions calls
  have value := values_exact env lang conversions calls
  have root := ScopedSearch.rootsWith_enumerate (s := ⟨lang,env,.equational⟩)
    (moves := supply) value [x]
  constructor
  · intro n y hit
    obtain ⟨a,ma,cont⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,mb,post⟩ := List.mem_flatMap.mp cont
    exact ⟨a,b,(value x).sound n a ma,(root a).sound n b mb,(value b).sound n y post⟩
  · rintro y ⟨a,b,pre,fire,post⟩
    obtain ⟨i,u⟩ := (value x).complete a pre
    obtain ⟨j,v⟩ := (root a).complete b fire
    obtain ⟨k,w⟩ := (value b).complete y post
    exact ⟨max (max i j) k,fun n le => List.mem_flatMap.mpr ⟨a,u n (by omega),
      List.mem_flatMap.mpr ⟨b,v n (by omega),w n (by omega)⟩⟩⟩

end Replay

namespace Program

variable (P : Program) (host : LanguageDef.Source) (env : Engine.RelationEnv)
  (questions : List Use) (conversions calls : Nat)

def prior (known : List P.Claim) : Search.Round P.Caller P.Claim :=
  ⟨known,[Search.table (P.guide host env [] questions) known 0]⟩

def probe (known : List P.Claim) : P.Question → Bool
  | .step γ s t => (P.prior host env questions known).tables.any fun m =>
    decide (t ∈ Replay.moves (Search.provider (P.joint host env) m γ) host conversions calls calls s)
  | .path γ s t => (P.prior host env questions known).tables.any fun m =>
    decide (t ∈ boundedEndpoints
      (Replay.moves (Search.provider (P.joint host env) m γ) host conversions calls) calls s)
  | q => Search.probe (P.joint host env) (P.prior host env questions known) conversions q

theorem probe_sound {known : List P.Claim}
    (valid : ∀ j ∈ known, (P.joint host env).established j) {q : P.Question}
    (seen : P.probe host env questions conversions calls known q) :
    (P.joint host env).Valid q := by
  let G := P.joint host env
  let r := P.prior host env questions known
  have ok : Search.Justified G G.established r := by
    refine ⟨valid,?_⟩
    intro m inside γ u hit
    obtain rfl := List.mem_singleton.mp inside
    exact Search.table_sound (P.guide host env [] questions) 0 (r := r) valid γ hit
  apply (G.valid_at q).mpr
  cases q with
  | step γ s t =>
    obtain ⟨m,mem,hit⟩ := List.any_eq_true.mp seen
    exact ⟨⟨m γ,ok.2 m mem γ⟩,(Replay.moves_exact (Search.provider G m γ) host
      conversions calls s).sound calls t (of_decide_eq_true hit)⟩
  | path γ s t =>
    obtain ⟨m,mem,hit⟩ := List.any_eq_true.mp seen
    have paths := endpoints_enumerate
      (next := Replay.moves (Search.provider G m γ) host conversions calls)
      (Replay.moves_exact (Search.provider G m γ) host conversions calls) s
    exact ((G.supply G.established γ).path_iff).mp
      ⟨⟨m γ,ok.2 m mem γ⟩,paths.sound calls t (of_decide_eq_true hit)⟩
  | _ => exact Search.probe_sound (n := conversions) ok seen

def replayFrom (known : List P.Claim) : List P.Site → Bool
  | [] => true
  | s :: sites =>
    s.body.all (P.probe host env questions conversions calls known) &&
      replayFrom (s.head :: known) sites

/-- Each named instance, with its exact proof choices and argument
order, can head a joint return. No later site licenses an earlier one. -/
theorem replayed {sites : List P.Site}
    (checked : P.replayFrom host env questions conversions calls [] sites) :
    let G := P.joint host env
    ∀ s ∈ sites, ∃ cs, JudgmentCalls.returns G.layout (.claim s.head)
      (.node (.claim s.head) (.inference s) cs) := by
  dsimp only
  let G := P.joint host env
  have valid : ∀ j ∈ ([] : List P.Claim), G.established j := by simp
  generalize ([] : List P.Claim) = known at valid checked
  induction sites generalizing known with
  | nil => exact fun _ h => by contradiction
  | cons s sites ih =>
    obtain ⟨children,next⟩ := Bool.and_eq_true_iff.mp checked
    have all : ∀ g ∈ s.body, G.Valid g := fun g m =>
      P.probe_sound host env questions conversions calls valid (List.all_eq_true.mp children g m)
    have current : G.established s.head := G.valid_closed _ (.inference s) all
    intro t mem
    rcases List.mem_cons.mp mem with rfl | later
    · apply (DependentFormation.answers_node G.layout (j := .claim t.head) (.inference t)).mpr
      intro i
      exact (JudgmentCalls.answers_iff G.layout _).mp
        ((G.answers_iff _).mpr (all _ (List.get_mem t.body i)))
    · exact ih (s.head :: known) (List.forall_mem_cons.mpr ⟨current,valid⟩) next t later

#print axioms Replay.values_exact
#print axioms Replay.moves_exact
#print axioms probe_sound
#print axioms replayed

end Program
end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
