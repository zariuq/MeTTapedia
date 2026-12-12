module

public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Correspondence

/-!
# Replication as read occurrences: π with replication on the ledger store

The named π-calculus with input-guarded replication is placed on the ledger store over ground atoms (`Ledger.store`),
as π with restriction is (`Restriction.store`), with one more rule.

* **Replicated communication** (`replicated`): a firing *reads* an atom `!x(y).R`, *takes* an atom `x̄z`, and makes the
  continuation `R{z/y}`. The replicated atom stays where it is: a read occurrence is in the footprint of a firing and
  not in its take. The restrictions inside a continuation are issued by `issue`, one fresh name for each copy.
* **A firing read back** (`Restriction.readback_before`, `Restriction.readback_after`, `Restriction.potential_after`,
  `Restriction.communicate_observed`, `Restriction.heating_silent`): the lemmas of π with restriction hold for the
  ledger store under any rules, so they read the firings of this store too. Read occurrences are kept.
* **Heating is silent, communication is observed** (`readStep`): splitting, clearing and issuing keep the state read
  back up to structural congruence and lower the potential. A communication and a replicated communication are
  reductions of the process read back. A replicated atom is never taken: it has no unheated structure, and no rule
  unfolds it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Replication

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name Congruent parList nuList_congruent parList_perm
  reduces_of_congruent reduces_nuList reduces_parLeft)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir naming rule Enumerates)
open Mettapedia.GSLT.Compilation.Hosting.Restriction (hidden PiRule State readback Shows source potential
  readback_before readback_after observed_of_reduces communicate_observed heating_silent)

/-! ## Replicated communication, and the store -/

/-- **Replicated communication**: it reads the replicated input `!x(y).R`, takes the output `x̄z`, and makes the
continuation `R{z/y}`. -/
def replicated (x y z : Name) (R : Process) : RuleInstance Process :=
  rule [.output x z] [.replicate x y R] [R.substitute y z]

/-- **π's rules with replication**: the four rules of π with restriction, and replicated communication. -/
def RepRule (publicNames : Finset Name) (r : RuleInstance Process) (fresh : List Name) : Prop :=
  PiRule publicNames r fresh ∨ ∃ (x y z : Name) (R : Process), r = replicated x y z R ∧ fresh = []

/-- **The store**: the ledger store over processes, under π's rules with replication. -/
abbrev store (publicNames : Finset Name) := Ledger.store (hidden publicNames) (RepRule publicNames)

/-- **The store as a system**: its admitted firings. -/
abbrev target (publicNames : Finset Name) : GSLT := Ledger.target (hidden publicNames) (RepRule publicNames)

/-! ## The relation -/

/-- **A sound state**: its equations are trivial, every hidden name of an atom is issued (the ledger's
`Invariant`), and no issued name is public. Atoms may be replicated inputs. -/
structure Sound (publicNames : Finset Name) (σ : State) : Prop where
  trivialEquations : ∀ e ∈ σ.1.equations, e.1 = e.2
  issued : Invariant (naming (hidden publicNames)) σ
  issuedHidden : ∀ n ∈ σ.2, n ∉ publicNames

/-- **A state of the store related to a source state**: a sound state that shows it. -/
structure Related (publicNames : Finset Name) (a : Pattern) (σ : State) : Prop where
  sound : Sound publicNames σ
  shows : Shows a σ

/-! ## A replicated communication read back, under any rules -/

section Firing

variable {publicNames : Finset Name} {Rules : RuleInstance Process → List Name → Prop} {σ : State}
  {f : Fir Process × List Name}

/-- **A replicated communication is a reduction of the process read back**: the replicated input unfolds one copy,
which communicates with the output, and stays beside the continuation. -/
theorem replicated_reduces (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f) {x y z : Name}
    {R : Process} (hrule : f.1.rule = replicated x y z R) {names : List Name} {occurrences : List (Occ Process)}
    (enumerates : Enumerates σ names occurrences)
    (perm : occurrences.Perm (f.1.selection.taken ++ occurrences.filter fun o => o ∉ f.1.selection.taken)) :
    Nonempty (readback names occurrences ⇝
      readback names (f.1.selection.made ++ occurrences.filter fun o => o ∉ f.1.selection.taken)) := by
  have inRead : Process.replicate x y R ∈ f.1.selection.read.map Prod.fst := by
    rw [Ledger.read_labels admitted, hrule]
    simp [replicated, rule]
  obtain ⟨server, serverRead, isServer⟩ := List.mem_map.mp inRead
  have serverRest : server ∈ occurrences.filter fun o => o ∉ f.1.selection.taken := by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨(enumerates.mem_occurrences server).mpr (Ledger.read_present admitted serverRead),
      Ledger.read_not_taken admitted serverRead⟩
  have restPerm := (List.perm_cons_erase serverRest).map Prod.fst
  rw [List.map_cons, isServer] at restPerm
  have before := readback_before admitted (names := names) perm
  rw [readback_after admitted names occurrences]
  rw [hrule] at before ⊢
  simp only [replicated, rule, List.cons_append, List.nil_append, parList] at before ⊢
  have unfold : Congruent (Process.replicate x y R) (Process.input x y R ||| Process.replicate x y R) :=
    ⟨.replicate_unfold x y R⟩
  refine reduces_of_congruent (before.trans (nuList_congruent names ?_))
    (reduces_nuList names (reduces_parLeft _ ⟨.comm x y z R⟩))
    (nuList_congruent names (Congruent.par (Congruent.refl _) (parList_perm restPerm).symm))
  refine (Congruent.par (Congruent.refl _) ((parList_perm restPerm).trans
    ((Congruent.par unfold (Congruent.refl _)).trans (Congruent.assoc _ _ _)))).trans ?_
  exact (Congruent.assoc _ _ _).symm.trans (Congruent.par (Congruent.comm _ _) (Congruent.refl _))

/-- **Replicated communication is observed**: from a state that shows a source state, a replicated communication is
a source step to the state its result shows. -/
theorem replicated_observed {a : Pattern} (shows : Shows a σ)
    (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f) {x y z : Name} {R : Process}
    (hrule : f.1.rule = replicated x y z R) (hfresh : f.2 = []) :
    ∃ b, source.Step a b ∧ Shows b ((Ledger.store (hidden publicNames) Rules).result (s := σ) f admitted) :=
  observed_of_reduces shows admitted hfresh fun enumerates perm =>
    replicated_reduces admitted hrule enumerates perm

end Firing

/-! ## The step read back -/

section Step

variable {publicNames : Finset Name} {σ : State} {f : Fir Process × List Name}

/-- **Every admitted firing keeps a state sound.** -/
theorem sound_after (sound : Sound publicNames σ) (admitted : (store publicNames).Admits (s := σ) f) :
    Sound publicNames ((store publicNames).result (s := σ) f admitted) := by
  refine ⟨Ledger.equations_after admitted, Ledger.invariant_after admitted sound.issued, fun n member => ?_⟩
  rcases (Ledger.ledger_after admitted).mp member with old | new
  · exact sound.issuedHidden n old
  · rcases Ledger.rules_of admitted with (⟨_, _, _, _, _, hfresh⟩ | ⟨_, _, _, hfresh⟩ | ⟨_, hfresh⟩ |
        ⟨_, _, m, notPublic, _, hfresh⟩) | ⟨_, _, _, _, _, hfresh⟩ <;> rw [hfresh] at new
    · exact absurd new List.not_mem_nil
    · exact absurd new List.not_mem_nil
    · exact absurd new List.not_mem_nil
    · rw [List.mem_singleton] at new
      subst new
      exact notPublic
    · exact absurd new List.not_mem_nil

/-- **Every firing from a related state is silent or observed.** Splitting, clearing and issuing keep the source
state and lower the potential; a communication and a replicated communication are source steps to the states their
results show. -/
theorem readStep {a : Pattern} {σ' : State} (related : Related publicNames a σ)
    (step : (target publicNames).Step σ σ') :
    (Related publicNames a σ' ∧ potential σ' < potential σ) ∨
      ∃ b, source.Step a b ∧ Related publicNames b σ' ∧ Shows b σ' := by
  obtain ⟨f, admitted, rfl⟩ := step
  have sound := sound_after related.sound admitted
  rcases Ledger.rules_of admitted with (⟨x, y, z, R, hrule, hfresh⟩ | heating) | ⟨x, y, z, R, hrule, hfresh⟩
  · obtain ⟨b, stepped, shows⟩ := communicate_observed related.shows admitted hrule hfresh
    exact .inr ⟨b, stepped, ⟨sound, shows⟩, shows⟩
  · obtain ⟨shows, lower⟩ := heating_silent related.sound.issued related.shows admitted heating
    exact .inl ⟨⟨sound, shows⟩, lower⟩
  · obtain ⟨b, stepped, shows⟩ := replicated_observed related.shows admitted hrule hfresh
    exact .inr ⟨b, stepped, ⟨sound, shows⟩, shows⟩

end Step

#print axioms replicated_reduces
#print axioms replicated_observed
#print axioms sound_after
#print axioms readStep

end Mettapedia.GSLT.Compilation.Hosting.Replication
