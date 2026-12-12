module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoInstance
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical

/-! # Checked replay of the compiled closed ρ program

A replay names the actual participating occurrences and supplies a closed
instance of one compiled rule. The successor is the symbolic firing's
result, not a separately implemented communication or heating operation.
The carried grounding lets a trace inspect that result without solving
the accumulated equations again. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical (lexCanon lexCanon_eq_iff)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

abbrev Proc := G [] .pr
abbrev Names := G [] .nm

inductive Kind where
  | heat | clearBag | clearUnit | comm
  deriving DecidableEq, Repr

def Kind.reaction : Kind → Reaction sig rhoFormer.proc
  | .heat => rhoFormer.heat
  | .clearBag => rhoFormer.clearBag
  | .clearUnit => rhoFormer.clearUnit
  | .comm => rhoComm

/-- The site of each kind's rule in the compiled program. -/
def Kind.site : (k : Kind) → (compile rhoTyped).Occurrences (rhoFormer.reactionRule k.reaction)
  | .heat => rhoTyped.heatSite
  | .clearBag => rhoTyped.clearBagSite
  | .clearUnit => rhoTyped.clearUnitSite
  | .comm => rhoTyped.reactionSite (i := 0) rfl

/-- A grounded observation of the actual symbolic state. A grounding is
not a normalization of the state: open declarations remain in it. -/
structure Snapshot where
  state : State
  ground : Grounding sig state.frame
  solves : GroundSolves ground state.knowledge

def Snapshot.initial (p : Proc) : Snapshot where
  state := ByInstantiation.initialState p
  ground := fun e => nomatch e
  solves := fun _ member => nomatch member

def procLabel : Observation sig (noUnknowns sig) → Option Proc
  | ⟨[], .pr, t⟩ => some t
  | _ => none

/-- Only present occurrences may be read, even if an old label is still
defined at a retired identifier. -/
def Snapshot.lookup (s : Snapshot) (o : Nat) : Option Proc :=
  if o ∈ s.state.present then
    procLabel (instantiateObservation s.ground (s.state.label o))
  else none

theorem Snapshot.lookup_label {s : Snapshot} {o : Nat} {t : Proc} (found : s.lookup o = some t) :
    instantiateObservation s.ground (s.state.label o) = rhoFormer.obs t := by
  unfold lookup at found
  split at found
  · unfold procLabel at found
    split at found
    · rename_i same
      cases found
      exact same
    · cases found
  · contradiction

structure Proposal (s : Snapshot) where
  kind : Kind
  taken : List Nat
  made : List Nat
  instanceOf : Grounding sig kind.reaction.frame
  matched : List.Forall₂ (fun t o => rhoSimilarity.similar (rhoFormer.obs (instantiate instanceOf t))
    (instantiateObservation s.ground (s.state.label o))) kind.reaction.take taken

structure Publication {s : Snapshot} (p : Proposal s) where
  takenDistinct : p.taken.Nodup
  takenPresent : ∀ o ∈ p.taken, o ∈ s.state.present
  madeDistinct : p.made.Nodup
  madeFresh : ∀ o ∈ p.made, o ∉ s.state.present
  madeLength : p.made.length = p.kind.reaction.make.length

abbrev Proposal.firing {s : Snapshot} (p : Proposal s) : SoupFiring (compile rhoTyped) s.state :=
  reactionFiring rhoFormer s.state p.kind.reaction p.kind.site p.taken p.made

theorem Publication.admitted {s : Snapshot} {p : Proposal s} (ok : Publication p) :
    p.firing.Admits (knowledgeOf rhoSimilarity) s.state :=
  reactionFiring_admits rhoSimilarity rhoFormer p.kind.reaction p.kind.site s.solves p.instanceOf
    ok.takenDistinct ok.takenPresent p.matched ok.madeDistinct ok.madeFresh ok.madeLength

def Publication.result {s : Snapshot} {p : Proposal s} (_ok : Publication p) : Snapshot where
  state := p.firing.result (knowledgeOf rhoSimilarity) s.state
  ground := firingGrounding rhoFormer p.kind.reaction s.ground p.instanceOf
  solves := reactionFiring_solves rhoSimilarity rhoFormer p.kind.reaction p.kind.site
    s.solves p.instanceOf p.made p.matched

theorem Publication.step {s : Snapshot} {p : Proposal s} (ok : Publication p) :
    rhoTarget.Step s.state ok.result.state :=
  ⟨p.firing, ok.admitted, rfl⟩

theorem Publication.admin {s : Snapshot} {p : Proposal s} (ok : Publication p)
    (silent : p.kind ≠ .comm) : Administers s.state ok.result.state := by
  refine ⟨p.firing, ?_, ok.admitted, rfl⟩
  change rhoFormer.reactionRule p.kind.reaction = heatRule ∨
    rhoFormer.reactionRule p.kind.reaction = clearBagRule ∨
    rhoFormer.reactionRule p.kind.reaction = clearZeroRule
  cases k : p.kind
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact (silent k).elim

theorem Publication.comm {s : Snapshot} {p : Proposal s} (ok : Publication p)
    (visible : p.kind = .comm) : Communicates s.state ok.result.state := by
  refine ⟨p.firing, ?_, ok.admitted, rfl⟩
  change rhoFormer.reactionRule p.kind.reaction = commRule
  rw [visible]
  rfl

theorem Publication.present {s : Snapshot} {p : Proposal s} (ok : Publication p) :
    ok.result.state.present = (s.state.present \ p.taken.toFinset) ∪ p.made.toFinset := rfl

theorem Publication.kept {s : Snapshot} {p : Proposal s} (ok : Publication p) {o : Nat}
    (present : o ∈ s.state.present) (retained : o ∉ p.taken) : ok.result.lookup o = s.lookup o := by
  have notMade := fun inside => ok.madeFresh o inside present
  have present' : o ∈ ok.result.state.present := by simp [ok.present, present, retained]
  have labels := (reactionFiring_labels rhoSimilarity rhoFormer p.kind.reaction p.kind.site
    s.ground p.instanceOf ok.admitted.1).1 o notMade
  unfold Snapshot.lookup
  rw [ite_eq_left present', ite_eq_left present]
  exact congrArg procLabel labels

/-- A request selects the participants and supplies fresh result coordinates.
It does not supply the terms to be published. -/
inductive Edit where
  | heat (root item rest : Nat)
  | clearBag (root : Nat)
  | clearUnit (root : Nat)
  | comm (input output result : Nat)
  deriving Repr

theorem matchedLookup {s : Snapshot} {o : Nat} {t u : Proc}
    (readout : s.lookup o = some u) (related : Similar t u) :
    rhoSimilarity.similar (rhoFormer.obs t) (instantiateObservation s.ground (s.state.label o)) := by
  rw [Snapshot.lookup_label readout]
  exact .mk related

private theorem closedNameMatch {a b : Names} (ha : Closed a) (hb : Closed b)
    (same : lexCanon (read a) = lexCanon (read b)) : Similar a b := by
  have eq := (lexCanon_eq_iff _ _).mp same
  exact .name ha hb (StructuralCongruence.trans _ _ _ (Canonical.canonicalize_sound _)
    (eq ▸ StructuralCongruence.symm _ _ (Canonical.canonicalize_sound _)))

/-- Determine the local instance from the selected labels. Similarity of
closed channels is used only in communication. In particular a prime
is not a heatable bag just because it is congruent to a singleton bag. -/
def Edit.propose (s : Snapshot) : Edit → Option (Proposal s)
  | .heat root item rest =>
    match eqn : s.lookup root with
    | some (.op (.inl .bag) (.cons (.op (.inl .pcons) (.cons a (.cons l .nil))) .nil)) =>
      let h := rhoFormer.heatGrounding a l
      some ⟨.heat, [root], [item,rest], h, .cons (matchedLookup eqn (by
        change Similar (instantiate h rhoFormer.heatTake) (bagT (pconsT a l))
        rw [rhoFormer.instantiate_heatTake]
        exact similar_refl _)) .nil⟩
    | _ => none
  | .clearBag root =>
    match eqn : s.lookup root with
    | some (.op (.inl .bag) (.cons (.op (.inl .pnil) .nil) .nil)) =>
      some ⟨.clearBag, [root], [], (fun e => nomatch e), .cons (matchedLookup eqn (similar_refl _)) .nil⟩
    | _ => none
  | .clearUnit root =>
    match eqn : s.lookup root with
    | some (.op (.inl .zero) .nil) =>
      some ⟨.clearUnit, [root], [], (fun e => nomatch e), .cons (matchedLookup eqn (similar_refl _)) .nil⟩
    | _ => none
  | .comm input output result =>
    match eqIn : s.lookup input, eqOut : s.lookup output with
    | some (.op (.inl .input) (.cons a (.cons body .nil))),
        some (.op (.inl .output) (.cons b (.cons payload .nil))) =>
      if eq : Closed a ∧ Closed b ∧ lexCanon (read a) = lexCanon (read b) then
        let h : Assignment commArity (noUnknowns sig) := fun
          | .channel => a
          | .body => body
          | .payload => payload
        some ⟨.comm, [input,output], [result], h,
          .cons (matchedLookup eqIn (by
            change Similar (instantiate h commInput) (inputT a body)
            rw [instantiate_commInput h]
            exact similar_refl _))
            (.cons (matchedLookup eqOut (by
              change Similar (instantiate h commOutput) (outputT b payload)
              rw [instantiate_commOutput h]
              exact .output (closedNameMatch eq.1 eq.2.1 eq.2.2) (similar_refl _))) .nil)⟩
      else none
    | _, _ => none

structure Checked (s : Snapshot) where
  proposal : Proposal s
  publication : Publication proposal

def Edit.check (s : Snapshot) (edit : Edit) : Option (Checked s) := do
  let p ← edit.propose s
  if ok : p.taken.Nodup ∧ (p.taken.all fun o => decide (o ∈ s.state.present)) = true ∧
      p.made.Nodup ∧ (p.made.all fun o => decide (o ∉ s.state.present)) = true ∧
      p.made.length = p.kind.reaction.make.length then
    return ⟨p, ⟨ok.1, fun o mem => of_decide_eq_true (List.all_eq_true.mp ok.2.1 o mem),
      ok.2.2.1, fun o mem => of_decide_eq_true (List.all_eq_true.mp ok.2.2.2.1 o mem), ok.2.2.2.2⟩⟩
  else none

def Edit.run (s : Snapshot) (edit : Edit) : Option Snapshot :=
  (edit.check s).map (fun c => c.publication.result)

theorem Edit.run_sound {s t : Snapshot} {edit : Edit} (run : edit.run s = some t) :
    rhoTarget.Step s.state t.state := by
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp run
  exact c.publication.step

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay
