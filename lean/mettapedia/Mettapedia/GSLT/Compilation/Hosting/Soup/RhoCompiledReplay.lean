module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoInstance
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoChannelMembers
public import Mettapedia.GSLT.Readers.Rho.Execution
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical

/-! # Checked replay of the compiled closed ρ program

A replay names the actual participating occurrences and supplies a closed
instance of one compiled rule. The successor is the symbolic firing's
result, not a separately implemented communication or heating operation.
The carried grounding lets a trace inspect that result without solving
the accumulated equations again.

For a checked mrho process, `beginItem` prepares the initial state.
`Snapshot.communications` lists the physical choices and `accept` takes
one of them. `occurrence_permutation` compares the entire list to the
source enumeration. `from_item_iff` characterizes finite replay up to
the source equations. Coordinates belong to the current state. -/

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

/-- A view of the outer form of a process row. The continuation of
an input keeps both its binders, including the process variable. -/
inductive Head where
  | zero
  | nil
  | cons (a : Proc) (l : G [] .ps)
  | input (channel : Names) (body : G [.nm,.pr] .pr)
  | output (channel : Names) (payload : Proc)
  | drop (p : Proc)

def Head.term : Head → Proc
  | .zero => zeroT
  | .nil => bagT pnilT
  | .cons a l => bagT (pconsT a l)
  | .input c b => inputT c b
  | .output c p => outputT c p
  | .drop p => dropqT p

def Head.decompose : (p : Proc) → {x : Head // x.term = p}
  | .var v => nomatch v
  | .op (.inl .zero) .nil => ⟨.zero, rfl⟩
  | .op (.inl .bag) (.cons (.var v) .nil) => nomatch v
  | .op (.inl .bag) (.cons (.op (.inl .pnil) .nil) .nil) => ⟨.nil, rfl⟩
  | .op (.inl .bag) (.cons (.op (.inl .pcons) (.cons a (.cons l .nil))) .nil) => ⟨.cons a l, rfl⟩
  | .op (.inl .bag) (.cons (.op (.inr o) _) .nil) => o.key.elim
  | .op (.inl .input) (.cons a (.cons b .nil)) => ⟨.input a b, rfl⟩
  | .op (.inl .output) (.cons a (.cons q .nil)) => ⟨.output a q, rfl⟩
  | .op (.inl .dropq) (.cons q .nil) => ⟨.drop q, rfl⟩
  | .op (.inr o) _ => o.key.elim

theorem Head.decompose_term (x : Head) : (Head.decompose x.term).val = x := by cases x <;> rfl

def Snapshot.inspect (s : Snapshot) (i : ℕ) : Option {x : Head // s.lookup i = some x.term} :=
  (s.lookup i).attach.map fun t =>
    let part := Head.decompose t.val
    Subtype.mk part.val (t.property.trans (congrArg some part.property.symm))

theorem Snapshot.inspected {s : Snapshot} {i : ℕ} (x : Head) (h : s.lookup i = some x.term) :
    s.inspect i = some ⟨x,h⟩ := by
  unfold inspect
  apply Option.map_eq_some_iff.mpr
  refine ⟨⟨x.term,?_⟩,?_,Subtype.ext (Head.decompose_term x)⟩
  · exact h
  · simp [Option.attach,h]

/-- Determine the local instance from the selected labels. Similarity of
closed channels is used only in communication. In particular a prime
is not a heatable bag just because it is congruent to a singleton bag. -/
def Edit.propose (s : Snapshot) : Edit → Option (Proposal s)
  | .heat root item rest =>
    match s.inspect root with
    | some ⟨.cons a l,eqn⟩ =>
      let h := rhoFormer.heatGrounding a l
      some ⟨.heat, [root], [item,rest], h, .cons (matchedLookup eqn (by
        change Similar (instantiate h rhoFormer.heatTake) (bagT (pconsT a l))
        rw [rhoFormer.instantiate_heatTake]
        exact similar_refl _)) .nil⟩
    | _ => none
  | .clearBag root =>
    match s.inspect root with
    | some ⟨.nil,eqn⟩ =>
      some ⟨.clearBag, [root], [], (fun e => nomatch e), .cons (matchedLookup eqn (similar_refl _)) .nil⟩
    | _ => none
  | .clearUnit root =>
    match s.inspect root with
    | some ⟨.zero,eqn⟩ =>
      some ⟨.clearUnit, [root], [], (fun e => nomatch e), .cons (matchedLookup eqn (similar_refl _)) .nil⟩
    | _ => none
  | .comm input output result =>
    match s.inspect input, s.inspect output with
    | some ⟨.input a body,eqIn⟩, some ⟨.output b payload,eqOut⟩ =>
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

/-! ## Grounded rows and their physical identities -/

open Canonical (canonicalize)
open CanonicalBag LanguageDefGSLT
open FragmentsOfTheStep.ReflectiveCalculus (primes_canonicalize)
open RhoOccurrenceAlignment

variable {s : Snapshot} {P : RhoProcess} {v : ReadValue}

def Snapshot.value (s : Snapshot) (i : ℕ) : Proc := (s.lookup i).getD zeroT

theorem Snapshot.agrees (rep : RepresentsBy s.state P v) {i : ℕ} (mem : i ∈ s.state.present) :
    s.lookup i = some (s.value i) ∧ Similar (s.value i) (v i) := by
  obtain ⟨u,atRow,same⟩ := rep.determined s.ground s.solves i mem
  have found : s.lookup i = some u := by
    rw [Snapshot.lookup,ite_eq_left mem]
    exact congrArg procLabel atRow
  rw [value,found]
  exact ⟨rfl,same⟩

/-- A stored grounding gives an actual representative of every live
row. The weight used to expose the prime rows is independent of it. -/
theorem Snapshot.grounded (s : Snapshot) (rep : RepresentsBy s.state P v) :
    RepresentsBy s.state P s.value ∧ weightOf s.state.present s.value = weightOf s.state.present v := by
  refine ⟨⟨rep.solvable,?_,?_,?_⟩,?_⟩
  · intro g ok i mem
    obtain ⟨u,atRow,same⟩ := rep.determined g ok i mem
    exact ⟨u,atRow,similar_trans same (similar_symm (agrees rep mem).2)⟩
  · exact fun i mem => similar_safe (similar_symm (agrees rep mem).2) 0 (rep.closed i mem)
  · rw [← rep.inventory_eq]
    exact Finset.sum_congr rfl fun i mem => by
      rw [← primes_canonicalize,← primes_canonicalize (read (v i)),similar_canonical (agrees rep mem).2]
  · exact Finset.sum_congr rfl fun i mem => similar_spine (agrees rep mem).2

abbrev RepresentsHere (s : Snapshot) (P : RhoProcess) := RepresentsBy s.state P s.value

def Snapshot.fresh (s : Snapshot) := s.state.present.sup id + 1

theorem Snapshot.outside (s : Snapshot) {o : ℕ} (large : s.fresh ≤ o) :
    o ∉ s.state.present := by
  intro mem
  have le : o ≤ s.state.present.sup id := Finset.le_sup (f := id) mem
  unfold fresh at large
  omega

theorem commit_ready (rep : RepresentsHere s P) {e : RhoOccurrenceAlignment.Event}
    (ready : Ready s.state s.value e) {r : ℕ} (fresh : r ∉ s.state.present) :
    ∃ t, Edit.run s (.comm e.receiver e.sender r) = some t := by
  obtain ⟨a,b,c,q,first,second,ca,cc,channels⟩ := ready.matches rep
  have input := (Snapshot.agrees rep ready.receiver_mem).1.trans (congrArg some first)
  have output := (Snapshot.agrees rep ready.sender_mem).1.trans (congrArg some second)
  have equal := (lexCanon_eq_iff _ _).mpr channels
  have hin := Snapshot.inspected (.input a b) input
  have hout := Snapshot.inspected (.output c q) output
  have ok : Closed a ∧ Closed c ∧ lexCanon (read a) = lexCanon (read c) := ⟨ca,cc,equal⟩
  simp only [Edit.run, Edit.check, Edit.propose, hin, hout]
  rw [dite_eq_left ok]
  simp [ready.receiver_mem, ready.sender_mem, ready.distinct, fresh, Kind.reaction]
  rfl

theorem Edit.used {edit : Edit} {c : Checked s} (checked : Edit.check s edit = some c) :
    Edit.propose s edit = some c.proposal := by
  simp only [Edit.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
  obtain ⟨p,hp,rest⟩ := checked
  split at rest
  · cases rest
    exact hp
  · cases rest

theorem selected_of_commit {i j r : ℕ} {t : Snapshot}
    (h : Edit.run s (.comm i j r) = some t) : Selected s.state i j t.state := by
  obtain ⟨c, checked, rfl⟩ := Option.map_eq_some_iff.mp h
  have info : c.proposal.kind = Kind.comm ∧ c.proposal.taken = [i,j] := by
    have hp := Edit.used checked
    rw [Edit.propose.eq_4] at hp
    split at hp
    · split at hp
      · rw [← Option.some.inj hp]
        exact ⟨rfl,rfl⟩
      · cases hp
    · cases hp
  refine ⟨c.proposal.firing, ?_, c.publication.admitted,info.2,rfl⟩
  change rhoFormer.reactionRule c.proposal.kind.reaction = commRule
  rw [info.1]
  rfl

/-! ## Exposing the parallel components -/

abbrev Hot (s : Snapshot) := ∀ i ∈ s.state.present, spine (s.value i) = 0

def Snapshot.active (s : Snapshot) : Option ℕ :=
  (s.state.present.sort (· ≤ ·)).find? fun i => spine (s.value i) != 0

theorem Snapshot.hot (s : Snapshot) : s.active = none ↔ Hot s := by
  simp [Snapshot.active,List.find?_eq_none,Hot]

/-- Selection proposes a single administrative firing at a non-prime row. -/
def Snapshot.advance (s : Snapshot) (o : ℕ) : Option Snapshot :=
  match s.inspect o with
  | some ⟨.zero,_⟩ => Edit.run s (.clearUnit o)
  | some ⟨.nil,_⟩ => Edit.run s (.clearBag o)
  | some ⟨.cons ..,_⟩ => Edit.run s (.heat o s.fresh (s.fresh+1))
  | _ => none

theorem heatable (rep : RepresentsHere s P) {o : ℕ} (choice : s.active = some o) :
    ∃ u, s.advance o = some u ∧ Administers s.state u.state := by
  have present : o ∈ s.state.present := by
    simpa using List.mem_of_find?_eq_some choice
  have positive : spine (s.value o) ≠ 0 := by
    simpa using List.find?_some choice
  have found := (Snapshot.agrees rep present).1
  have outside := s.outside (o := s.fresh) le_rfl
  have further := s.outside (o := s.fresh + 1) (by omega)
  suffices ∃ e : Edit, s.advance o = Edit.run s e ∧
      (∃ t, Edit.run s e = some t) ∧ ∀ p, Edit.propose s e = some p → p.kind ≠ .comm by
    obtain ⟨e,how,⟨t,run⟩,kind⟩ := this
    obtain ⟨c,checked,rfl⟩ := Option.map_eq_some_iff.mp run
    exact ⟨_,how.trans run,c.publication.admin (kind _ (Edit.used checked))⟩
  rcases spine_pos_shape (s.value o) positive with zero | empty | ⟨a,l,bag⟩
  · have look := Snapshot.inspected .zero (found.trans (congrArg some zero))
    refine ⟨.clearUnit o,by simp [Snapshot.advance,look],?_⟩
    simp [Edit.run,Edit.check,Edit.propose,look,present,Kind.reaction]
  · have look := Snapshot.inspected .nil (found.trans (congrArg some empty))
    refine ⟨.clearBag o,by simp [Snapshot.advance,look],?_⟩
    simp [Edit.run,Edit.check,Edit.propose,look,present,Kind.reaction]
  · have look := Snapshot.inspected (.cons a l) (found.trans (congrArg some bag))
    refine ⟨.heat o s.fresh (s.fresh+1),by simp [Snapshot.advance,look],?_⟩
    simp [Edit.run,Edit.check,Edit.propose,look,present,outside,further,Kind.reaction]
    rfl

abbrev rank (s : Snapshot) := weightOf s.state.present s.value

theorem smaller {u : Snapshot} (rep : RepresentsHere s P) (step : Administers s.state u.state) :
    RepresentsHere u P ∧ rank u < rank s := by
  obtain ⟨w,represented,less⟩ := administration_decreases rep step
  obtain ⟨actual,same⟩ := u.grounded represented
  exact ⟨actual,same.trans_lt less⟩

abbrev Valid (s : Snapshot) := ∃ P : RhoProcess, RepresentsHere s P

theorem represented {s : Snapshot} (rep : Represents s.state P) : RepresentsHere s P := by
  obtain ⟨v,hv⟩ := rep
  exact (s.grounded hv).1

theorem decreases {u : Snapshot} (known : Valid s) (step : Administers s.state u.state) :
    Valid u ∧ rank u < rank s := by
  obtain ⟨P,rep⟩ := known
  obtain ⟨after,less⟩ := smaller rep step
  exact ⟨⟨P,after⟩,less⟩

/-- Decompose the parallel spine. The represented process is unchanged.
The rank proof is erased and the caller need not supply fuel. -/
def Snapshot.expose (s : Snapshot) (known : Valid s) :
    {t : Snapshot // Hot t ∧ Valid t ∧ Relation.ReflTransGen ByInstantiation.Administers s.state t.state} :=
  match h : s.active with
  | none => ⟨s,s.hot.mp h,known,.refl⟩
  | some i =>
    have ok : ∃ u, s.advance i = some u ∧ Administers s.state u.state := by
      obtain ⟨_,rep⟩ := known
      exact heatable rep h
    have existsRow : (s.advance i).isSome := Option.isSome_iff_exists.mpr (ok.imp fun _ v => v.1)
    let t := (s.advance i).get existsRow
    have step : Administers s.state t.state := by
      obtain ⟨u,go,step⟩ := ok
      have same : t = u := Option.some.inj ((Option.some_get existsRow).trans go)
      exact same.symm ▸ step
    have progress := decreases (u := t) known step
    let stopped := Snapshot.expose t progress.1
    Subtype.mk stopped.val ⟨stopped.property.1,stopped.property.2.1,.head step stopped.property.2.2⟩
termination_by rank s
decreasing_by exact progress.2

abbrev Prepared := {s : Snapshot // Hot s ∧ Valid s}

def prepare (s : Snapshot) (known : Valid s) : Prepared :=
  let t := s.expose known
  Subtype.mk t.val ⟨t.property.1,t.property.2.1⟩

theorem prepare_keeps (known : Valid s) (rep : Represents s.state P) :
    Represents (prepare s known).val.state P := by
  suffices ∀ z, Relation.ReflTransGen ByInstantiation.Administers s.state z → Represents z P from
    this _ (s.expose known).property.2.2
  intro z path
  induction path with
  | refl => exact rep
  | tail _ step given =>
    obtain ⟨v,ok⟩ := given
    obtain ⟨v',yes,_⟩ := administration_decreases ok step
    exact ⟨v',yes⟩

#print axioms Snapshot.expose

/-! ## Communication choices -/

/-- For one receiver, collect the senders on its canonical channel.
No continuation is instantiated during candidate discovery. -/
def Snapshot.partners (s : Snapshot) (i : ℕ) : Finset ℕ :=
  match inKey (canonicalize (read (s.value i))) with
  | none => ∅
  | some c => senders s.state s.value c

/-- The order on identifiers fixes the enumeration. Repeated messages
stay distinct because they came from different occurrences. -/
def Snapshot.communications (s : Snapshot) : List (ℕ × ℕ) :=
  (s.state.present.sort (· ≤ ·)).flatMap fun i =>
    ((s.partners i).sort (· ≤ ·)).map fun j => (i,j)

theorem Snapshot.distinct (s : Snapshot) : s.communications.Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro i _
    exact (Finset.sort_nodup _ _).map (fun _ _ h => congrArg Prod.snd h)
  · refine (Finset.sort_nodup _ _).imp ?_
    intro i j diff pair hi hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,same⟩ := List.mem_map.mp hj
    exact diff (congrArg Prod.fst same.symm)

theorem Snapshot.mem (rep : RepresentsHere s P) (hot : Hot s) {i j : ℕ} :
    (i,j) ∈ s.communications ↔
      ∃ r : CanonicalReaction.GroundComm, Ready s.state s.value ⟨i,j,r⟩ := by
  have look : (i,j) ∈ s.communications ↔ i ∈ s.state.present ∧ j ∈ s.partners i := by
    simp [Snapshot.communications]
  rw [look]
  constructor
  · rintro ⟨live,partner⟩
    unfold Snapshot.partners at partner
    split at partner
    · simp at partner
    · rename_i c atKey
      have inside : i ∈ receivers s.state s.value c := Finset.mem_filter.mpr ⟨live,atKey⟩
      obtain ⟨r,_,ok⟩ := (RhoOccurrenceAlignment.partners rep hot).mp ⟨inside,partner⟩
      exact ⟨r,ok⟩
  · rintro ⟨r,ready⟩
    obtain ⟨left,right⟩ := (RhoOccurrenceAlignment.partners rep hot (c := canonicalize r.inputChannel)
      (i := i) (j := j)).mpr ⟨r,rfl,ready⟩
    obtain ⟨live,atKey⟩ := Finset.mem_filter.mp left
    exact ⟨live,by rw [Snapshot.partners,atKey]; exact right⟩

theorem commit_listed (rep : RepresentsHere s P) (hot : Hot s) {i j : ℕ}
    (mem : (i,j) ∈ s.communications) :
    ∃ t, Edit.run s (.comm i j s.fresh) = some t := by
  obtain ⟨_,ready⟩ := (Snapshot.mem rep hot).mp mem
  exact commit_ready rep ready (s.outside le_rfl)

def coordinates {st : State} (a : Alignment P st v) (f : Direct P) : ℕ × ℕ :=
  ((participants a f).1.1,(participants a f).2.1)

theorem coordinates_injective {st : State} (a : Alignment P st v) :
    Function.Injective (coordinates a) :=
  fun _ _ h => participants_injective a (Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h)))

theorem communications_iff (rep : RepresentsHere s P) (hot : Hot s)
    (a : Alignment P s.state s.value) (ij : ℕ × ℕ) :
    ij ∈ s.communications ↔ ∃! f : Direct P, coordinates a f = ij := by
  rcases ij with ⟨i,j⟩
  rw [Snapshot.mem rep hot]
  constructor
  · rintro ⟨r,ready⟩
    obtain ⟨f,same⟩ := exhaustive rep a
      ⟨(⟨i,ready.receiver_mem⟩,⟨j,ready.sender_mem⟩),ready_fires rep ready⟩
    have ids : coordinates a f = (i,j) := by rw [coordinates,same]
    exact ⟨f,ids,fun g h => coordinates_injective a (h.trans ids.symm)⟩
  · rintro ⟨f,ids,_⟩
    have one : (event a f).receiver = i := congrArg Prod.fst ids
    have two : (event a f).sender = j := congrArg Prod.snd ids
    rw [← one,← two]
    exact ⟨f.rule,ready_of_direct a hot f⟩

/-- Exact agreement with the source occurrence enumeration, up to
ordering of the list and the chosen numbering of equal source rows. -/
theorem occurrence_permutation (rep : RepresentsHere s P) (hot : Hot s)
    (a : Alignment P s.state s.value) :
    s.communications.Perm ((CanonicalReactionOccurrences.Enumeration.firings (fromProcess P)).map (coordinates a)) := by
  refine List.perm_ext_iff_of_nodup s.distinct
    ((CanonicalReactionOccurrences.Enumeration.firings_nodup _).map (coordinates_injective a)) |>.mpr ?_
  intro ij
  rw [communications_iff rep hot a,List.mem_map]
  exact ⟨fun ⟨f,h,_⟩ => ⟨f,CanonicalReactionOccurrences.Enumeration.mem_firings _ f,h⟩,
    fun ⟨f,_,h⟩ => ⟨f,h,fun g k => coordinates_injective a (k.trans h.symm)⟩⟩

theorem effect_of_choice (rep : RepresentsHere s P) (a : Alignment P s.state s.value)
    (f : Direct P) {r : ℕ} {u : Snapshot}
    (h : Edit.run s (.comm (coordinates a f).1 (coordinates a f).2 r) = some u) :
    Represents u.state (toProcess f.target) :=
  (residual a rep f (selected_of_commit h)).2

theorem public_iff (rep : RepresentsHere s P) (hot : Hot s) (Q : RhoProcess) :
    rhoLanguageDefGSLT.Step P Q ↔
      ∃ ij ∈ s.communications, ∃ t,
        Edit.run s (.comm ij.1 ij.2 s.fresh) = some t ∧ Represents t.state Q := by
  obtain ⟨a⟩ := exists_alignment rep hot
  rw [CanonicalReactionOccurrences.publicStep_iff_firing]
  constructor
  · rintro ⟨f,eq⟩
    have listed := (communications_iff rep hot a (coordinates a f)).mpr
      ⟨f,rfl,fun _ h => coordinates_injective a h⟩
    obtain ⟨t,h⟩ := commit_listed rep hot listed
    have shown := effect_of_choice rep a f h
    obtain ⟨v,hv⟩ := shown
    refine ⟨_,listed,t,h,v,{hv with inventory_eq := ?_}⟩
    rw [hv.inventory_eq,fromProcess_toProcess,eq]
  · rintro ⟨ij,mem,t,h,meaning⟩
    obtain ⟨f,rfl,_⟩ := (communications_iff rep hot a ij).mp mem
    have same := represents_functional (effect_of_choice rep a f h) meaning
    exact ⟨f,by simpa only [fromProcess_toProcess] using (fromProcess_eq_iff _ _).mpr same⟩

#print axioms communications_iff
#print axioms occurrence_permutation
#print axioms public_iff

/-! ## Checked items and finite runs -/

open Mettapedia.GSLT.Readers.Rho.Record
open Mettapedia.GSLT.Readers.TreeCheck
open Mettapedia.OSLF.MeTTaIL.DerivedPresentationSyntax

theorem start_valid {tokens : List String} {tree : Tree} {code : Execution.Code}
    (made : Execution.compile tokens tree = some code) : Valid (Snapshot.initial code) := by
  unfold Execution.compile at made
  split at made
  · split at made
    · obtain ⟨p,_,got⟩ := Option.bind_eq_some_iff.mp made
      have bound := Execution.proc_bound 0 [] p (by rw [got]; rfl)
      let P := Execution.closedProcess p bound
      obtain ⟨t,actual,reads⟩ := toTwin_closed P
      cases Option.some.inj (got.symm.trans actual)
      exact ⟨P,represented ⟨_,initial_represents P reads⟩⟩
    · cases made
  · cases made

/-- Read the indicated item and expose its active rows. -/
def beginItem (tokens : List String) (tree : Tree) : Option Prepared :=
  (Execution.compile tokens tree).attach.map
    fun (code : {t : Execution.Code // Execution.compile tokens tree = some t}) =>
      prepare (Snapshot.initial code.val) (start_valid code.property)

theorem begin_iff (p : RProc) (plain : p.plain = true) (tree : Tree) :
    (∃ start, beginItem p.toks tree = some start) ↔
      check Mettapedia.GSLT.Readers.Rho.Record.G "rho_item" p.toks tree = true ∧
        p.namesIn FreeSortContext.empty [] := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨⟨code,produced⟩,_,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ok,closed,_⟩ := (Execution.compile_iff p plain _ _).mp produced
    exact ⟨ok,closed⟩
  · rintro ⟨checked,bound⟩
    obtain ⟨code,_,reads⟩ := toTwin_closed (Execution.closedProcess p bound)
    have h := (Execution.compile_iff p plain tree code).mpr ⟨checked,bound,reads⟩
    exact Option.isSome_iff_exists.mp (by simp [beginItem,Option.isSome_attach,h]; rfl)

theorem begin_represents (p : RProc) (plain : p.plain = true)
    (bound : p.namesIn FreeSortContext.empty []) (tree : Tree) {start : Prepared}
    (ok : beginItem p.toks tree = some start) :
    RepresentsHere start.val (Execution.closedProcess p bound) := by
  obtain ⟨⟨t,h⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  have same := ((Execution.compile_iff p plain tree t).mp h).2.2
  exact represented (prepare_keeps (start_valid h)
    ⟨_,initial_represents (Execution.closedProcess p bound) same⟩)

/-- Fire one chosen communication and expose the parallel components
of the result. A non-participating pair has no such transition. -/
def accept (start : Prepared) (ij : ℕ × ℕ) : Option Prepared :=
  let s := start.val
  let step := Edit.run s (.comm ij.1 ij.2 s.fresh)
  step.attach.map fun (t : {u : Snapshot // step = some u}) =>
    have known : Valid t.val := by
      obtain ⟨P,prior⟩ := start.property.2
      obtain ⟨g,code,admitted,_,result⟩ := selected_of_commit t.property
      obtain ⟨Q,_,_,after⟩ := communication_sound prior (s' := t.val.state) ⟨g,code,admitted,result⟩
      exact ⟨Q,represented ⟨_,after⟩⟩
    prepare t.val known

theorem accept_iff (x : Prepared) (rep : RepresentsHere x.val P) (Q : RhoProcess) :
    rhoLanguageDefGSLT.Step P Q ↔
      ∃ ij ∈ x.val.communications, ∃ y, accept x ij = some y ∧ RepresentsHere y.val Q := by
  constructor
  · intro step
    obtain ⟨ij,mem,t,h,post⟩ := (public_iff rep x.property.1 Q).mp step
    let choice : {u : Snapshot // Edit.run x.val (.comm ij.1 ij.2 x.val.fresh) = some u} := ⟨t,h⟩
    refine ⟨ij,mem,_,Option.map_eq_some_iff.mpr ⟨choice,?_,rfl⟩,?_⟩
    · simp [choice,Option.attach,h]
    · exact represented (prepare_keeps _ post)
  · rintro ⟨ij,mem,y,ok,after⟩
    obtain ⟨⟨t,run⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨g,code,admitted,_,result⟩ := selected_of_commit run
    obtain ⟨R,v,_,post⟩ := communication_sound rep (s' := t.state) ⟨g,code,admitted,result⟩
    have same := represents_functional (prepare_keeps _ (s := t) (P := R) ⟨v,post⟩)
      (Q := Q) ⟨_,after⟩
    apply (public_iff rep x.property.1 Q).mpr
    refine ⟨ij,mem,t,run,v,{post with inventory_eq := ?_}⟩
    rw [post.inventory_eq,(fromProcess_eq_iff R Q).mpr same]

/-- Absence follows from an exhausted catalogue of physical pairs. -/
theorem quiescent_iff (x : Prepared) (rep : RepresentsHere x.val P) :
    x.val.communications = [] ↔ ¬ ∃ Q : RhoProcess, rhoLanguageDefGSLT.Step P Q := by
  constructor
  · rintro empty ⟨Q,step⟩
    obtain ⟨ij,mem,_⟩ := (public_iff rep x.property.1 Q).mp step
    exact List.not_mem_nil (empty ▸ mem)
  · intro stuck
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨i,j⟩ mem
    obtain ⟨t,h⟩ := commit_listed rep x.property.1 mem
    obtain ⟨g,code,admitted,_,result⟩ := selected_of_commit h
    obtain ⟨Q,_,step,_⟩ := communication_sound rep (s' := t.state) ⟨g,code,admitted,result⟩
    exact stuck ⟨Q,step⟩

#print axioms accept_iff
#print axioms quiescent_iff

theorem accept_listed {x y : Prepared} {ij : ℕ × ℕ} (yes : accept x ij = some y) :
    ij ∈ x.val.communications := by
  obtain ⟨⟨t,run⟩,_,_⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨P,rep⟩ := x.property.2
  obtain ⟨a⟩ := exists_alignment rep x.property.1
  have sel := selected_of_commit run
  obtain ⟨left,right⟩ := selected_live sel
  obtain ⟨f,same⟩ := exhaustive rep a ⟨(⟨_,left⟩,⟨_,right⟩),t.state,sel⟩
  have ids : coordinates a f = ij := by rw [coordinates,same]
  exact (communications_iff rep x.property.1 a _).mpr ⟨f,ids,fun _ e => coordinates_injective a (e.trans ids.symm)⟩

theorem accept_total {x : Prepared} {ij : ℕ × ℕ} (available : ij ∈ x.val.communications) :
    ∃ y, accept x ij = some y := by
  obtain ⟨P,rep⟩ := x.property.2
  obtain ⟨t,run⟩ := commit_listed rep x.property.1 available
  exact Option.isSome_iff_exists.mp (by simp [accept,Option.isSome_attach,run])

/-- A list of participant choices determines a run, including the
administrative firings between two communications. -/
def replay (x : Prepared) (pairs : List (ℕ × ℕ)) : Option Prepared := pairs.foldlM accept x

theorem replay_iff (x : Prepared) (rep : RepresentsHere x.val P) (Q : RhoProcess) :
    (∃ path y, replay x path = some y ∧ Represents y.val.state Q) ↔
      ∃ T : RhoProcess, Relation.ReflTransGen rhoLanguageDefGSLT.Step P T ∧ rhoProcessEquations.r T Q := by
  constructor
  · rintro ⟨path,y,ran,finish⟩
    induction path generalizing x P with
    | nil =>
      cases ran
      exact ⟨P,.refl,represents_functional ⟨_,rep⟩ finish⟩
    | cons ij rest ih =>
      rw [replay,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
      obtain ⟨z,chosen,later⟩ := ran
      obtain ⟨R,post⟩ := z.property.2
      have first := (accept_iff x rep R).mpr ⟨ij,accept_listed chosen,z,chosen,post⟩
      obtain ⟨U,more,eq⟩ := ih z post later
      exact ⟨U,.head first more,eq⟩
  · rintro ⟨T,steps,same⟩
    suffices ∃ path y, replay x path = some y ∧ RepresentsHere y.val T by
      obtain ⟨path,y,run,ok⟩ := this
      refine ⟨path,y,run,_,{ok with inventory_eq := ?_}⟩
      rw [ok.inventory_eq,(fromProcess_eq_iff T Q).mpr same]
    clear same
    induction steps with
    | refl => exact ⟨[],x,rfl,rep⟩
    | tail _ step ih =>
      obtain ⟨path,y,run,post⟩ := ih
      obtain ⟨ij,_,z,move,after⟩ := (accept_iff y post _).mp step
      refine ⟨path ++ [ij],z,?_,after⟩
      unfold replay at run ⊢
      rw [List.foldlM_append,run]
      simp [move]

/-- All finite executions can be replayed using only receiver and
sender coordinates. Each administrative prefix is reconstructed. -/
theorem from_item_iff (p : RProc) (plain : p.plain = true) (tree : Tree) (Q : RhoProcess) :
    (∃ x path y, beginItem p.toks tree = some x ∧ replay x path = some y ∧ Represents y.val.state Q) ↔
    check Mettapedia.GSLT.Readers.Rho.Record.G "rho_item" p.toks tree = true ∧
      ∃ (bound : p.namesIn FreeSortContext.empty []) (T : RhoProcess),
        Relation.ReflTransGen rhoLanguageDefGSLT.Step (Execution.closedProcess p bound) T ∧
        rhoProcessEquations.r T Q := by
  constructor
  · rintro ⟨x,path,y,read,run,finish⟩
    obtain ⟨checked,bound⟩ := (begin_iff p plain tree).mp ⟨x,read⟩
    exact ⟨checked,bound,(replay_iff x (begin_represents p plain bound tree read) Q).mp
      ⟨path,y,run,finish⟩⟩
  · rintro ⟨checked,bound,T,steps,same⟩
    obtain ⟨x,read⟩ := (begin_iff p plain tree).mpr ⟨checked,bound⟩
    obtain ⟨path,y,run,finish⟩ :=
      (replay_iff x (begin_represents p plain bound tree read) Q).mpr ⟨T,steps,same⟩
    exact ⟨x,path,y,read,run,finish⟩

#print axioms accept_total
#print axioms replay_iff
#print axioms from_item_iff

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay
