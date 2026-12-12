module

public import Mettapedia.GSLT.Compilation.Hosting.Replication.Correspondence
public import Mettapedia.GSLT.Compilation.Hosting.Replication.Source
public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Measures
public import Mettapedia.GSLT.Compilation.Hosting.Measures
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.FirstOrderIndependence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FirstOrder

/-!
# Replication as read occurrences, measured

The measures of `Hosting.Measures` on the placement of π with replication (`Replication.store`, the store of `Ledger`
under π's rules with replicated communication). A state holds a process when it is related to the process's key.

* **Read arcs and parallel independence** (`admits_after`, `independent_of_apart`): in the transport of the store
  (`storeTransport`, the ledger store's `Ledger.transport`), two admitted firings are independent when
  neither takes an occurrence the other takes or reads, their made occurrences are apart, and their issued names are
  apart. They may read the same occurrence. Two replicated communications that read one replicated atom and take two
  outputs are independent (`replications_independent`), and complete two reductions of the process held
  (`clients_preserveInterchange`).
* **Footprint** (`mem_footprint_replication`, `server_kept`): a replicated communication takes its output atom and
  reads its replicated atom, which is present after it; a communication takes both its atoms
  (`mem_footprint_communication`).
* **No unfolding firing** (`unfold_free`, `idempotent_free`): a state that holds `!x(y).P` holds `x(y).P | !x(y).P`
  and `!x(y).P | !x(y).P`, so neither costs a firing. A replicated communication is one firing
  (`replicated_one_firing`); reaching a source state a state does not hold costs one (`costs_one_of_not_related`).
* **Parallel composition is store union** (`parallelIsUnion`), for states whose occurrences and ledgers are apart, and
  **the hosting absorbs structural congruence** (`absorbsEquations`) and the presentation's static theory with it
  (`absorbsKeys`).
* **Residue.** The knowledge (`knowledge_residue`) and the ledger (`ledger_residue_iff`) hold residue as with
  restriction. A replicated atom beside a copy of itself is residue (`duplicate_server_residue`): two copies of a
  replicated input have the key of one.
* **At a state of guards a firing needs an output atom** and an input or replicated atom on its name
  (`firing_of_cold`); without one, the state holds a stuck source state (`stuck_of_apart`).
* **Not strict** (`not_strict`): heating is silent.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Replication

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Transport)
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name Congruent parList nuList nuList_congruent
  nuList_merge parList_append parList_perm mem_freeNames_parList freeNames_nuList)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPrenexForms (canonical)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir naming rule Enumerates freshCopy absent_of_freshCopy stateOf
  enumerates_stateOf)
open Mettapedia.GSLT.Compilation.Hosting.Restriction (State hidden readback key key_eq_of_congruent Shows
  shows_unique source heat potential potential_eq_sum public_or_issued initial communication
  storeUnion Composable key_par StatePart LedgerPart OccurrencePart nuList_filter)

/-! ## States of a ledger and occurrences -/

section States

variable {publicNames : Finset Name}

theorem sound_stateOf {names : List Name} {occurrences : List (Occ Process)}
    (covered : ∀ o ∈ occurrences, ∀ n ∈ o.1.freeNames, n ∈ publicNames ∨ n ∈ names)
    (hiddenNames : ∀ n ∈ names, n ∉ publicNames) : Sound publicNames (stateOf names occurrences) := by
  refine ⟨fun e member => absurd member List.not_mem_nil, ?_, hiddenNames⟩
  intro n member
  rcases member with ⟨e, inEquations, -⟩ | ⟨o, present, free, notPublic⟩
  · exact absurd inEquations List.not_mem_nil
  · rcases covered o (List.mem_toFinset.mp present) n free with inPublic | named
    · exact absurd inPublic notPublic
    · exact named

/-- **A state of a ledger and occurrences holds the process it reads back.** -/
theorem related_stateOf {names : List Name} {occurrences : List (Occ Process)}
    (sound : Sound publicNames (stateOf names occurrences)) (namesNodup : names.Nodup)
    (occurrencesNodup : occurrences.Nodup) :
    Related publicNames (key (readback names occurrences)) (stateOf names occurrences) :=
  ⟨sound, names, occurrences, enumerates_stateOf namesNodup occurrencesNodup, rfl⟩

end States

/-! ## The transport of the store -/

section Transport

variable (publicNames : Finset Name)

/-- **The transport of the store**: the ledger store's, under π's rules with replication. -/
abbrev storeTransport : Transport (store publicNames) :=
  Ledger.transport (hidden publicNames) (RepRule publicNames)

/-- **Diamonds close in the store** whenever both orders are admitted. -/
theorem storeTransport_closes : (storeTransport publicNames).Closes :=
  Ledger.transport_closes (hidden publicNames) (RepRule publicNames)

/-- **Independence in the store is the four admissions.** -/
theorem store_independent_iff {σ : State} {f g : Fir Process × List Name} :
    (storeTransport publicNames).Independent σ f g ↔
      ∃ (first : (store publicNames).Admits (s := σ) f) (second : (store publicNames).Admits (s := σ) g),
        (store publicNames).Admits (s := (store publicNames).result (s := σ) f first) g ∧
          (store publicNames).Admits (s := (store publicNames).result (s := σ) g second) f :=
  Transport.independent_iff_admits (storeTransport_closes publicNames)

end Transport

/-! ## Read arcs and parallel independence -/

section Independence

variable {publicNames : Finset Name}

/-- The rules of the store tell nothing and check nothing. -/
theorem tells_checks_of {r : RuleInstance Process} {fresh : List Name} (repRule : RepRule publicNames r fresh) :
    r.tell = [] ∧ r.checks = [] := by
  rcases repRule with (⟨_, _, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩) |
      ⟨_, _, _, _, rfl, -⟩ <;>
    exact ⟨rfl, rfl⟩

/-- **A firing stays admitted after another** that takes none of the occurrences it takes or reads, makes none of
the occurrences it makes, and issues none of the names it issues. -/
theorem admits_after {σ : State} (sound : Sound publicNames σ) {f g : Fir Process × List Name}
    (first : (store publicNames).Admits (s := σ) f) (second : (store publicNames).Admits (s := σ) g)
    (takenApart : ∀ o ∈ g.1.selection.taken, o ∉ f.1.selection.taken)
    (readApart : ∀ o ∈ g.1.selection.read, o ∉ f.1.selection.taken)
    (madeApart : ∀ o ∈ g.1.selection.made, o ∉ f.1.selection.made)
    (freshApart : ∀ n ∈ g.2, n ∉ f.2) :
    (store publicNames).Admits (s := (store publicNames).result (s := σ) f first) g := by
  obtain ⟨⟨r, queries, sel⟩, fresh⟩ := g
  have valid := Ledger.valid_of second
  have noQueries : queries = [] := second.2.2.1
  subst noQueries
  have shape := tells_checks_of second.2.2.2
  refine Ledger.admits_of valid.take_distinct valid.output_distinct (Ledger.taken_labels second).symm
    (Ledger.read_labels second).symm valid.outputs ⟨?_, ?_, valid.occurrences.apart, ?_, ?_⟩
    (sound_after sound first).trivialEquations shape.1 shape.2
    ⟨⟨second.2.1.1, fun n member inside => ?_, fun n member => ?_⟩, rfl, second.2.2.2⟩
  · intro o member
    have taken := List.mem_toFinset.mp member
    exact (Ledger.mem_present_after first).mpr (.inl ⟨Ledger.taken_present second taken, takenApart o taken⟩)
  · intro o member
    have read := List.mem_toFinset.mp member
    exact (Ledger.mem_present_after first).mpr (.inl ⟨Ledger.read_present second read, readApart o read⟩)
  · rw [Finset.disjoint_left]
    intro o member present
    have made := List.mem_toFinset.mp member
    rcases (Ledger.mem_present_after first).mp present with ⟨before, -⟩ | madeFirst
    · exact Ledger.made_absent second made before
    · exact madeApart o made madeFirst
  · simp [Selection.commit]
  · rcases (Ledger.ledger_after first).mp inside with old | new
    · exact second.2.1.2.1 n member old
    · exact freshApart n member new
  · rcases second.2.1.2.2 member with old | new
    · exact Or.inl ((Ledger.ledger_after first).mpr (.inl old))
    · exact Or.inr new

/-- **Parallel independence with read occurrences**: two admitted firings are independent in the transport of the
store when neither takes an occurrence the other takes or reads, their made occurrences are apart, and so are their
issued names. They may read the same occurrence. -/
theorem independent_of_apart {σ : State} (sound : Sound publicNames σ) {f g : Fir Process × List Name}
    (first : (store publicNames).Admits (s := σ) f) (second : (store publicNames).Admits (s := σ) g)
    (takenApart : ∀ o ∈ f.1.selection.taken, o ∉ g.1.selection.taken)
    (firstReadKept : ∀ o ∈ f.1.selection.read, o ∉ g.1.selection.taken)
    (secondReadKept : ∀ o ∈ g.1.selection.read, o ∉ f.1.selection.taken)
    (madeApart : ∀ o ∈ f.1.selection.made, o ∉ g.1.selection.made)
    (freshApart : ∀ n ∈ f.2, n ∉ g.2) :
    (storeTransport publicNames).Independent σ f g :=
  (store_independent_iff publicNames).mpr ⟨first, second,
    admits_after sound first second (fun o inSecond inFirst => takenApart o inFirst inSecond) secondReadKept
      (fun o inSecond inFirst => madeApart o inFirst inSecond)
      (fun n inSecond inFirst => freshApart n inFirst inSecond),
    admits_after sound second first takenApart firstReadKept madeApart freshApart⟩

/-- The occurrences after a replicated communication: those before but its output, and its continuation. -/
theorem mem_present_replication {σ : State} {server output : Occ Process} {x y z : Name} {R : Process} {k : ℕ}
    (admitted : (store publicNames).Admits (s := σ) (replication server output x y z R k)) {o : Occ Process} :
    o ∈ ((store publicNames).result (s := σ) _ admitted).1.present ↔
      (o ∈ σ.1.present ∧ o ≠ output) ∨ o = (R.substitute y z, k) := by
  rw [Ledger.mem_present_after admitted]
  simp [replication]

/-- **The footprint of a replicated communication** is its output and its replicated atom. -/
theorem mem_footprint_replication {σ : State} (server output : Occ Process) (x y z : Name) (R : Process) (k : ℕ)
    (o : Occ Process) :
    o ∈ footprint (store publicNames) (s := σ) (replication server output x y z R k) ↔ o = output ∨ o = server := by
  rw [mem_footprint]
  show o ∈ [output] ∨ o ∈ [server] ↔ _
  simp

/-- **The footprint of a communication** is its input and its output, both taken. -/
theorem mem_footprint_communication {σ : State} (input output : Occ Process) (x y z : Name) (R : Process) (k : ℕ)
    (o : Occ Process) :
    o ∈ footprint (store publicNames) (s := σ) (communication input output x y z R k) ↔ o = input ∨ o = output := by
  rw [mem_footprint]
  show o ∈ [input, output] ∨ o ∈ ([] : List (Occ Process)) ↔ _
  simp

/-- **A replicated communication keeps its replicated atom and takes its output.** -/
theorem server_kept {σ : State} {server output : Occ Process} {x y z : Name} {R : Process} {k : ℕ}
    (isServer : server.1 = .replicate x y R) (isOutput : output.1 = .output x z)
    (admitted : (store publicNames).Admits (s := σ) (replication server output x y z R k)) :
    server ∈ ((store publicNames).result (s := σ) _ admitted).1.present ∧
      output ∉ ((store publicNames).result (s := σ) _ admitted).1.present := by
  have distinct : server ≠ output := fun same => by
    rw [same, isOutput] at isServer
    cases isServer
  refine ⟨(mem_present_replication admitted).mpr (.inl ⟨Ledger.read_present admitted (List.mem_singleton_self _),
    distinct⟩), ?_⟩
  exact taken_not_mem_result (store publicNames) admitted (o := output) (List.mem_singleton_self _)

/-- **Two replicated communications reading one replicated atom are independent**, their outputs and the copies of
their continuations apart. -/
theorem replications_independent {σ : State} (sound : Sound publicNames σ) {server o₁ o₂ : Occ Process}
    {x y z₁ z₂ : Name} {R : Process} {k₁ k₂ : ℕ}
    (isServer : server.1 = .replicate x y R) (output₁ : o₁.1 = .output x z₁) (output₂ : o₂.1 = .output x z₂)
    (serverIn : server ∈ σ.1.present) (o₁In : o₁ ∈ σ.1.present) (o₂In : o₂ ∈ σ.1.present) (outputsApart : o₁ ≠ o₂)
    (made₁ : (R.substitute y z₁, k₁) ∉ σ.1.present) (made₂ : (R.substitute y z₂, k₂) ∉ σ.1.present)
    (madeApart : (R.substitute y z₁, k₁) ≠ (R.substitute y z₂, k₂)) :
    (storeTransport publicNames).Independent σ (replication server o₁ x y z₁ R k₁)
      (replication server o₂ x y z₂ R k₂) := by
  have notOutput : ∀ {o : Occ Process} {z : Name}, o.1 = .output x z → server ≠ o := fun isOutput same => by
    rw [same, isOutput] at isServer
    cases isServer
  refine independent_of_apart sound (replication_admits sound isServer output₁ serverIn o₁In made₁)
    (replication_admits sound isServer output₂ serverIn o₂In made₂) ?_ ?_ ?_ ?_
    (fun n member => absurd member List.not_mem_nil)
  · intro o member
    simp only [replication, List.mem_singleton] at member ⊢
    rw [member]
    exact outputsApart
  · intro o member
    simp only [replication, List.mem_singleton] at member ⊢
    rw [member]
    exact notOutput output₂
  · intro o member
    simp only [replication, List.mem_singleton] at member ⊢
    rw [member]
    exact notOutput output₁
  · intro o member
    simp only [replication, List.mem_singleton] at member ⊢
    rw [member]
    exact madeApart

/-- **The placement preserves the interchange of two clients of one replicated input.** At a related state, two
replicated communications that read one replicated atom and take two outputs complete two reductions of the process
held, by independent firings. -/
theorem clients_preserveInterchange {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {server o₁ o₂ : Occ Process} {x y z₁ z₂ : Name} {R : Process} {k₁ k₂ : ℕ}
    (isServer : server.1 = .replicate x y R) (output₁ : o₁.1 = .output x z₁) (output₂ : o₂.1 = .output x z₂)
    (serverIn : server ∈ σ.1.present) (o₁In : o₁ ∈ σ.1.present) (o₂In : o₂ ∈ σ.1.present) (outputsApart : o₁ ≠ o₂)
    (made₁ : (R.substitute y z₁, k₁) ∉ σ.1.present) (made₂ : (R.substitute y z₂, k₂) ∉ σ.1.present)
    (madeApart : (R.substitute y z₁, k₁) ≠ (R.substitute y z₂, k₂)) :
    ∃ b b', source.Step a b ∧ source.Step a b' ∧
      PreservesInterchange (store publicNames) (Related publicNames) (storeTransport publicNames) b b' σ := by
  have first := replication_admits related.sound isServer output₁ serverIn o₁In made₁
  have second := replication_admits related.sound isServer output₂ serverIn o₂In made₂
  obtain ⟨b, stepped, shows⟩ :=
    replicated_observed related.shows first (x := x) (y := y) (z := z₁) (R := R) rfl rfl
  obtain ⟨b', stepped', shows'⟩ :=
    replicated_observed related.shows second (x := x) (y := y) (z := z₂) (R := R) rfl rfl
  exact ⟨b, b', stepped, stepped', _, _,
    replications_independent related.sound isServer output₁ output₂ serverIn o₁In o₂In outputsApart made₁ made₂
      madeApart,
    ⟨first, ⟨sound_after related.sound first, shows⟩⟩, ⟨second, ⟨sound_after related.sound second, shows'⟩⟩⟩

end Independence

/-! ## Parallel composition -/

section Parallel

/-- **Parallel composition is store union**: the union of two composable states that hold `P` and `Q` holds
`P | Q`. -/
theorem parallelIsUnion (publicNames : Finset Name) :
    ParallelIsUnion (fun (P : Process) (σ : State) => Related publicNames (key P) σ) (· ||| ·) storeUnion
      Composable := by
  intro P Q σ τ relatedP relatedQ composable
  obtain ⟨names, occurrences, enumerates, shownP⟩ := relatedP.shows
  obtain ⟨names', occurrences', enumerates', shownQ⟩ := relatedQ.shows
  have soundP := relatedP.sound
  have soundQ := relatedQ.sound
  have fresh₁ : Disjoint names.toFinset (nuList names' (parList (occurrences'.map Prod.fst))).freeNames := by
    rw [Finset.disjoint_left]
    intro n inNames free
    rw [freeNames_nuList, Finset.mem_sdiff] at free
    obtain ⟨S, inOccurrences, freeS⟩ := mem_freeNames_parList.mp free.1
    obtain ⟨o, inOccurrences', rfl⟩ := List.mem_map.mp inOccurrences
    have issuedP : n ∈ σ.2 := (enumerates.mem_names n).mp (List.mem_toFinset.mp inNames)
    rcases public_or_issued soundQ.issued ((enumerates'.mem_occurrences o).mp inOccurrences') freeS with
      inPublic | issuedQ
    · exact soundP.issuedHidden n issuedP inPublic
    · exact free.2 (List.mem_toFinset.mpr ((enumerates'.mem_names n).mpr issuedQ))
  have fresh₂ : Disjoint names'.toFinset (parList (occurrences.map Prod.fst)).freeNames := by
    rw [Finset.disjoint_left]
    intro n inNames free
    obtain ⟨S, inOccurrences, freeS⟩ := mem_freeNames_parList.mp free
    obtain ⟨o, inOccurrences', rfl⟩ := List.mem_map.mp inOccurrences
    have issuedQ : n ∈ τ.2 := (enumerates'.mem_names n).mp (List.mem_toFinset.mp inNames)
    rcases public_or_issued soundP.issued ((enumerates.mem_occurrences o).mp inOccurrences') freeS with
      inPublic | issuedP
    · exact soundQ.issuedHidden n issuedQ inPublic
    · exact Set.disjoint_left.mp composable.2 issuedP issuedQ
  refine ⟨⟨fun e member => ?_, ?_, fun n member => ?_⟩,
    names ++ names', occurrences ++ occurrences', ⟨?_, fun n => ?_, ?_, fun o => ?_⟩, ?_⟩
  · rcases List.mem_append.mp member with inP | inQ
    · exact soundP.trivialEquations e inP
    · exact soundQ.trivialEquations e inQ
  · intro n member
    rcases member with ⟨e, inEquations, named⟩ | ⟨o, present, named⟩
    · rcases List.mem_append.mp inEquations with inP | inQ
      · exact Or.inl (soundP.issued (Or.inl ⟨e, inP, named⟩))
      · exact Or.inr (soundQ.issued (Or.inl ⟨e, inQ, named⟩))
    · rcases Finset.mem_union.mp present with inP | inQ
      · exact Or.inl (soundP.issued (Or.inr ⟨o, inP, named⟩))
      · exact Or.inr (soundQ.issued (Or.inr ⟨o, inQ, named⟩))
  · rcases member with inP | inQ
    · exact soundP.issuedHidden n inP
    · exact soundQ.issuedHidden n inQ
  · refine List.nodup_append.mpr ⟨enumerates.names_nodup, enumerates'.names_nodup,
      fun n inP n' inQ same => Set.disjoint_left.mp composable.2 ((enumerates.mem_names n).mp inP) ?_⟩
    rw [same]
    exact (enumerates'.mem_names n').mp inQ
  · exact List.mem_append.trans (or_congr (enumerates.mem_names n) (enumerates'.mem_names n))
  · refine List.nodup_append.mpr ⟨enumerates.occurrences_nodup, enumerates'.occurrences_nodup,
      fun o inP o' inQ same => Finset.disjoint_left.mp composable.1 ((enumerates.mem_occurrences o).mp inP) ?_⟩
    rw [same]
    exact (enumerates'.mem_occurrences o').mp inQ
  · exact List.mem_append.trans ((or_congr (enumerates.mem_occurrences o) (enumerates'.mem_occurrences o)).trans
      Finset.mem_union.symm)
  · calc key (readback (names ++ names') (occurrences ++ occurrences'))
        = key (nuList (names ++ names')
            (parList (occurrences.map Prod.fst) ||| parList (occurrences'.map Prod.fst))) := by
          unfold readback
          rw [List.map_append]
          exact key_eq_of_congruent (nuList_congruent _ (parList_append _ _))
      _ = key (readback names occurrences ||| readback names' occurrences') :=
          (key_eq_of_congruent (nuList_merge fresh₁ fresh₂)).symm
      _ = key (P ||| Q) := key_par shownP shownQ

end Parallel

/-! ## States of guards -/

section Cold

variable {publicNames : Finset Name}

/-- **At a state of guards every admitted firing needs an output atom** and, on its name, an input atom it takes or a
replicated atom it reads: each heating rule takes an atom with unheated structure. -/
theorem firing_of_cold {σ : State} (cold : ∀ o ∈ σ.1.present, heat o.1 = 0) {f : Fir Process × List Name}
    (admitted : (store publicNames).Admits (s := σ) f) :
    ∃ i ∈ σ.1.present, ∃ o ∈ σ.1.present, ∃ (x y z : Name) (R : Process),
      (i.1 = .input x y R ∨ i.1 = .replicate x y R) ∧ o.1 = .output x z := by
  have takenAtom : ∀ S ∈ f.1.rule.take, ∃ o ∈ σ.1.present, o.1 = S := fun S inTake => by
    rw [← Ledger.taken_labels admitted] at inTake
    obtain ⟨o, inTaken, rfl⟩ := List.mem_map.mp inTake
    exact ⟨o, Ledger.taken_present admitted inTaken, rfl⟩
  have readAtom : ∀ S ∈ f.1.rule.read, ∃ o ∈ σ.1.present, o.1 = S := fun S inRead => by
    rw [← Ledger.read_labels admitted] at inRead
    obtain ⟨o, inRead', rfl⟩ := List.mem_map.mp inRead
    exact ⟨o, Ledger.read_present admitted inRead', rfl⟩
  have coldTake : ∀ S ∈ f.1.rule.take, heat S = 0 := fun S inTake => by
    obtain ⟨o, oIn, rfl⟩ := takenAtom S inTake
    exact cold o oIn
  rcases admitted.2.2.2 with (⟨x, y, z, R, hrule, -⟩ | ⟨P, Q, hrule, -⟩ | ⟨hrule, -⟩ | ⟨x, P, n, -, hrule, -⟩) |
      ⟨x, y, z, R, hrule, -⟩
  · obtain ⟨i, iIn, isInput⟩ := takenAtom (.input x y R) (by rw [hrule]; simp [rule])
    obtain ⟨o, oIn, isOutput⟩ := takenAtom (.output x z) (by rw [hrule]; simp [rule])
    exact ⟨i, iIn, o, oIn, x, y, z, R, .inl isInput, isOutput⟩
  · have hot := coldTake (.par P Q) (by rw [hrule]; simp [rule])
    simp [heat] at hot
  · have hot := coldTake .nil (by rw [hrule]; simp [rule])
    simp [heat] at hot
  · have hot := coldTake (.nu x P) (by rw [hrule]; simp [rule])
    simp [heat] at hot
  · obtain ⟨i, iIn, isServer⟩ := readAtom (.replicate x y R) (by rw [hrule]; simp [replicated, rule])
    obtain ⟨o, oIn, isOutput⟩ := takenAtom (.output x z) (by rw [hrule]; simp [replicated, rule])
    exact ⟨i, iIn, o, oIn, x, y, z, R, .inr isServer, isOutput⟩

/-- **A state of guards with no output atom on the name of an input or replicated atom has no step.** -/
theorem no_step_of_apart {σ : State} (cold : ∀ o ∈ σ.1.present, heat o.1 = 0)
    (apart : ∀ i ∈ σ.1.present, ∀ o ∈ σ.1.present, ∀ (x y z : Name) (R : Process),
      (i.1 = .input x y R ∨ i.1 = .replicate x y R) → o.1 ≠ .output x z) :
    ∀ σ', ¬ (target publicNames).Step σ σ' := by
  rintro σ' ⟨f, admitted, -⟩
  obtain ⟨i, iIn, o, oIn, x, y, z, R, isGuard, isOutput⟩ := firing_of_cold cold admitted
  exact apart i iIn o oIn x y z R isGuard isOutput

/-- **A related state of guards with no output atom on the name of an input or replicated atom holds a stuck source
state**: a source step would be silent steps, of which there are none from guards, and a firing. -/
theorem stuck_of_apart {a : Pattern} {σ : State} (related : Related publicNames a σ)
    (cold : ∀ o ∈ σ.1.present, heat o.1 = 0)
    (apart : ∀ i ∈ σ.1.present, ∀ o ∈ σ.1.present, ∀ (x y z : Name) (R : Process),
      (i.1 = .input x y R ∨ i.1 = .replicate x y R) → o.1 ≠ .output x z) :
    ∀ b, ¬ source.Step a b := by
  intro b stepped
  obtain ⟨σ₁, σ₂, path, step, -⟩ := forward related stepped
  rcases path.cases_head with same | ⟨σ', silent, -⟩
  · obtain rfl := same
    exact no_step_of_apart cold apart σ₂ step
  · have lower : potential σ' < potential σ := silent.2.2
    have zero : potential σ = 0 := by
      rw [potential_eq_sum]
      exact Finset.sum_eq_zero cold
    omega

end Cold

/-! ## Equations and costs -/

section Equations

/-- **The hosting absorbs π's structural congruence**: congruent processes are held by the same states. -/
theorem absorbsEquations (publicNames : Finset Name) :
    AbsorbsEquations (fun (P : Process) (σ : State) => Related publicNames (key P) σ) Congruent := by
  intro P Q σ congruent related
  show Related publicNames (key Q) σ
  rw [← key_eq_of_congruent congruent]
  exact related

/-- **The hosting absorbs the presentation's static theory**: processes with one key are held by the same states. -/
theorem absorbsKeys (publicNames : Finset Name) :
    AbsorbsEquations (fun (P : Process) (σ : State) => Related publicNames (key P) σ) fun P Q => key P = key Q := by
  intro P Q σ same related
  show Related publicNames (key Q) σ
  rw [← same]
  exact related

variable {publicNames : Finset Name}

/-- **Unfolding is no firing**: a state that holds `!x(y).P` holds `x(y).P | !x(y).P`, and so reaching a state that
holds it costs no firing. -/
theorem unfold_free {x y : Name} {P : Process} {σ : State}
    (related : Related publicNames (key (.replicate x y P)) σ) :
    Related publicNames (key (Process.input x y P ||| Process.replicate x y P)) σ ∧
      ¬ CostsAtLeast (source := source) (target := target publicNames) (Related publicNames)
        (key (Process.input x y P ||| Process.replicate x y P)) σ 1 := by
  have moved : Related publicNames (key (Process.input x y P ||| Process.replicate x y P)) σ := by
    rw [← key_unfold]
    exact related
  exact ⟨moved, not_costsAtLeast_one_of_related moved⟩

/-- **A copy of a replicated input is no firing**: a state that holds `!x(y).P` holds `!x(y).P | !x(y).P`. -/
theorem idempotent_free {x y : Name} {P : Process} {σ : State}
    (related : Related publicNames (key (.replicate x y P)) σ) :
    Related publicNames (key (Process.replicate x y P ||| Process.replicate x y P)) σ ∧
      ¬ CostsAtLeast (source := source) (target := target publicNames) (Related publicNames)
        (key (Process.replicate x y P ||| Process.replicate x y P)) σ 1 := by
  have moved : Related publicNames (key (Process.replicate x y P ||| Process.replicate x y P)) σ := by
    rw [key_idempotent]
    exact related
  exact ⟨moved, not_costsAtLeast_one_of_related moved⟩

/-- **Reaching a source state a state does not hold costs a firing.** -/
theorem costs_one_of_not_related {b : Pattern} {σ : State} (notRelated : ¬ Related publicNames b σ) :
    CostsAtLeast (source := source) (target := target publicNames) (Related publicNames) b σ 1 := by
  intro final path relatedB
  cases path with
  | refl => exact absurd relatedB notRelated
  | cons _ rest => exact Nat.le_add_left 1 rest.length

/-- **A replicated communication is one firing**: at a related state that holds a replicated atom and an output atom
on its name, one firing reaches a state that holds the end of a source step. -/
theorem replicated_one_firing {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {server output : Occ Process} {x y z : Name} {R : Process} (isServer : server.1 = .replicate x y R)
    (isOutput : output.1 = .output x z)
    (serverIn : server ∈ σ.1.present) (outputIn : output ∈ σ.1.present) :
    ∃ b σ', source.Step a b ∧ (target publicNames).Step σ σ' ∧ Related publicNames b σ' := by
  have admitted := replication_admits related.sound isServer isOutput serverIn outputIn
    (absent_of_freshCopy (k := freshCopy σ) le_rfl)
  obtain ⟨b, stepped, shows⟩ := replicated_observed related.shows admitted (x := x) (y := y) (z := z) (R := R) rfl rfl
  exact ⟨b, _, stepped, ⟨_, admitted, rfl⟩, ⟨sound_after related.sound admitted, shows⟩⟩

end Equations

/-! ## Residue -/

section Residue

variable {publicNames : Finset Name}

/-- **The knowledge carries nothing**: forgetting it keeps a state related. -/
theorem forget_knowledge {a : Pattern} {σ : State} (related : Related publicNames a σ) :
    Related publicNames a (⟨[], σ.1.present⟩, σ.2) := by
  obtain ⟨names, occurrences, enumerates, shown⟩ := related.shows
  refine ⟨⟨fun e member => absurd member List.not_mem_nil, ?_, related.sound.issuedHidden⟩, names, occurrences,
    ⟨enumerates.names_nodup, enumerates.mem_names, enumerates.occurrences_nodup, enumerates.mem_occurrences⟩, shown⟩
  intro n member
  rcases member with ⟨e, inEquations, -⟩ | ⟨o, present, named⟩
  · exact absurd inEquations List.not_mem_nil
  · exact related.sound.issued (Or.inr ⟨o, present, named⟩)

/-- **Every firing records knowledge**: the equations of its take, each an atom equal to itself. -/
theorem knowledge_after {σ : State} {f : Fir Process × List Name} (admitted : (store publicNames).Admits (s := σ) f) :
    ((store publicNames).result (s := σ) f admitted).1.equations ≠ [] := by
  have takes := Ledger.taken_labels admitted
  have nonempty : f.1.rule.take ≠ [] := by
    rcases admitted.2.2.2 with (⟨_, _, _, _, hrule, -⟩ | ⟨_, _, hrule, -⟩ | ⟨hrule, -⟩ | ⟨_, _, _, -, hrule, -⟩) |
        ⟨_, _, _, _, hrule, -⟩ <;>
      rw [hrule] <;> simp [rule, replicated]
  have takenNonempty : f.1.selection.taken ≠ [] := by
    intro empty
    apply nonempty
    rw [← takes, empty, List.map_nil]
  obtain ⟨o, rest, split⟩ := List.exists_cons_of_ne_nil takenNonempty
  change f.1.selection.problem Prod.fst f.1.rule σ.1 ≠ []
  rw [Selection.problem, ← takes, split]
  simp [Selection.equations]

/-- **The knowledge is residue** wherever it is not empty, as at every state a firing reaches. -/
theorem knowledge_residue {a : Pattern} {σ : State} (related : Related publicNames a σ)
    (known : σ.1.equations ≠ []) : HoldsResidue (Related publicNames) StatePart a σ :=
  ⟨(⟨[], σ.1.present⟩, σ.2), ⟨fun _ member => absurd member List.not_mem_nil, subset_rfl, subset_rfl,
    fun same => known (congrArg (fun τ : State => τ.1.equations) same).symm⟩, forget_knowledge related⟩

/-- **A sub-ledger holds the same source state exactly when it keeps every name the configuration mentions.** -/
theorem related_subLedger_iff {a : Pattern} {σ : State} (related : Related publicNames a σ) {L : Set Name}
    (sub : L ⊆ σ.2) : Related publicNames a (σ.1, L) ↔ (naming (hidden publicNames)).state σ.1 ⊆ L := by
  classical
  refine ⟨fun related' => related'.sound.issued, fun covers => ⟨⟨related.sound.trivialEquations, covers,
    fun n member => related.sound.issuedHidden n (sub member)⟩, ?_⟩⟩
  obtain ⟨names, occurrences, enumerates, shown⟩ := related.shows
  have keeps : ∀ n ∈ names, n ∈ (parList (occurrences.map Prod.fst)).freeNames → decide (n ∈ L) = true := by
    intro n inNames free
    obtain ⟨S, inOccurrences, freeS⟩ := mem_freeNames_parList.mp free
    obtain ⟨o, inOccurrences', rfl⟩ := List.mem_map.mp inOccurrences
    exact decide_eq_true (covers (Or.inr ⟨o, (enumerates.mem_occurrences o).mp inOccurrences', freeS,
      related.sound.issuedHidden n ((enumerates.mem_names n).mp inNames)⟩))
  refine ⟨names.filter fun n => decide (n ∈ L), occurrences, ⟨enumerates.names_nodup.filter _, fun n => ?_,
    enumerates.occurrences_nodup, enumerates.mem_occurrences⟩, ?_⟩
  · rw [List.mem_filter, decide_eq_true_eq, enumerates.mem_names]
    exact ⟨fun inside => inside.2, fun inside => ⟨sub inside, inside⟩⟩
  · rw [← shown]
    exact key_eq_of_congruent (nuList_filter (fun n => decide (n ∈ L)) names _ keeps).symm

/-- **The ledger holds residue exactly when it has issued a name the configuration does not mention.** -/
theorem ledger_residue_iff {a : Pattern} {σ : State} (related : Related publicNames a σ) :
    HoldsResidue (Related publicNames) LedgerPart a σ ↔ ∃ n ∈ σ.2, n ∉ (naming (hidden publicNames)).state σ.1 := by
  constructor
  · rintro ⟨τ, ⟨sameConfiguration, smaller⟩, related'⟩
    obtain ⟨n, inσ, notInτ⟩ := Set.exists_of_ssubset smaller
    refine ⟨n, inσ, fun mentioned => notInτ (related'.sound.issued ?_)⟩
    rw [sameConfiguration]
    exact mentioned
  · rintro ⟨n, inσ, unmentioned⟩
    refine ⟨(σ.1, σ.2 \ {n}), ⟨rfl, Set.sdiff_singleton_ssubset.mpr inσ⟩,
      (related_subLedger_iff related Set.sdiff_subset).mpr ?_⟩
    intro k mentioned
    refine (Set.mem_sdiff k).mpr ⟨related.sound.issued mentioned, fun same => ?_⟩
    rw [Set.mem_singleton_iff] at same
    rw [same] at mentioned
    exact unmentioned mentioned

/-- **A replicated input beside a list that holds it is absorbed**, up to the key. -/
theorem key_absorb {x y : Name} {R : Process} {L : List Process} (inside : Process.replicate x y R ∈ L) :
    key (parList (.replicate x y R :: L)) = key (parList L) := by
  have perm := List.perm_cons_erase inside
  calc key (parList (.replicate x y R :: L))
      = key (parList (.replicate x y R :: .replicate x y R :: L.erase (.replicate x y R))) :=
        key_eq_of_congruent (parList_perm (perm.cons _))
    _ = key ((Process.replicate x y R ||| Process.replicate x y R) ||| parList (L.erase (.replicate x y R))) :=
        key_eq_of_congruent (Congruent.assoc _ _ _).symm
    _ = key (Process.replicate x y R ||| parList (L.erase (.replicate x y R))) :=
        key_par (key_idempotent x y R) rfl
    _ = key (parList L) := key_eq_of_congruent (parList_perm perm.symm)

/-- **A replicated atom beside a copy of itself is residue**: the state without the second copy shows the same source
state, since two copies of a replicated input have the key of one. -/
theorem duplicate_server_residue {a : Pattern} {σ : State} (related : Related publicNames a σ) {o₁ o₂ : Occ Process}
    (present₁ : o₁ ∈ σ.1.present) (present₂ : o₂ ∈ σ.1.present) (distinct : o₁ ≠ o₂) {x y : Name} {R : Process}
    (server₁ : o₁.1 = .replicate x y R) (server₂ : o₂.1 = .replicate x y R) :
    HoldsResidue (Related publicNames) OccurrencePart a σ := by
  obtain ⟨names, occurrences, enumerates, shown⟩ := related.shows
  refine ⟨(⟨σ.1.equations, σ.1.present.erase o₂⟩, σ.2), ⟨rfl, Finset.erase_ssubset present₂, rfl⟩,
    ⟨⟨related.sound.trivialEquations, ?_, related.sound.issuedHidden⟩, names, occurrences.erase o₂,
      ⟨enumerates.names_nodup, enumerates.mem_names, enumerates.occurrences_nodup.erase o₂, fun o => ?_⟩, ?_⟩⟩
  · intro n member
    rcases member with ⟨e, inEquations, named⟩ | ⟨o, present, named⟩
    · exact related.sound.issued (Or.inl ⟨e, inEquations, named⟩)
    · exact related.sound.issued (Or.inr ⟨o, Finset.mem_of_mem_erase present, named⟩)
  · rw [enumerates.occurrences_nodup.mem_erase_iff, enumerates.mem_occurrences]
    exact Finset.mem_erase.symm
  · have perm := (List.perm_cons_erase ((enumerates.mem_occurrences o₂).mpr present₂)).map Prod.fst
    rw [List.map_cons, server₂] at perm
    have inRest : Process.replicate x y R ∈ (occurrences.erase o₂).map Prod.fst :=
      List.mem_map.mpr ⟨o₁, (List.mem_erase_of_ne distinct).mpr ((enumerates.mem_occurrences o₁).mpr present₁),
        server₁⟩
    rw [← shown]
    unfold readback
    exact key_nuList names ((key_absorb inRest).symm.trans (key_eq_of_congruent (parList_perm perm.symm)))

end Residue

/-! ## Strictness -/

/-- **The correspondence is not strict**: the store of `0` holds `0` with potential one. -/
theorem not_strict (publicNames : Finset Name) : ¬ Strict (correspondence publicNames) := fun strict => by
  have related := initial_related (publicNames := publicNames) (P := .nil) (by simp [Process.freeNames])
  have zero : potential (initial .nil) = 0 := strict related
  rw [potential_eq_sum] at zero
  simp [initial, heat] at zero

#print axioms admits_after
#print axioms independent_of_apart
#print axioms mem_footprint_replication
#print axioms server_kept
#print axioms replications_independent
#print axioms clients_preserveInterchange
#print axioms parallelIsUnion
#print axioms firing_of_cold
#print axioms stuck_of_apart
#print axioms absorbsKeys
#print axioms unfold_free
#print axioms idempotent_free
#print axioms replicated_one_firing
#print axioms knowledge_residue
#print axioms ledger_residue_iff
#print axioms duplicate_server_residue
#print axioms not_strict

end Mettapedia.GSLT.Compilation.Hosting.Replication
