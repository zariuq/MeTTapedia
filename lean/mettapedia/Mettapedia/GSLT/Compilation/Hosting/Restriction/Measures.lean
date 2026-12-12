module

public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Correspondence
public import Mettapedia.GSLT.Compilation.Hosting.Measures
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.FirstOrderIndependence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FirstOrder

/-!
# Restriction as issued names, measured

The measures of `Hosting.Measures` on the placement of π with restriction on the ledger store (`Restriction.store`,
the store of `Ledger` under π's rules). A state holds a process when it is related to the process's key.

* **Parallel composition is store union** (`parallelIsUnion`): the union of two states whose occurrences and ledgers are
  apart holds the composition of the processes they hold. The ledgers must be apart (`Controls.shared_ledger`): the
  one-atom stores of `(νn)n̄a` and `(νn)n(y).0` both issued `n`, and their union communicates on `n`, while the
  composition of the two processes is stuck, since it is also held by a union whose ledgers are apart.
* **Interchange** (`communications_independent`, `store_preservesInterchange`): in the transport of the store
  (`storeTransport`, the ledger store's `Ledger.transport`: the first-order step's, with one ledger), two
  communications on disjoint occurrences are independent and complete two reductions of the process held
  (`Controls.two_reductions_interchange`). Two communications of the same occurrences are independent in no order
  (`Controls.same_occurrences_not_independent`).
* **Scope extrusion and the exchange of restrictions are no firing** (`absorbsEquations`, `extrusion_free`,
  `exchange_free`): a state that holds one side holds the other, so neither costs a firing
  (`Controls.extrusion_at_store`). A communication does cost one (`costs_one_of_not_related`,
  `Controls.communication_costs_one`).
* **Residue.** The knowledge holds only identities: every firing records the equations of its take, each an atom
  equal to itself (`knowledge_after`), and forgetting them keeps a state related (`forget_knowledge`), so the
  knowledge is residue at every state a firing reaches (`knowledge_residue`). The ledger holds residue exactly when
  it has issued a name nothing in the configuration mentions (`ledger_residue_iff`, `Controls.garbage_name_is_residue`,
  `Controls.mentioned_name_is_not_residue`). An unheated atom is residue (`Controls.nil_atom_is_residue`); the
  occurrences of a heated state that communicates are not (`Controls.communicating_occurrences_hold_no_residue`).
* **Not strict** (`not_strict`): heating is silent.
* **Issued names are rigid.** At a state of guards only a communication is admitted, and it takes an input atom and an
  output atom on one name (`communication_of_cold`, `no_step_of_apart`): atoms on two distinct issued names never
  communicate (`Controls.rigid_names`). Were a restricted name an unknown, the take equations of a communication of
  atoms on two distinct restrictions would be solvable, and every solution would identify the two
  (`Unknowns.unknowns_identify`); on two distinct names they have no solution (`Unknowns.rigid_apart`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Restriction

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Transport)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GuardFreeProcessOrders (SameUpTo)
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name Congruent parList nuList nuList_congruent
  nuList_merge parList_append mem_freeNames_parList freeNames_nuList)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPrenexForms (canonical)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPartners (par_congr equivalent_of_canon_eq)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiNamed (translation_process par_translation par_congr_right)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Conf Fir ground naming rule Enumerates stateOf
  enumerates_stateOf)

/-! ## States of a ledger and occurrences -/

section States

variable {publicNames : Finset Name}

theorem sound_stateOf {names : List Name} {occurrences : List (Occ Process)}
    (unreplicated : ∀ o ∈ occurrences, replicationFree o.1 = true)
    (covered : ∀ o ∈ occurrences, ∀ n ∈ o.1.freeNames, n ∈ publicNames ∨ n ∈ names)
    (hiddenNames : ∀ n ∈ names, n ∉ publicNames) : Sound publicNames (stateOf names occurrences) := by
  refine ⟨fun e member => absurd member List.not_mem_nil,
    fun o member => unreplicated o (List.mem_toFinset.mp member), ?_, hiddenNames⟩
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

/-- One atom under one issued name. -/
theorem key_readback_one (n : Name) (o : Occ Process) : key (readback [n] [o]) = key (.nu n o.1) :=
  key_eq_of_congruent (Congruent.nu n (Congruent.nilRight o.1))

end States

/-! ## The transport of the store -/

section Transport

variable (publicNames : Finset Name)

/-- **The transport of the store**: the ledger store's, under π's rules. -/
abbrev storeTransport : Transport (store publicNames) := Ledger.transport (hidden publicNames) (PiRule publicNames)

/-- **Diamonds close in the store** whenever both orders are admitted. -/
theorem storeTransport_closes : (storeTransport publicNames).Closes :=
  Ledger.transport_closes (hidden publicNames) (PiRule publicNames)

/-- **Independence in the store is the four admissions.** -/
theorem store_independent_iff {σ : State} {f g : Fir Process × List Name} :
    (storeTransport publicNames).Independent σ f g ↔
      ∃ (first : (store publicNames).Admits (s := σ) f) (second : (store publicNames).Admits (s := σ) g),
        (store publicNames).Admits (s := (store publicNames).result (s := σ) f first) g ∧
          (store publicNames).Admits (s := (store publicNames).result (s := σ) g second) f :=
  Transport.independent_iff_admits (storeTransport_closes publicNames)

end Transport

/-! ## Interchange -/

section Interchange

variable {publicNames : Finset Name}

/-- The occurrences after a communication: those before but its two, and its continuation. -/
theorem mem_present_communication {σ : State} {input output : Occ Process} {x y z : Name} {R : Process} {k : ℕ}
    (admitted : (store publicNames).Admits (s := σ) (communication input output x y z R k)) {o : Occ Process} :
    o ∈ ((store publicNames).result (s := σ) _ admitted).1.present ↔
      (o ∈ σ.1.present ∧ o ≠ input ∧ o ≠ output) ∨ o = (R.substitute y z, k) := by
  rw [Ledger.mem_present_after admitted]
  simp [communication]

/-- **Communications on disjoint occurrences are independent** in the transport of the store, their continuations made
at two copies absent from the state. -/
theorem communications_independent {σ : State} (sound : Sound publicNames σ) {i₁ o₁ i₂ o₂ : Occ Process}
    {x₁ y₁ z₁ x₂ y₂ z₂ : Name} {R₁ R₂ : Process} {k₁ k₂ : ℕ}
    (input₁ : i₁.1 = .input x₁ y₁ R₁) (output₁ : o₁.1 = .output x₁ z₁)
    (input₂ : i₂.1 = .input x₂ y₂ R₂) (output₂ : o₂.1 = .output x₂ z₂)
    (i₁In : i₁ ∈ σ.1.present) (o₁In : o₁ ∈ σ.1.present) (i₂In : i₂ ∈ σ.1.present) (o₂In : o₂ ∈ σ.1.present)
    (inputsApart : i₁ ≠ i₂) (outputsApart : o₁ ≠ o₂)
    (made₁ : (R₁.substitute y₁ z₁, k₁) ∉ σ.1.present) (made₂ : (R₂.substitute y₂ z₂, k₂) ∉ σ.1.present)
    (madeApart : (R₁.substitute y₁ z₁, k₁) ≠ (R₂.substitute y₂ z₂, k₂)) :
    (storeTransport publicNames).Independent σ (communication i₁ o₁ x₁ y₁ z₁ R₁ k₁)
      (communication i₂ o₂ x₂ y₂ z₂ R₂ k₂) := by
  have crossed : ∀ {i o : Occ Process} {x y z x' : Name} {R : Process}, i.1 = .input x y R → o.1 = .output x' z →
      i ≠ o :=
    fun isInput isOutput same => by
      rw [same, isOutput] at isInput
      cases isInput
  have first := communication_admits sound input₁ output₁ i₁In o₁In made₁
  have second := communication_admits sound input₂ output₂ i₂In o₂In made₂
  refine (store_independent_iff publicNames).mpr ⟨first, second, ?_, ?_⟩
  · refine communication_admits (sound_after sound first) input₂ output₂
      ((mem_present_communication first).mpr (.inl ⟨i₂In, inputsApart.symm, crossed input₂ output₁⟩))
      ((mem_present_communication first).mpr (.inl ⟨o₂In, (crossed input₁ output₂).symm, outputsApart.symm⟩))
      fun inside => ?_
    rcases (mem_present_communication first).mp inside with ⟨present, -⟩ | same
    · exact made₂ present
    · exact madeApart same.symm
  · refine communication_admits (sound_after sound second) input₁ output₁
      ((mem_present_communication second).mpr (.inl ⟨i₁In, inputsApart, crossed input₁ output₂⟩))
      ((mem_present_communication second).mpr (.inl ⟨o₁In, (crossed input₂ output₁).symm, outputsApart⟩))
      fun inside => ?_
    rcases (mem_present_communication second).mp inside with ⟨present, -⟩ | same
    · exact made₁ present
    · exact madeApart same

/-- **The placement preserves interchange.** At a related state, two communications on disjoint occurrences complete two
reductions of the process held, by independent firings. -/
theorem store_preservesInterchange {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {i₁ o₁ i₂ o₂ : Occ Process} {x₁ y₁ z₁ x₂ y₂ z₂ : Name} {R₁ R₂ : Process} {k₁ k₂ : ℕ}
    (input₁ : i₁.1 = .input x₁ y₁ R₁) (output₁ : o₁.1 = .output x₁ z₁)
    (input₂ : i₂.1 = .input x₂ y₂ R₂) (output₂ : o₂.1 = .output x₂ z₂)
    (i₁In : i₁ ∈ σ.1.present) (o₁In : o₁ ∈ σ.1.present) (i₂In : i₂ ∈ σ.1.present) (o₂In : o₂ ∈ σ.1.present)
    (inputsApart : i₁ ≠ i₂) (outputsApart : o₁ ≠ o₂)
    (made₁ : (R₁.substitute y₁ z₁, k₁) ∉ σ.1.present) (made₂ : (R₂.substitute y₂ z₂, k₂) ∉ σ.1.present)
    (madeApart : (R₁.substitute y₁ z₁, k₁) ≠ (R₂.substitute y₂ z₂, k₂)) :
    ∃ b b', source.Step a b ∧ source.Step a b' ∧
      PreservesInterchange (store publicNames) (Related publicNames) (storeTransport publicNames) b b' σ := by
  have first := communication_admits related.sound input₁ output₁ i₁In o₁In made₁
  have second := communication_admits related.sound input₂ output₂ i₂In o₂In made₂
  obtain ⟨b, stepped, shows⟩ :=
    communicate_observed related.shows first (x := x₁) (y := y₁) (z := z₁) (R := R₁) rfl rfl
  obtain ⟨b', stepped', shows'⟩ :=
    communicate_observed related.shows second (x := x₂) (y := y₂) (z := z₂) (R := R₂) rfl rfl
  exact ⟨b, b', stepped, stepped', _, _,
    communications_independent related.sound input₁ output₁ input₂ output₂ i₁In o₁In i₂In o₂In inputsApart
      outputsApart made₁ made₂ madeApart,
    ⟨first, ⟨sound_after related.sound first, shows⟩⟩, ⟨second, ⟨sound_after related.sound second, shows'⟩⟩⟩

end Interchange

/-! ## Parallel composition -/

section Parallel

variable {publicNames : Finset Name}

/-- **The union of two states**: their knowledge, occurrences and ledgers joined. -/
def storeUnion (σ τ : State) : State :=
  (⟨σ.1.equations ++ τ.1.equations, σ.1.present ∪ τ.1.present⟩, σ.2 ∪ τ.2)

/-- Two states compose when their occurrences and their ledgers are apart. -/
def Composable (σ τ : State) : Prop := Disjoint σ.1.present τ.1.present ∧ Disjoint σ.2 τ.2

/-- **Keys compose**: processes with the keys of two others compose to the key of their composition. -/
theorem key_par {P P' Q Q' : Process} (first : key P = key P') (second : key Q = key Q') :
    key (P ||| Q) = key (P' ||| Q') := by
  have PIn := translation_process P
  have PIn' := translation_process P'
  have QIn := translation_process Q
  have QIn' := translation_process Q'
  exact canonical.same (translation_process (P ||| Q))
    (.trans _ _ _ (par_translation P Q)
      (.trans _ _ _ (par_congr PIn PIn' QIn (equivalent_of_canon_eq PIn PIn' first))
        (.trans _ _ _ (par_congr_right PIn' QIn QIn' (equivalent_of_canon_eq QIn QIn' second))
          (.symm _ _ (par_translation P' Q')))))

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
  refine ⟨⟨fun e member => ?_, fun o member => ?_, ?_, fun n member => ?_⟩,
    names ++ names', occurrences ++ occurrences', ⟨?_, fun n => ?_, ?_, fun o => ?_⟩, ?_⟩
  · rcases List.mem_append.mp member with inP | inQ
    · exact soundP.trivialEquations e inP
    · exact soundQ.trivialEquations e inQ
  · rcases Finset.mem_union.mp member with inP | inQ
    · exact soundP.unreplicated o inP
    · exact soundQ.unreplicated o inQ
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

/-- **At a state of guards every admitted firing is a communication** of an input atom and an output atom on one
name: each heating rule takes an atom with unheated structure. -/
theorem communication_of_cold {σ : State} (cold : ∀ o ∈ σ.1.present, heat o.1 = 0) {f : Fir Process × List Name}
    (admitted : (store publicNames).Admits (s := σ) f) :
    ∃ i ∈ σ.1.present, ∃ o ∈ σ.1.present, ∃ (x y z : Name) (R : Process),
      i.1 = .input x y R ∧ o.1 = .output x z := by
  have takenAtom : ∀ S ∈ f.1.rule.take, ∃ o ∈ σ.1.present, o.1 = S := fun S inTake => by
    rw [← Ledger.taken_labels admitted] at inTake
    obtain ⟨o, inTaken, rfl⟩ := List.mem_map.mp inTake
    exact ⟨o, Ledger.taken_present admitted inTaken, rfl⟩
  rcases admitted.2.2.2 with ⟨x, y, z, R, hrule, -⟩ | ⟨P, Q, hrule, -⟩ | ⟨hrule, -⟩ | ⟨x, P, n, -, hrule, -⟩
  · obtain ⟨i, iIn, isInput⟩ := takenAtom (.input x y R) (by rw [hrule]; simp [rule])
    obtain ⟨o, oIn, isOutput⟩ := takenAtom (.output x z) (by rw [hrule]; simp [rule])
    exact ⟨i, iIn, o, oIn, x, y, z, R, isInput, isOutput⟩
  · obtain ⟨o, oIn, isPar⟩ := takenAtom (.par P Q) (by rw [hrule]; simp [rule])
    have hot := cold o oIn
    rw [isPar] at hot
    simp [heat] at hot
  · obtain ⟨o, oIn, isNil⟩ := takenAtom .nil (by rw [hrule]; simp [rule])
    have hot := cold o oIn
    rw [isNil] at hot
    simp [heat] at hot
  · obtain ⟨o, oIn, isNu⟩ := takenAtom (.nu x P) (by rw [hrule]; simp [rule])
    have hot := cold o oIn
    rw [isNu] at hot
    simp [heat] at hot

/-- **A state of guards with no input atom and output atom on one name has no step.** -/
theorem no_step_of_apart {σ : State} (cold : ∀ o ∈ σ.1.present, heat o.1 = 0)
    (apart : ∀ i ∈ σ.1.present, ∀ o ∈ σ.1.present, ∀ (x y z : Name) (R : Process),
      i.1 = .input x y R → o.1 ≠ .output x z) :
    ∀ σ', ¬ (target publicNames).Step σ σ' := by
  rintro σ' ⟨f, admitted, -⟩
  obtain ⟨i, iIn, o, oIn, x, y, z, R, isInput, isOutput⟩ := communication_of_cold cold admitted
  exact apart i iIn o oIn x y z R isInput isOutput

/-- **A related state of guards with no input atom and output atom on one name holds a stuck source state**: a
source step would be silent steps, of which there are none from guards, and a communication. -/
theorem stuck_of_apart {a : Pattern} {σ : State} (related : Related publicNames a σ)
    (cold : ∀ o ∈ σ.1.present, heat o.1 = 0)
    (apart : ∀ i ∈ σ.1.present, ∀ o ∈ σ.1.present, ∀ (x y z : Name) (R : Process),
      i.1 = .input x y R → o.1 ≠ .output x z) :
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

/-! ## Scope extrusion and the exchange of restrictions -/

section Equations

/-- **The hosting absorbs π's structural congruence**: congruent processes are held by the same states. -/
theorem absorbsEquations (publicNames : Finset Name) :
    AbsorbsEquations (fun (P : Process) (σ : State) => Related publicNames (key P) σ) Congruent := by
  intro P Q σ congruent related
  show Related publicNames (key Q) σ
  rw [← key_eq_of_congruent congruent]
  exact related

variable {publicNames : Finset Name}

/-- **Scope extrusion is no firing**: a state that holds `(νx)P | Q`, with `x` not free in `Q`, holds `(νx)(P | Q)`,
and so reaching a state that holds it costs no firing. -/
theorem extrusion_free {x : Name} {P Q : Process} (absent : x ∉ Q.freeNames) {σ : State}
    (related : Related publicNames (key (Process.nu x P ||| Q)) σ) :
    Related publicNames (key (.nu x (P ||| Q))) σ ∧
      ¬ CostsAtLeast (source := source) (target := target publicNames) (Related publicNames)
        (key (.nu x (P ||| Q))) σ 1 := by
  have congruent : Congruent (Process.nu x P ||| Q) (.nu x (P ||| Q)) := ⟨.symm _ _ (.nu_par x P Q absent)⟩
  have moved : Related publicNames (key (.nu x (P ||| Q))) σ := absorbsEquations publicNames congruent related
  exact ⟨moved, not_costsAtLeast_one_of_related moved⟩

/-- **The exchange of restrictions is no firing**: a state that holds `(νx)(νy)P` holds `(νy)(νx)P`. -/
theorem exchange_free {x y : Name} {P : Process} {σ : State}
    (related : Related publicNames (key (.nu x (.nu y P))) σ) :
    Related publicNames (key (.nu y (.nu x P))) σ ∧
      ¬ CostsAtLeast (source := source) (target := target publicNames) (Related publicNames)
        (key (.nu y (.nu x P))) σ 1 := by
  have congruent : Congruent (.nu x (.nu y P)) (.nu y (.nu x P)) := ⟨.nu_swap x y P⟩
  have moved : Related publicNames (key (.nu y (.nu x P))) σ := absorbsEquations publicNames congruent related
  exact ⟨moved, not_costsAtLeast_one_of_related moved⟩

/-- **Reaching a source state a state does not hold costs a firing.** -/
theorem costs_one_of_not_related {b : Pattern} {σ : State} (notRelated : ¬ Related publicNames b σ) :
    CostsAtLeast (source := source) (target := target publicNames) (Related publicNames) b σ 1 := by
  intro final path relatedB
  cases path with
  | refl => exact absurd relatedB notRelated
  | cons _ rest => exact Nat.le_add_left 1 rest.length

end Equations

/-! ## Residue -/

section Residue

variable {publicNames : Finset Name}

/-- **A part of a state**: its knowledge, occurrences and ledger within the state's, and not the state itself. -/
def StatePart (τ σ : State) : Prop :=
  (∀ e ∈ τ.1.equations, e ∈ σ.1.equations) ∧ τ.1.present ⊆ σ.1.present ∧ τ.2 ⊆ σ.2 ∧ τ ≠ σ

/-- **A ledger part**: the same configuration, fewer issued names. -/
def LedgerPart (τ σ : State) : Prop := τ.1 = σ.1 ∧ τ.2 ⊂ σ.2

/-- **An occurrence part**: the same knowledge and ledger, fewer occurrences. -/
def OccurrencePart (τ σ : State) : Prop := τ.1.equations = σ.1.equations ∧ τ.1.present ⊂ σ.1.present ∧ τ.2 = σ.2

/-- **The knowledge carries nothing**: forgetting it keeps a state related. -/
theorem forget_knowledge {a : Pattern} {σ : State} (related : Related publicNames a σ) :
    Related publicNames a (⟨[], σ.1.present⟩, σ.2) := by
  obtain ⟨names, occurrences, enumerates, shown⟩ := related.shows
  refine ⟨⟨fun e member => absurd member List.not_mem_nil, related.sound.unreplicated, ?_,
    related.sound.issuedHidden⟩, names, occurrences,
    ⟨enumerates.names_nodup, enumerates.mem_names, enumerates.occurrences_nodup, enumerates.mem_occurrences⟩, shown⟩
  intro n member
  rcases member with ⟨e, inEquations, -⟩ | ⟨o, present, named⟩
  · exact absurd inEquations List.not_mem_nil
  · exact related.sound.issued (Or.inr ⟨o, present, named⟩)

/-- **Every firing records knowledge**: the equations of its take, each an atom equal to itself. -/
theorem knowledge_after {σ : State} {f : Fir Process × List Name}
    (admitted : (store publicNames).Admits (s := σ) f) :
    ((store publicNames).result (s := σ) f admitted).1.equations ≠ [] := by
  have takes := Ledger.taken_labels admitted
  have nonempty : f.1.rule.take ≠ [] := by
    rcases admitted.2.2.2 with ⟨_, _, _, _, hrule, -⟩ | ⟨_, _, hrule, -⟩ | ⟨hrule, -⟩ | ⟨_, _, _, -, hrule, -⟩ <;>
      rw [hrule] <;> simp [rule]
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
  refine ⟨fun related' => related'.sound.issued, fun covers => ⟨⟨related.sound.trivialEquations,
    related.sound.unreplicated, covers, fun n member => related.sound.issuedHidden n (sub member)⟩, ?_⟩⟩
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

end Residue

/-! ## Strictness -/

/-- **The correspondence is not strict**: the store of `0` holds `0` with potential one. -/
theorem not_strict (publicNames : Finset Name) : ¬ Strict (correspondence publicNames) := fun strict => by
  have related := initial_related (publicNames := publicNames) (P := .nil) (by simp [Process.freeNames]) rfl
  have zero : potential (initial .nil) = 0 := strict related
  rw [potential_eq_sum] at zero
  simp [initial, heat] at zero

/-! ## Controls -/

namespace Controls

variable {publicNames : Finset Name} {n m a y : Name}

/-! ### Interchange on two issued names -/

/-- Four occurrences: an input on `n` and an output of `a` on `n`, an input on `m` and an output of `a` on `m`. -/
def fourOccurrences (n m a y : Name) : List (Occ Process) :=
  [(.input n y .nil, 0), (.output n a, 1), (.input m y .nil, 2), (.output m a, 3)]

/-- **The store of four atoms on the issued names `n` and `m`.** -/
def fourStore (n m a y : Name) : State := stateOf [n, m] (fourOccurrences n m a y)

theorem fourStore_sound (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames) (mHidden : m ∉ publicNames) :
    Sound publicNames (fourStore n m a y) :=
  sound_stateOf (by simp [fourOccurrences, replicationFree]) (by simp [fourOccurrences, Process.freeNames, aPublic])
    (by simp [nHidden, mHidden])

theorem fourOccurrences_nodup : (fourOccurrences n m a y).Nodup :=
  List.Nodup.of_map Prod.snd (by decide : ([0, 1, 2, 3] : List ℕ).Nodup)

/-- **Two communications on two issued names are independent.** -/
theorem two_communications_independent (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames)
    (mHidden : m ∉ publicNames) :
    (storeTransport publicNames).Independent (fourStore n m a y)
      (communication (.input n y .nil, 0) (.output n a, 1) n y a .nil 4)
      (communication (.input m y .nil, 2) (.output m a, 3) m y a .nil 5) := by
  apply communications_independent (fourStore_sound aPublic nHidden mHidden) <;>
    simp [fourStore, stateOf, fourOccurrences]

/-- **The interchange of the two reductions is preserved**: the two communications complete two reductions of the
process held by the four atoms, by independent firings. -/
theorem two_reductions_interchange (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames)
    (mHidden : m ∉ publicNames) (different : n ≠ m) :
    ∃ b b', source.Step (key (readback [n, m] (fourOccurrences n m a y))) b ∧
      source.Step (key (readback [n, m] (fourOccurrences n m a y))) b' ∧
      PreservesInterchange (store publicNames) (Related publicNames) (storeTransport publicNames) b b'
        (fourStore n m a y) := by
  refine store_preservesInterchange (related_stateOf (fourStore_sound aPublic nHidden mHidden)
      (by simp [different]) fourOccurrences_nodup)
    (i₁ := (.input n y .nil, 0)) (o₁ := (.output n a, 1)) (i₂ := (.input m y .nil, 2)) (o₂ := (.output m a, 3))
    (x₁ := n) (y₁ := y) (z₁ := a) (R₁ := .nil) (x₂ := m) (y₂ := y) (z₂ := a) (R₂ := .nil) (k₁ := 4) (k₂ := 5)
    rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [fourStore, stateOf, fourOccurrences]

/-- **Control: two communications of the same occurrences are independent in no order**, although both are admitted. -/
theorem same_occurrences_not_independent (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames)
    (mHidden : m ∉ publicNames) :
    (store publicNames).Admits (s := fourStore n m a y)
        (communication (.input n y .nil, 0) (.output n a, 1) n y a .nil 4) ∧
      (store publicNames).Admits (s := fourStore n m a y)
        (communication (.input n y .nil, 0) (.output n a, 1) n y a .nil 5) ∧
      ¬ (storeTransport publicNames).Independent (fourStore n m a y)
        (communication (.input n y .nil, 0) (.output n a, 1) n y a .nil 4)
        (communication (.input n y .nil, 0) (.output n a, 1) n y a .nil 5) := by
  refine ⟨?_, ?_, not_independent_of_common_take (store publicNames) (storeTransport publicNames)
    (o := (.input n y .nil, 0)) (List.mem_cons.mpr (.inl rfl)) (List.mem_cons.mpr (.inl rfl))⟩ <;>
    apply communication_admits (fourStore_sound aPublic nHidden mHidden) <;> simp [fourStore, stateOf, fourOccurrences]

/-! ### Rigid names -/

/-- **Atoms on two distinct issued names never communicate; on one issued name they do.** The state of an input on
`n` and an output on `m` has no step at all; the state of an input and an output on `n` communicates. -/
theorem rigid_names (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames) (different : n ≠ m) :
    (∀ σ', ¬ (target publicNames).Step (stateOf [n, m] [(.input n y .nil, 0), (.output m a, 1)]) σ') ∧
      ∃ σ', (target publicNames).Step (stateOf [n] [(.input n y .nil, 0), (.output n a, 1)]) σ' := by
  refine ⟨no_step_of_apart (fun o member => ?_) (fun i iIn o oIn x y' z R isInput isOutput => ?_), ?_⟩
  · simp only [stateOf, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · simp only [stateOf, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at iIn oIn
    rcases iIn with rfl | rfl <;> rcases oIn with rfl | rfl <;> simp_all
  · have admitted := communication_admits (publicNames := publicNames)
      (sound_stateOf (names := [n]) (occurrences := [(.input n y .nil, 0), (.output n a, 1)])
        (by simp [replicationFree]) (by simp [Process.freeNames, aPublic]) (by simp [nHidden]))
      (input := (.input n y .nil, 0)) (output := (.output n a, 1)) (x := n) (y := y) (z := a) (R := .nil) (k := 2)
      rfl rfl (by simp [stateOf]) (by simp [stateOf]) (by simp [stateOf])
    exact ⟨_, _, admitted, rfl⟩

/-! ### Ledgers apart -/

/-- `(νm)m(y).0` and `(νn)n(y).0` have one key. -/
theorem key_rename (different : n ≠ m) (yn : y ≠ n) :
    key (.nu m (.input m y .nil)) = key (.nu n (.input n y .nil)) := by
  have absent : m ∉ (Process.input n y .nil).freeNames := by
    simp [Process.freeNames, Ne.symm different]
  have renamed : (Process.input n y .nil).substitute n m = .input m y .nil := by
    rw [Process.substitute]
    simp [yn, Process.freeNames]
  have congruent : Congruent (.nu n (.input n y .nil)) (.nu m ((Process.input n y .nil).substitute n m)) :=
    ⟨.alpha_nu n m _ absent⟩
  rw [renamed] at congruent
  exact (key_eq_of_congruent congruent).symm

/-- **Control: composition needs the ledgers apart.** The one-atom stores of `(νn)n̄a` and `(νn)n(y).0` both issued
`n`, and their union communicates on `n`. But `(νn)n̄a | (νn)n(y).0` is stuck: it is also held by the union of the
first store with the one-atom store of `(νm)m(y).0`, whose two atoms are on two names. Two stores that issued one name
for two restrictions identify them. -/
theorem shared_ledger (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames) (mHidden : m ∉ publicNames)
    (different : n ≠ m) (yn : y ≠ n) :
    ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related publicNames (key P) σ) (· ||| ·) storeUnion
      (fun _ _ => True) := by
  intro parallel
  have send : Related publicNames (key (.nu n (.output n a))) (stateOf [n] [(.output n a, 0)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n])
      (occurrences := [(.output n a, 0)]) (by simp [replicationFree]) (by simp [Process.freeNames, aPublic])
      (by simp [nHidden])) (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one] at related
  have receive : Related publicNames (key (.nu n (.input n y .nil))) (stateOf [n] [(.input n y .nil, 1)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n])
      (occurrences := [(.input n y .nil, 1)]) (by simp [replicationFree]) (by simp [Process.freeNames])
      (by simp [nHidden])) (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one] at related
  have receive' : Related publicNames (key (.nu n (.input n y .nil))) (stateOf [m] [(.input m y .nil, 1)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [m])
      (occurrences := [(.input m y .nil, 1)]) (by simp [replicationFree]) (by simp [Process.freeNames])
      (by simp [mHidden])) (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one, key_rename different yn] at related
  -- the union that shares `n` communicates
  have shared := parallel send receive trivial
  have admitted := communication_admits shared.sound (input := (.input n y .nil, 1)) (output := (.output n a, 0))
    (x := n) (y := y) (z := a) (R := .nil) (k := 2) rfl rfl (by simp [storeUnion, stateOf])
    (by simp [storeUnion, stateOf]) (by simp [storeUnion, stateOf])
  obtain ⟨b, stepped, -⟩ := communicate_observed shared.shows admitted (x := n) (y := y) (z := a) (R := .nil) rfl rfl
  -- the union with the ledgers apart holds the same process, and is stuck
  have composable : Composable (stateOf [n] [(.output n a, 0)]) (stateOf [m] [(.input m y .nil, 1)]) := by
    refine ⟨by simp [stateOf], Set.disjoint_left.mpr fun k inN inM => different ?_⟩
    simp only [stateOf, Set.mem_ofPred_eq, List.mem_singleton] at inN inM
    exact inN.symm.trans inM
  have apart := parallelIsUnion publicNames send receive' composable
  refine stuck_of_apart apart (fun o member => ?_) (fun i iIn o oIn x y' z R isInput isOutput => ?_) b stepped
  · simp only [storeUnion, stateOf, Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;> rfl
  · simp only [storeUnion, stateOf, Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at iIn oIn
    rcases iIn with rfl | rfl <;> rcases oIn with rfl | rfl <;> simp_all

/-! ### Scope extrusion -/

/-- **Scope extrusion at the store of a process**: the store of `(νn)n̄a | a(y).0` holds `(νn)(n̄a | a(y).0)`. -/
theorem extrusion_at_store (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames) :
    Related publicNames (key (.nu n (Process.output n a ||| Process.input a y .nil)))
      (initial (Process.nu n (.output n a) ||| Process.input a y .nil)) := by
  have absent : n ∉ (Process.input a y .nil).freeNames := by
    intro member
    simp [Process.freeNames] at member
    exact nHidden (by rw [member]; exact aPublic)
  refine (extrusion_free (P := .output n a) absent (initial_related ?_ rfl)).1
  intro k member
  have isA : k = a := by
    simp [Process.freeNames] at member
    tauto
  rw [isA]
  exact aPublic

/-- **Control: a communication is a firing.** The store of `n(y).0` and `n̄a` under the issued name `n` holds a source
state with a step, and `0`, held by the empty store, has none: the store must fire to hold `0`. -/
theorem communication_costs_one (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames) :
    CostsAtLeast (source := source) (target := target publicNames) (Related publicNames) (key .nil)
      (stateOf [n] [(.input n y .nil, 0), (.output n a, 1)]) 1 := by
  apply costs_one_of_not_related
  intro relatedNil
  have sound := sound_stateOf (publicNames := publicNames) (names := [n])
    (occurrences := [(.input n y .nil, 0), (.output n a, 1)]) (by simp [replicationFree])
    (by simp [Process.freeNames, aPublic]) (by simp [nHidden])
  have related := related_stateOf sound (List.nodup_singleton _) (by simp)
  have admitted := communication_admits sound (input := (.input n y .nil, 0)) (output := (.output n a, 1))
    (x := n) (y := y) (z := a) (R := .nil) (k := 2) rfl rfl (by simp [stateOf]) (by simp [stateOf])
    (by simp [stateOf])
  obtain ⟨b, stepped, -⟩ := communicate_observed related.shows admitted (x := n) (y := y) (z := a) (R := .nil) rfl rfl
  have empty : Related publicNames (key .nil) (stateOf [] []) :=
    related_stateOf (sound_stateOf (by simp) (by simp) (by simp)) List.nodup_nil List.nodup_nil
  rw [shows_unique related.shows relatedNil.shows] at stepped
  exact stuck_of_apart empty (fun _ member => by simp [stateOf] at member)
    (fun _ inside => by simp [stateOf] at inside) b stepped

/-! ### Residue -/

/-- **Control: an unheated atom is residue.** The store of `0` and the empty store both hold `0`. -/
theorem nil_atom_is_residue : HoldsResidue (Related publicNames) OccurrencePart (key .nil) (initial .nil) := by
  refine ⟨(⟨[], ∅⟩, ∅), ⟨rfl, Finset.empty_ssubset.mpr (Finset.singleton_nonempty _), rfl⟩,
    ⟨⟨fun e member => absurd member List.not_mem_nil, fun o member => absurd member (Finset.notMem_empty o), ?_,
      fun k member => absurd member (Set.notMem_empty k)⟩, [], [],
      ⟨List.nodup_nil, fun k => ?_, List.nodup_nil, fun o => ?_⟩, rfl⟩⟩
  · intro k member
    rcases member with ⟨e, inEquations, -⟩ | ⟨o, present, -⟩
    · exact absurd inEquations List.not_mem_nil
    · exact absurd present (Finset.notMem_empty o)
  · simp
  · simp

/-- **Control: the occurrences of a heated state that communicates hold no residue.** The state of an input and an
output on the issued name `n` holds a source state with a step; a state with fewer of its occurrences has no input atom
and output atom on one name, so it holds only stuck source states. -/
theorem communicating_occurrences_hold_no_residue (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames) :
    ¬ HoldsResidue (Related publicNames) OccurrencePart (key (readback [n] [(.input n y .nil, 0), (.output n a, 1)]))
      (stateOf [n] [(.input n y .nil, 0), (.output n a, 1)]) := by
  rintro ⟨τ, ⟨-, smaller, -⟩, related'⟩
  obtain ⟨within, notAll⟩ := smaller
  have sound := sound_stateOf (publicNames := publicNames) (names := [n])
    (occurrences := [(.input n y .nil, 0), (.output n a, 1)]) (by simp [replicationFree])
    (by simp [Process.freeNames, aPublic]) (by simp [nHidden])
  have related := related_stateOf sound (List.nodup_singleton _) (by simp)
  have admitted := communication_admits sound (input := (.input n y .nil, 0)) (output := (.output n a, 1))
    (x := n) (y := y) (z := a) (R := .nil) (k := 2) rfl rfl (by simp [stateOf]) (by simp [stateOf])
    (by simp [stateOf])
  obtain ⟨b, stepped, -⟩ := communicate_observed related.shows admitted (x := n) (y := y) (z := a) (R := .nil) rfl rfl
  have occurrenceOf : ∀ o ∈ τ.1.present, o = (.input n y .nil, 0) ∨ o = (.output n a, 1) := fun o member => by
    simpa [stateOf] using within member
  refine stuck_of_apart related' (fun o member => ?_) (fun i iIn o oIn x y' z R isInput isOutput => ?_) b stepped
  · rcases occurrenceOf o member with rfl | rfl <;> rfl
  · rcases occurrenceOf i iIn with rfl | rfl
    · rcases occurrenceOf o oIn with rfl | rfl
      · simp at isOutput
      · apply notAll
        intro r member
        simp only [stateOf, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact iIn
        · exact oIn
    · simp at isInput

/-- **Control: an issued name nothing mentions is ledger residue.** The store with the issued name `n` and no atom
holds `(νn)0`, and so does the store with nothing. -/
theorem garbage_name_is_residue (nHidden : n ∉ publicNames) :
    HoldsResidue (Related publicNames) LedgerPart (key (readback [n] [])) (stateOf [n] []) := by
  have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n]) (occurrences := [])
    (by simp) (by simp) (by simp [nHidden])) (List.nodup_singleton _) List.nodup_nil
  refine (ledger_residue_iff related).mpr ⟨n, List.mem_singleton.mpr rfl, ?_⟩
  rintro (⟨e, inEquations, -⟩ | ⟨o, present, -⟩)
  · exact absurd inEquations List.not_mem_nil
  · simp [stateOf] at present

/-- **Control: an issued name an atom mentions is not ledger residue.** -/
theorem mentioned_name_is_not_residue (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames) :
    ¬ HoldsResidue (Related publicNames) LedgerPart (key (readback [n] [(.output n a, 0)]))
      (stateOf [n] [(.output n a, 0)]) := by
  have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n])
    (occurrences := [(.output n a, 0)]) (by simp [replicationFree]) (by simp [Process.freeNames, aPublic])
    (by simp [nHidden])) (List.nodup_singleton _) (List.nodup_singleton _)
  rw [ledger_residue_iff related]
  rintro ⟨k, inLedger, unmentioned⟩
  have isN : k = n := by simpa [stateOf] using inLedger
  exact unmentioned (Or.inr ⟨(.output n a, 0), by simp [stateOf], by rw [isN]; simp [Process.freeNames],
    by rw [isN]; exact nHidden⟩)

/-! ### Inhabitants -/

/-- **The controls' hypotheses are inhabited**: `a` public, `n` and `m` two other names apart, and `y` apart from
`n`. -/
theorem controls_inhabited :
    ("a" : Name) ∈ ({"a"} : Finset Name) ∧ ("n" : Name) ∉ ({"a"} : Finset Name) ∧
      ("m" : Name) ∉ ({"a"} : Finset Name) ∧ ("n" : Name) ≠ "m" ∧ ("y" : Name) ≠ "n" :=
  ⟨by simp, by simp, by simp, by decide, by decide⟩

/-- The control on ledgers apart, at concrete names. -/
theorem shared_ledger_at_names :
    ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related {"a"} (key P) σ) (· ||| ·) storeUnion
      (fun _ _ => True) :=
  shared_ledger (n := "n") (m := "m") (a := "a") (y := "y") controls_inhabited.1 controls_inhabited.2.1
    controls_inhabited.2.2.1 controls_inhabited.2.2.2.1 controls_inhabited.2.2.2.2

/-- The control on interchange, at concrete names. -/
theorem two_reductions_interchange_at_names :
    ∃ b b', source.Step (key (readback ["n", "m"] (fourOccurrences "n" "m" "a" "y"))) b ∧
      source.Step (key (readback ["n", "m"] (fourOccurrences "n" "m" "a" "y"))) b' ∧
      PreservesInterchange (store {"a"}) (Related {"a"}) (storeTransport {"a"}) b b' (fourStore "n" "m" "a" "y") :=
  two_reductions_interchange controls_inhabited.1 controls_inhabited.2.1 controls_inhabited.2.2.1
    controls_inhabited.2.2.2.1

/-- The control on rigid names, at concrete names. -/
theorem rigid_names_at_names :
    (∀ σ', ¬ (target {"a"}).Step (stateOf ["n", "m"] [(.input "n" "y" .nil, 0), (.output "m" "a", 1)]) σ') ∧
      ∃ σ', (target {"a"}).Step (stateOf ["n"] [(.input "n" "y" .nil, 0), (.output "n" "a", 1)]) σ' :=
  rigid_names controls_inhabited.1 controls_inhabited.2.1 controls_inhabited.2.2.2.1

end Controls

/-! ## Restricted names as unknowns -/

namespace Unknowns

open Mettapedia.Logic.LP (LPSignature Term Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FirstOrder (action)

/-- **Atoms over unknowns**: a constant for each name, an unknown for each number, and one symbol of arity one for an
input (`true`) and one for an output (`false`) on a channel. -/
abbrev signature : LPSignature where
  constants := Name
  vars := ℕ
  relationSymbols := Empty
  relationArity := fun r => r.elim
  functionSymbols := Bool
  functionArity := fun _ => 1

/-- An input (`true`) or an output (`false`) on a channel. -/
def onChannel (input : Bool) (channel : Term signature) : Term signature := .app input fun _ => channel

/-- The channel of an atom. -/
def channelOf : Term signature → Term signature
  | .app _ arguments => arguments ⟨0, Nat.one_pos⟩
  | other => other

/-- The two atoms: an input on `first` at occurrence `0`, an output on `second` at every other. -/
def atomOf (first second : Term signature) : ℕ → Term signature
  | 0 => onChannel true first
  | _ => onChannel false second

/-- **The take equations of a communication**: its patterns, an input and an output on the unknown channel `2`,
against the input atom on `first` and the output atom on `second`. -/
def commEquations (first second : Term signature) : EquationStore (Term signature) :=
  Selection.equations (atomOf first second) [onChannel true (.var 2), onChannel false (.var 2)] [0, 1]

theorem commEquations_eq (first second : Term signature) :
    commEquations first second =
      [(onChannel true (.var 2), onChannel true first), (onChannel false (.var 2), onChannel false second)] := rfl

theorem channel_eq {θ : Subst signature} {input : Bool} {channel : Term signature}
    (solves : (action signature).Solves θ (onChannel input (.var 2), onChannel input channel)) :
    θ 2 = θ.applyTerm channel :=
  congrArg channelOf solves

/-- **The solutions of a communication's take equations** send the channel unknown to both atoms' channels. -/
theorem models_iff (θ : Subst signature) (first second : Term signature) :
    (action signature).Models θ (commEquations first second) ↔
      θ 2 = θ.applyTerm first ∧ θ 2 = θ.applyTerm second := by
  rw [commEquations_eq]
  constructor
  · intro models
    exact ⟨channel_eq (models _ (List.mem_cons.mpr (.inl rfl))),
      channel_eq (models _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))⟩
  · rintro ⟨toFirst, toSecond⟩ e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact congrArg (onChannel true) toFirst
    · exact congrArg (onChannel false) toSecond

/-- **An unknown standing for a restricted name lets two distinct restrictions unify.** With the restrictions of
an input atom and of an output atom as two unknowns, the take equations of a communication are solvable, and every
solution identifies the two. -/
theorem unknowns_identify :
    (action signature).Consistent (commEquations (.var 0) (.var 1)) ∧
      ∀ θ : Subst signature, (action signature).Models θ (commEquations (.var 0) (.var 1)) → θ 0 = θ 1 := by
  refine ⟨⟨fun _ => .var 0, (models_iff _ _ _).mpr ⟨rfl, rfl⟩⟩, fun θ models => ?_⟩
  obtain ⟨toFirst, toSecond⟩ := (models_iff θ _ _).mp models
  exact toFirst.symm.trans toSecond

/-- **Two distinct issued names do not unify**: on two distinct constants the take equations of a communication
have no solution. -/
theorem rigid_apart {first second : Name} (different : first ≠ second) :
    ¬ (action signature).Consistent (commEquations (.const first) (.const second)) := by
  rintro ⟨θ, models⟩
  obtain ⟨toFirst, toSecond⟩ := (models_iff θ _ _).mp models
  have same : (Term.const first : Term signature) = .const second := toFirst.symm.trans toSecond
  injection same with same
  exact different same

/-- **One issued name unifies with itself.** -/
theorem rigid_same (name : Name) : (action signature).Consistent (commEquations (.const name) (.const name)) :=
  ⟨fun _ => .const name, (models_iff _ _ _).mpr ⟨rfl, rfl⟩⟩

end Unknowns

#print axioms storeTransport_closes
#print axioms store_independent_iff
#print axioms communications_independent
#print axioms store_preservesInterchange
#print axioms key_par
#print axioms parallelIsUnion
#print axioms communication_of_cold
#print axioms no_step_of_apart
#print axioms stuck_of_apart
#print axioms absorbsEquations
#print axioms extrusion_free
#print axioms exchange_free
#print axioms costs_one_of_not_related
#print axioms forget_knowledge
#print axioms knowledge_after
#print axioms knowledge_residue
#print axioms related_subLedger_iff
#print axioms ledger_residue_iff
#print axioms not_strict
#print axioms Controls.two_communications_independent
#print axioms Controls.two_reductions_interchange
#print axioms Controls.same_occurrences_not_independent
#print axioms Controls.rigid_names
#print axioms Controls.shared_ledger
#print axioms Controls.extrusion_at_store
#print axioms Controls.communication_costs_one
#print axioms Controls.nil_atom_is_residue
#print axioms Controls.communicating_occurrences_hold_no_residue
#print axioms Controls.garbage_name_is_residue
#print axioms Controls.mentioned_name_is_not_residue
#print axioms Controls.controls_inhabited
#print axioms Controls.shared_ledger_at_names
#print axioms Controls.two_reductions_interchange_at_names
#print axioms Controls.rigid_names_at_names
#print axioms Unknowns.unknowns_identify
#print axioms Unknowns.rigid_apart
#print axioms Unknowns.rigid_same

end Mettapedia.GSLT.Compilation.Hosting.Restriction
