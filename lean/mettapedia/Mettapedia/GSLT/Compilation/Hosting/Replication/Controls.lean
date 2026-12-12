module

public import Mettapedia.GSLT.Compilation.Hosting.Replication.Measures

/-!
# Replication as read occurrences: controls

Positive and negative controls for the measures of the placement of π with replication, on the replicated input
`!a(y).0` and its client `āa`, with `a` public.

* **A replicated communication is one firing** (`replicated_costs_one`): the store of `!a(y).0 | āa` reaches a state
  that holds `!a(y).0` in one firing, and does not hold it before: `!a(y).0` is stuck (`server_stuck`) and
  `!a(y).0 | āa` is not (`oneClient_steps`).
* **The replicated atom is read, an input atom is taken** (`server_read`, `input_taken`).
* **Two clients interchange** (`two_clients_independent`, `two_clients_interchange`): the two replicated
  communications of `!a(y).0 | āa | āa` read one replicated atom and are independent. Two replicated communications of
  one client are independent in no order (`one_client_not_independent`).
* **Absorbed equations** (`server_equations`): the store of `!a(y).0` holds `a(y).0 | !a(y).0` and
  `!a(y).0 | !a(y).0` at no firing, and does not hold `0`: `!a(y).0` and `0` have different keys
  (`key_server_ne_nil`).
* **Residue** (`two_servers_residue`, `lone_server_not_residue`): of two copies of `!a(y).0`, one is residue; a lone
  copy is not, since `!a(y).0` and `0` have different keys. An input beside its replicated input is residue
  (`input_beside_server_residue`), by the unfolding law. An issued name nothing mentions is ledger residue
  (`garbage_name_is_residue`); one a replicated atom mentions is not (`mentioned_name_is_not_residue`).
* **Parallel composition** (`union_holds`, `shared_ledger`): the union of the stores of `!a(y).0` and `āa` holds their
  composition. Composition needs the ledgers apart: the one-atom stores of `(νn)n̄a` and `(νn)!n(y).0` both issued
  `n`, and their union serves on `n`, while the composition of the two processes is stuck.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Replication.Controls

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name Congruent parList)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir stateOf enumerates_stateOf)
open Mettapedia.GSLT.Compilation.Hosting.Restriction (State readback key key_eq_of_congruent shows_unique source
  communication storeUnion Composable key_par key_readback_one OccurrencePart LedgerPart)

variable {publicNames : Finset Name} {a y n m : Name}

/-! ## A replicated input and its clients -/

/-- The replicated input `!a(y).0`. -/
def server (a y : Name) : Process := .replicate a y .nil

/-- Its client `āa`. -/
def client (a : Name) : Process := .output a a

theorem server_names : (server a y).freeNames ⊆ {a} := by
  intro k free
  simp [server, Process.freeNames] at free
  simp [free]

theorem client_names : (client a).freeNames ⊆ {a} := by
  intro k free
  simp [client, Process.freeNames] at free
  simp [free]

theorem input_names : (Process.input a y .nil).freeNames ⊆ {a} := by
  intro k free
  simp [Process.freeNames] at free
  simp [free]

/-- A store of atoms naming only `a`, with nothing issued, is sound. -/
theorem stateOf_sound (aPublic : a ∈ publicNames) {occurrences : List (Occ Process)}
    (named : ∀ o ∈ occurrences, o.1.freeNames ⊆ {a}) : Sound publicNames (stateOf [] occurrences) :=
  sound_stateOf (fun o member k free => by
    rw [Finset.mem_singleton.mp (named o member free)]
    exact .inl aPublic) (fun _ member => absurd member List.not_mem_nil)

/-- The store of `!a(y).0`. -/
abbrev serverStore (a y : Name) : State := stateOf [] [(server a y, 0)]

/-- The store of its client. -/
abbrev clientStore (a : Name) : State := stateOf [] [(client a, 1)]

/-- The store of `!a(y).0` and one client. -/
abbrev oneClient (a y : Name) : State := stateOf [] [(server a y, 0), (client a, 1)]

/-- The store of `!a(y).0` and two clients. -/
abbrev twoClients (a y : Name) : State := stateOf [] [(server a y, 0), (client a, 1), (client a, 2)]

/-- The store of two copies of `!a(y).0`. -/
abbrev twoServers (a y : Name) : State := stateOf [] [(server a y, 0), (server a y, 1)]

/-- The store of an input `a(y).0` and its client. -/
abbrev inputStore (a y : Name) : State := stateOf [] [(.input a y .nil, 0), (client a, 1)]

theorem serverStore_related (aPublic : a ∈ publicNames) :
    Related publicNames (key (server a y)) (serverStore a y) := by
  have related := related_stateOf (stateOf_sound (publicNames := publicNames) (occurrences := [(server a y, 0)])
    aPublic fun o member => by rw [List.mem_singleton.mp member]; exact server_names) List.nodup_nil
    (List.nodup_singleton _)
  have same : key (readback [] [(server a y, 0)]) = key (server a y) := key_eq_of_congruent (Congruent.nilRight _)
  rwa [same] at related

theorem clientStore_related (aPublic : a ∈ publicNames) :
    Related publicNames (key (client a)) (clientStore a) := by
  have related := related_stateOf (stateOf_sound (publicNames := publicNames) (occurrences := [(client a, 1)])
    aPublic fun o member => by rw [List.mem_singleton.mp member]; exact client_names) List.nodup_nil
    (List.nodup_singleton _)
  have same : key (readback [] [(client a, 1)]) = key (client a) := key_eq_of_congruent (Congruent.nilRight _)
  rwa [same] at related

theorem oneClient_sound (aPublic : a ∈ publicNames) : Sound publicNames (oneClient a y) :=
  stateOf_sound aPublic fun o member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact server_names
    · exact client_names

theorem oneClient_related (aPublic : a ∈ publicNames) :
    Related publicNames (key (server a y ||| client a)) (oneClient a y) := by
  have related := related_stateOf (oneClient_sound (y := y) aPublic) List.nodup_nil
    (List.Nodup.of_map Prod.snd (by decide : ([0, 1] : List ℕ).Nodup))
  have same : key (readback [] [(server a y, 0), (client a, 1)]) = key (server a y ||| client a) :=
    key_eq_of_congruent (Congruent.par (Congruent.refl _) (Congruent.nilRight _))
  rwa [same] at related

theorem twoClients_sound (aPublic : a ∈ publicNames) : Sound publicNames (twoClients a y) :=
  stateOf_sound aPublic fun o member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact server_names
    · exact client_names
    · exact client_names

theorem twoClients_related (aPublic : a ∈ publicNames) :
    Related publicNames (key (readback [] [(server a y, 0), (client a, 1), (client a, 2)])) (twoClients a y) :=
  related_stateOf (twoClients_sound aPublic) List.nodup_nil
    (List.Nodup.of_map Prod.snd (by decide : ([0, 1, 2] : List ℕ).Nodup))

/-! ## Stuck processes -/

/-- **`!a(y).0` is stuck**: its store holds a guard and no output. -/
theorem server_stuck (aPublic : a ∈ publicNames) : ∀ b, ¬ source.Step (key (server a y)) b := by
  refine stuck_of_apart (serverStore_related aPublic) (fun o member => ?_)
    (fun i iIn o oIn x y' z R isGuard isOutput => ?_)
  · simp only [stateOf, List.mem_toFinset, List.mem_singleton] at member
    rw [member]
    rfl
  · simp only [stateOf, List.mem_toFinset, List.mem_singleton] at oIn
    rw [oIn] at isOutput
    simp [server] at isOutput

/-- **`āa` is stuck**: its store holds an output and no input. -/
theorem client_stuck (aPublic : a ∈ publicNames) : ∀ b, ¬ source.Step (key (client a)) b := by
  refine stuck_of_apart (clientStore_related aPublic) (fun o member => ?_)
    (fun i iIn o oIn x y' z R isGuard isOutput => ?_)
  · simp only [stateOf, List.mem_toFinset, List.mem_singleton] at member
    rw [member]
    rfl
  · simp only [stateOf, List.mem_toFinset, List.mem_singleton] at iIn
    rw [iIn] at isGuard
    simp [client] at isGuard

/-! ## A replicated communication is one firing -/

/-- The replicated communication of `!a(y).0` and the client at copy `copy`, its continuation made at copy `k`. -/
abbrev serve (a y : Name) (copy k : ℕ) : Fir Process × List Name :=
  replication (server a y, 0) (client a, copy) a y a .nil k

theorem serve_admits (aPublic : a ∈ publicNames) : (store publicNames).Admits (s := oneClient a y) (serve a y 1 2) :=
  replication_admits (oneClient_sound aPublic) rfl rfl (by simp [stateOf]) (by simp [stateOf])
    (by simp [stateOf, server, client])

/-- **`!a(y).0 | āa` has a step.** -/
theorem oneClient_steps (aPublic : a ∈ publicNames) : ∃ b, source.Step (key (server a y ||| client a)) b := by
  obtain ⟨b, stepped, -⟩ := replicated_observed (oneClient_related aPublic).shows (serve_admits aPublic)
    (x := a) (y := y) (z := a) (R := .nil) rfl rfl
  exact ⟨b, stepped⟩

/-- **Control: a replicated communication is one firing.** The store of `!a(y).0 | āa` does not hold `!a(y).0`, so
holding it costs a firing; the replicated communication reaches a state that holds it. -/
theorem replicated_costs_one (aPublic : a ∈ publicNames) :
    CostsAtLeast (source := source) (target := target publicNames) (Related publicNames) (key (server a y))
        (oneClient a y) 1 ∧
      ∃ σ', (target publicNames).Step (oneClient a y) σ' ∧ Related publicNames (key (server a y)) σ' := by
  refine ⟨costs_one_of_not_related fun relatedServer => ?_, ?_⟩
  · obtain ⟨b, stepped⟩ := oneClient_steps (y := y) aPublic
    rw [shows_unique (oneClient_related aPublic).shows relatedServer.shows] at stepped
    exact server_stuck aPublic b stepped
  · have admitted := serve_admits (y := y) aPublic
    refine ⟨_, ⟨_, admitted, rfl⟩, sound_after (oneClient_sound aPublic) admitted,
      [], [(.nil, 2), (server a y, 0)], ⟨List.nodup_nil, fun k => ?_, ?_, fun o => ?_⟩, ?_⟩
    · rw [Ledger.ledger_after admitted]
      simp [stateOf, serve, replication]
    · exact List.Nodup.of_map Prod.snd (by decide : ([2, 0] : List ℕ).Nodup)
    · rw [mem_present_replication admitted]
      constructor
      · intro member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact .inr (by rw [Process.substitute_nil])
        · exact .inl ⟨by simp [stateOf], by simp [server, client]⟩
      · rintro (⟨present, notClient⟩ | rfl)
        · simp only [stateOf, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at present
          rcases present with rfl | rfl
          · simp
          · exact absurd rfl notClient
        · simp
    · exact key_eq_of_congruent ((Congruent.nilLeft _).trans (Congruent.nilRight _))

/-! ## Read and take -/

/-- **Control: the replicated atom is read.** After the replicated communication of `!a(y).0 | āa`, the replicated
atom is present and the client is not. -/
theorem server_read (aPublic : a ∈ publicNames) :
    (server a y, 0) ∈ ((store publicNames).result (s := oneClient a y) _ (serve_admits aPublic)).1.present ∧
      (client a, 1) ∉ ((store publicNames).result (s := oneClient a y) _ (serve_admits aPublic)).1.present :=
  server_kept rfl rfl (serve_admits aPublic)

/-- **Control: an input atom is taken.** After the communication of `a(y).0 | āa`, the input is gone. -/
theorem input_taken (aPublic : a ∈ publicNames) :
    ∃ admitted : (store publicNames).Admits (s := inputStore a y)
        (communication (.input a y .nil, 0) (client a, 1) a y a .nil 2),
      (Process.input a y .nil, 0) ∉ ((store publicNames).result (s := inputStore a y) _ admitted).1.present := by
  have sound : Sound publicNames (inputStore a y) := stateOf_sound aPublic fun o member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact input_names
    · exact client_names
  have admitted := communication_admits sound (input := (.input a y .nil, 0)) (output := (client a, 1))
    (x := a) (y := y) (z := a) (R := .nil) (k := 2) rfl rfl (by simp [stateOf]) (by simp [stateOf])
    (by simp [stateOf, client])
  exact ⟨admitted, taken_not_mem_result (store publicNames) admitted (o := (.input a y .nil, 0))
    List.mem_cons_self⟩

/-! ## Two clients -/

/-- **Two replicated communications of two clients are independent**: they read one replicated atom. -/
theorem two_clients_independent (aPublic : a ∈ publicNames) :
    (storeTransport publicNames).Independent (twoClients a y) (serve a y 1 3) (serve a y 2 4) :=
  replications_independent (twoClients_sound aPublic) rfl rfl rfl (by simp [stateOf]) (by simp [stateOf])
    (by simp [stateOf]) (by simp) (by simp [stateOf, server, client]) (by simp [stateOf, server, client]) (by simp)

/-- **The interchange of the two clients is preserved**: the two replicated communications complete two reductions
of the process held, by independent firings. -/
theorem two_clients_interchange (aPublic : a ∈ publicNames) :
    ∃ b b', source.Step (key (readback [] [(server a y, 0), (client a, 1), (client a, 2)])) b ∧
      source.Step (key (readback [] [(server a y, 0), (client a, 1), (client a, 2)])) b' ∧
      PreservesInterchange (store publicNames) (Related publicNames) (storeTransport publicNames) b b'
        (twoClients a y) :=
  clients_preserveInterchange (twoClients_related aPublic) (server := (server a y, 0)) (o₁ := (client a, 1))
    (o₂ := (client a, 2)) (x := a) (y := y) (z₁ := a) (z₂ := a) (R := .nil) (k₁ := 3) (k₂ := 4) rfl rfl rfl
    (by simp [stateOf]) (by simp [stateOf]) (by simp [stateOf]) (by simp) (by simp [stateOf, server, client])
    (by simp [stateOf, server, client]) (by simp)

/-- **Control: two replicated communications of one client are independent in no order**, though both are
admitted: they take the same output. -/
theorem one_client_not_independent (aPublic : a ∈ publicNames) :
    (store publicNames).Admits (s := twoClients a y) (serve a y 1 3) ∧
      (store publicNames).Admits (s := twoClients a y) (serve a y 1 4) ∧
      ¬ (storeTransport publicNames).Independent (twoClients a y) (serve a y 1 3) (serve a y 1 4) := by
  refine ⟨?_, ?_, not_independent_of_common_take (store publicNames) (storeTransport publicNames)
    (o := (client a, 1)) (List.mem_singleton_self _) (List.mem_singleton_self _)⟩ <;>
    exact replication_admits (twoClients_sound aPublic) rfl rfl (by simp [stateOf]) (by simp [stateOf])
      (by simp [stateOf, server, client])

/-! ## Absorbed equations -/

/-- **`!a(y).0` and `0` have different keys**: beside a client, `!a(y).0` steps and `0` does not. -/
theorem key_server_ne_nil (aPublic : a ∈ publicNames) : key (server a y) ≠ key .nil := fun same => by
  obtain ⟨b, stepped⟩ := oneClient_steps (y := y) aPublic
  have moved : key (server a y ||| client a) = key (client a) :=
    (key_par same rfl).trans (key_eq_of_congruent (Congruent.nilLeft _))
  rw [moved] at stepped
  exact client_stuck aPublic b stepped

/-- **Control: the equations of replication are absorbed, and a replicated input is not garbage.** The store of
`!a(y).0` holds its unfolding `a(y).0 | !a(y).0` and two copies `!a(y).0 | !a(y).0`, at no firing; it does not hold
`0`. -/
theorem server_equations (aPublic : a ∈ publicNames) :
    Related publicNames (key (Process.input a y .nil ||| server a y)) (serverStore a y) ∧
      Related publicNames (key (server a y ||| server a y)) (serverStore a y) ∧
      ¬ Related publicNames (key .nil) (serverStore a y) :=
  ⟨(unfold_free (serverStore_related aPublic)).1, (idempotent_free (serverStore_related aPublic)).1,
    fun relatedNil => key_server_ne_nil aPublic (shows_unique (serverStore_related aPublic).shows relatedNil.shows)⟩

/-! ## Residue -/

/-- Two copies of `!a(y).0` have its key. -/
theorem key_twoServers : key (readback [] [(server a y, 0), (server a y, 1)]) = key (server a y) :=
  (key_eq_of_congruent (Congruent.par (Congruent.refl _) (Congruent.nilRight _))).trans (key_idempotent a y .nil)

/-- **Control: of two copies of a replicated atom, one is residue.** The store of two copies of `!a(y).0` holds
`!a(y).0`, and so does its part with one copy. -/
theorem two_servers_residue (aPublic : a ∈ publicNames) :
    HoldsResidue (Related publicNames) OccurrencePart (key (server a y)) (twoServers a y) := by
  have related := related_stateOf (stateOf_sound (publicNames := publicNames)
    (occurrences := [(server a y, 0), (server a y, 1)]) aPublic fun o member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact server_names) List.nodup_nil
    (List.Nodup.of_map Prod.snd (by decide : ([0, 1] : List ℕ).Nodup))
  rw [key_twoServers] at related
  exact duplicate_server_residue related (o₁ := (server a y, 0)) (o₂ := (server a y, 1)) (by simp [stateOf])
    (by simp [stateOf]) (by simp) rfl rfl

/-- **Control: a lone replicated atom is not residue.** The only proper part of the store of `!a(y).0` is the empty
store, which holds `0`, and `0` and `!a(y).0` have different keys: beside a client, `!a(y).0` steps and `0` does
not. -/
theorem lone_server_not_residue (aPublic : a ∈ publicNames) :
    ¬ HoldsResidue (Related publicNames) OccurrencePart (key (server a y)) (serverStore a y) := by
  rintro ⟨τ, ⟨-, smaller, sameLedger⟩, related'⟩
  have empty : τ.1.present = ∅ := by
    have smaller' : τ.1.present ⊂ {(server a y, 0)} := by simpa [stateOf] using smaller
    exact Finset.ssubset_singleton_iff.mp smaller'
  obtain ⟨names, occurrences, enumerates, shown⟩ := related'.shows
  have noOccurrences : occurrences = [] := List.eq_nil_iff_forall_not_mem.mpr fun o member => by
    have present := (enumerates.mem_occurrences o).mp member
    rw [empty] at present
    exact Finset.notMem_empty o present
  have noNames : names = [] := List.eq_nil_iff_forall_not_mem.mpr fun k member => by
    have issued := (enumerates.mem_names k).mp member
    rw [sameLedger] at issued
    simp [stateOf] at issued
  subst noOccurrences noNames
  exact key_server_ne_nil aPublic shown.symm

/-- **An input beside its replicated input is residue**: the store of `!a(y).0 | a(y).0` holds `!a(y).0`, by the
unfolding law, and so does its part without the input. -/
theorem input_beside_server_residue (aPublic : a ∈ publicNames) :
    Related publicNames (key (server a y)) (stateOf [] [(server a y, 0), (.input a y .nil, 1)]) ∧
      HoldsResidue (Related publicNames) OccurrencePart (key (server a y))
        (stateOf [] [(server a y, 0), (.input a y .nil, 1)]) := by
  have related := related_stateOf (stateOf_sound (publicNames := publicNames)
    (occurrences := [(server a y, 0), (.input a y .nil, 1)]) aPublic fun o member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact server_names
      · exact input_names) List.nodup_nil
    (List.Nodup.of_map Prod.snd (by decide : ([0, 1] : List ℕ).Nodup))
  have same : key (readback [] [(server a y, 0), (.input a y .nil, 1)]) = key (server a y) :=
    (key_eq_of_congruent ((Congruent.par (Congruent.refl _) (Congruent.nilRight _)).trans (Congruent.comm _ _))).trans
      (key_unfold a y .nil).symm
  rw [same] at related
  refine ⟨related, serverStore a y, ⟨rfl, Finset.ssubset_iff.mpr ⟨(.input a y .nil, 1), ?_, ?_⟩, rfl⟩,
    serverStore_related aPublic⟩
  · simp [stateOf, server]
  · intro o member
    simp only [stateOf, Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto

/-- **Control: an issued name nothing mentions is ledger residue.** -/
theorem garbage_name_is_residue (nHidden : n ∉ publicNames) :
    HoldsResidue (Related publicNames) LedgerPart (key (readback [n] [])) (stateOf [n] []) := by
  have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n]) (occurrences := [])
    (by simp) (by simp [nHidden])) (List.nodup_singleton _) List.nodup_nil
  refine (ledger_residue_iff related).mpr ⟨n, List.mem_singleton.mpr rfl, ?_⟩
  rintro (⟨e, inEquations, -⟩ | ⟨o, present, -⟩)
  · exact absurd inEquations List.not_mem_nil
  · simp [stateOf] at present

/-- **Control: an issued name a replicated atom mentions is not ledger residue.** -/
theorem mentioned_name_is_not_residue (nHidden : n ∉ publicNames) :
    ¬ HoldsResidue (Related publicNames) LedgerPart (key (readback [n] [(.replicate n y .nil, 0)]))
      (stateOf [n] [(.replicate n y .nil, 0)]) := by
  have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n])
    (occurrences := [(.replicate n y .nil, 0)]) (by simp [Process.freeNames]) (by simp [nHidden]))
    (List.nodup_singleton _) (List.nodup_singleton _)
  rw [ledger_residue_iff related]
  rintro ⟨k, inLedger, unmentioned⟩
  have isN : k = n := by simpa [stateOf] using inLedger
  exact unmentioned (Or.inr ⟨(.replicate n y .nil, 0), by simp [stateOf], by rw [isN]; simp [Process.freeNames],
    by rw [isN]; exact nHidden⟩)

/-! ## Parallel composition -/

/-- **Control: the union of the stores of `!a(y).0` and `āa` holds their composition.** -/
theorem union_holds (aPublic : a ∈ publicNames) :
    Related publicNames (key (server a y ||| client a)) (storeUnion (serverStore a y) (clientStore a)) :=
  parallelIsUnion publicNames (serverStore_related aPublic) (clientStore_related aPublic)
    ⟨by simp [stateOf], by simp [stateOf]⟩

/-- `(νm)!m(y).0` and `(νn)!n(y).0` have one key. -/
theorem key_rename_server (different : n ≠ m) (yn : y ≠ n) :
    key (.nu m (.replicate m y .nil)) = key (.nu n (.replicate n y .nil)) := by
  have absent : m ∉ (Process.replicate n y .nil).freeNames := by
    simp [Process.freeNames, Ne.symm different]
  have renamed : (Process.replicate n y .nil).substitute n m = .replicate m y .nil := by
    rw [Process.substitute]
    simp [yn, Process.freeNames]
  have congruent : Congruent (.nu n (.replicate n y .nil)) (.nu m ((Process.replicate n y .nil).substitute n m)) :=
    ⟨.alpha_nu n m _ absent⟩
  rw [renamed] at congruent
  exact (key_eq_of_congruent congruent).symm

/-- **Control: composition needs the ledgers apart.** The one-atom stores of `(νn)n̄a` and `(νn)!n(y).0` both issued
`n`, and their union serves on `n`. But `(νn)n̄a | (νn)!n(y).0` is stuck: it is also held by the union of the first
store with the one-atom store of `(νm)!m(y).0`, whose atoms are on two names. -/
theorem shared_ledger (aPublic : a ∈ publicNames) (nHidden : n ∉ publicNames) (mHidden : m ∉ publicNames)
    (different : n ≠ m) (yn : y ≠ n) :
    ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related publicNames (key P) σ) (· ||| ·) storeUnion
      (fun _ _ => True) := by
  intro parallel
  have send : Related publicNames (key (.nu n (.output n a))) (stateOf [n] [(.output n a, 0)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n])
      (occurrences := [(.output n a, 0)]) (by simp [Process.freeNames, aPublic]) (by simp [nHidden]))
      (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one] at related
  have serve : Related publicNames (key (.nu n (.replicate n y .nil))) (stateOf [n] [(.replicate n y .nil, 1)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n])
      (occurrences := [(.replicate n y .nil, 1)]) (by simp [Process.freeNames]) (by simp [nHidden]))
      (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one] at related
  have serve' : Related publicNames (key (.nu n (.replicate n y .nil))) (stateOf [m] [(.replicate m y .nil, 1)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [m])
      (occurrences := [(.replicate m y .nil, 1)]) (by simp [Process.freeNames]) (by simp [mHidden]))
      (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one, key_rename_server different yn] at related
  -- the union that shares `n` serves
  have shared := parallel send serve trivial
  have admitted := replication_admits shared.sound (server := (.replicate n y .nil, 1)) (output := (.output n a, 0))
    (x := n) (y := y) (z := a) (R := .nil) (k := 2) rfl rfl (by simp [storeUnion, stateOf])
    (by simp [storeUnion, stateOf]) (by simp [storeUnion, stateOf])
  obtain ⟨b, stepped, -⟩ :=
    replicated_observed shared.shows admitted (x := n) (y := y) (z := a) (R := .nil) rfl rfl
  -- the union with the ledgers apart holds the same process, and is stuck
  have composable : Composable (stateOf [n] [(.output n a, 0)]) (stateOf [m] [(.replicate m y .nil, 1)]) := by
    refine ⟨by simp [stateOf], Set.disjoint_left.mpr fun k inN inM => different ?_⟩
    simp only [stateOf, Set.mem_ofPred_eq, List.mem_singleton] at inN inM
    exact inN.symm.trans inM
  have apart := parallelIsUnion publicNames send serve' composable
  refine stuck_of_apart apart (fun o member => ?_) (fun i iIn o oIn x y' z R isGuard isOutput => ?_) b stepped
  · simp only [storeUnion, stateOf, Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;> rfl
  · simp only [storeUnion, stateOf, Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at iIn oIn
    rcases iIn with rfl | rfl <;> rcases oIn with rfl | rfl <;> simp_all

/-! ## Inhabitants -/

/-- The controls at concrete names: `a` public, `n` and `m` two other names apart, `y` apart from `n`. -/
theorem replicated_costs_one_at_names :
    CostsAtLeast (source := source) (target := target {"a"}) (Related {"a"}) (key (server "a" "y"))
        (oneClient "a" "y") 1 ∧
      ∃ σ', (target {"a"}).Step (oneClient "a" "y") σ' ∧ Related {"a"} (key (server "a" "y")) σ' :=
  replicated_costs_one Restriction.Controls.controls_inhabited.1

theorem two_clients_interchange_at_names :
    ∃ b b', source.Step (key (readback [] [(server "a" "y", 0), (client "a", 1), (client "a", 2)])) b ∧
      source.Step (key (readback [] [(server "a" "y", 0), (client "a", 1), (client "a", 2)])) b' ∧
      PreservesInterchange (store {"a"}) (Related {"a"}) (storeTransport {"a"}) b b' (twoClients "a" "y") :=
  two_clients_interchange Restriction.Controls.controls_inhabited.1

theorem residue_at_names :
    HoldsResidue (Related {"a"}) OccurrencePart (key (server "a" "y")) (twoServers "a" "y") ∧
      ¬ HoldsResidue (Related {"a"}) OccurrencePart (key (server "a" "y")) (serverStore "a" "y") :=
  ⟨two_servers_residue Restriction.Controls.controls_inhabited.1,
    lone_server_not_residue Restriction.Controls.controls_inhabited.1⟩

theorem shared_ledger_at_names :
    ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related {"a"} (key P) σ) (· ||| ·) storeUnion
      (fun _ _ => True) :=
  shared_ledger (n := "n") (m := "m") (a := "a") (y := "y") Restriction.Controls.controls_inhabited.1
    Restriction.Controls.controls_inhabited.2.1 Restriction.Controls.controls_inhabited.2.2.1
    Restriction.Controls.controls_inhabited.2.2.2.1 Restriction.Controls.controls_inhabited.2.2.2.2

#print axioms server_stuck
#print axioms replicated_costs_one
#print axioms server_read
#print axioms input_taken
#print axioms two_clients_independent
#print axioms two_clients_interchange
#print axioms one_client_not_independent
#print axioms key_server_ne_nil
#print axioms server_equations
#print axioms two_servers_residue
#print axioms lone_server_not_residue
#print axioms input_beside_server_residue
#print axioms garbage_name_is_residue
#print axioms mentioned_name_is_not_residue
#print axioms union_holds
#print axioms shared_ledger
#print axioms replicated_costs_one_at_names
#print axioms two_clients_interchange_at_names
#print axioms residue_at_names
#print axioms shared_ledger_at_names

end Mettapedia.GSLT.Compilation.Hosting.Replication.Controls
