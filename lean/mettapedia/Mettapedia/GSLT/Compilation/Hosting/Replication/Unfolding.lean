module

public import Mettapedia.GSLT.Compilation.Hosting.Replication.Controls

/-!
# Replication by unfolding: the separating placement

π with replication placed on the store of `Ledger`, with replication expanded by a rule instead of read: **unfolding**
(`unfold`) takes a replicated atom `!x(y).R` and makes `x(y).R` and `!x(y).R`. Communication, splitting, clearing and
issuing are as before (`UnfoldRule`), and so is the transport (`unfoldTransport`).

* **Two clients conflict on the replicated occurrence** (`takes_server`): at the store of `!a(y).0 | āa | āa`, every
  admitted firing takes the one replicated occurrence. So no two firings there are independent, in any transport
  (`two_unfoldings_conflict`); no two source steps are completed there in either order (`no_either_order`); no
  interchange is preserved there (`no_interchange`). Where replication is read, the two replicated communications at
  the same store are independent and complete two reductions (`two_clients_interchange`).
* **The conflict lasts the whole run** (`reachable_unfoldings_conflict`): every state reached from that store holds
  at most one copy of `!a(y).0` (`clientsState_reachable`), so no two unfoldings are independent anywhere in its
  runs. Serving the clients takes unfoldings that follow one another through the replicated occurrence.
* **Unfolding diverges** (`diverges`): the store of `!a(y).0` has an infinite run of unfoldings, though `!a(y).0` has
  no step. Where replication is read, that store has no firing (`read_server_inert`).
* **So no weak correspondence hosts a replicated input here** (`not_hosted`): a weak correspondence relates no stuck
  source state to a state of an infinite run (`not_related_of_diverging`), since its silent steps lower a potential.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Replication.Unfolding

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Transport)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir rule freshCopy absent_of_freshCopy stateOf)
open Mettapedia.GSLT.Compilation.Hosting.Restriction (State hidden PiRule readback key source heat initial)
open Mettapedia.GSLT.Compilation.Hosting.Replication.Controls (server client twoClients serverStore server_names
  server_stuck two_clients_interchange)

/-! ## The placement -/

/-- **Unfolding**: it takes the replicated input `!x(y).R` and makes `x(y).R` and `!x(y).R`. -/
def unfold (x y : Name) (R : Process) : RuleInstance Process :=
  rule [.replicate x y R] [] [.input x y R, .replicate x y R]

/-- **π's rules with unfolding**: the four rules of π with restriction, and unfolding. -/
def UnfoldRule (publicNames : Finset Name) (r : RuleInstance Process) (fresh : List Name) : Prop :=
  PiRule publicNames r fresh ∨ ∃ (x y : Name) (R : Process), r = unfold x y R ∧ fresh = []

/-- **The store with unfolding**: the ledger store over processes, under π's rules with unfolding. -/
abbrev unfoldStore (publicNames : Finset Name) := Ledger.store (hidden publicNames) (UnfoldRule publicNames)

/-- **The store with unfolding as a system**: its admitted firings. -/
abbrev unfoldTarget (publicNames : Finset Name) : GSLT := Ledger.target (hidden publicNames) (UnfoldRule publicNames)

variable {publicNames : Finset Name}

/-- **Every firing with unfolding keeps a state sound.** -/
theorem sound_after_unfolding {σ : State} {f : Fir Process × List Name} (sound : Sound publicNames σ)
    (admitted : (unfoldStore publicNames).Admits (s := σ) f) :
    Sound publicNames ((unfoldStore publicNames).result (s := σ) f admitted) := by
  refine ⟨Ledger.equations_after admitted, Ledger.invariant_after admitted sound.issued, fun n member => ?_⟩
  rcases (Ledger.ledger_after admitted).mp member with old | new
  · exact sound.issuedHidden n old
  · rcases admitted.2.2.2 with (⟨_, _, _, _, _, hfresh⟩ | ⟨_, _, _, hfresh⟩ | ⟨_, hfresh⟩ |
        ⟨_, _, m, notPublic, _, hfresh⟩) | ⟨_, _, _, _, hfresh⟩ <;> rw [hfresh] at new
    · exact absurd new List.not_mem_nil
    · exact absurd new List.not_mem_nil
    · exact absurd new List.not_mem_nil
    · rw [List.mem_singleton] at new
      subst new
      exact notPublic
    · exact absurd new List.not_mem_nil

/-- **The unfolding of a replicated atom**, its copies made at copies `k` and `k + 1`. -/
def unfolding (server : Occ Process) (x y : Name) (R : Process) (k : ℕ) : Fir Process × List Name :=
  (⟨unfold x y R, [], ⟨[server], [], [(.input x y R, k), (.replicate x y R, k + 1)]⟩⟩, [])

/-- **An unfolding is admitted** at a sound state that holds its replicated atom, its copies made at absent copies. -/
theorem unfolding_admits {σ : State} (sound : Sound publicNames σ) {server : Occ Process} {x y : Name} {R : Process}
    {k : ℕ} (isServer : server.1 = .replicate x y R) (serverIn : server ∈ σ.1.present)
    (inputOut : (Process.input x y R, k) ∉ σ.1.present) (copyOut : (Process.replicate x y R, k + 1) ∉ σ.1.present) :
    (unfoldStore publicNames).Admits (s := σ) (unfolding server x y R k) := by
  have issuedOf : ∀ n ∈ (Process.replicate x y R).freeNames, n ∉ publicNames → n ∈ σ.2 := fun n free notPublic =>
    sound.issued (Or.inr ⟨server, serverIn, by rw [isServer]; exact free, notPublic⟩)
  refine Ledger.admits_of (hidden := hidden publicNames) (Rules := UnfoldRule publicNames) (r := unfold x y R)
    (sel := ⟨[server], [], [(.input x y R, k), (.replicate x y R, k + 1)]⟩) (List.nodup_singleton _)
    (by simp) (by simp [unfold, rule, isServer]) rfl rfl ?_ sound.trivialEquations rfl rfl
    ⟨⟨List.nodup_nil, by simp, ?_⟩, rfl, Or.inr ⟨x, y, R, rfl, rfl⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro o member
      rw [List.mem_singleton.mp (List.mem_toFinset.mp member)]
      exact serverIn
    · intro o member
      exact absurd (List.mem_toFinset.mp member) List.not_mem_nil
    · rw [Finset.disjoint_left]
      intro o _ inRead
      exact absurd (List.mem_toFinset.mp inRead) List.not_mem_nil
    · rw [Finset.disjoint_left]
      intro o member
      have inMade := List.mem_toFinset.mp member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inMade
      rcases inMade with rfl | rfl
      · exact inputOut
      · exact copyOut
    · simp [Selection.commit]
  · intro n member
    rcases mem_firingNames.mp member with ⟨S, inTake, free, notPublic⟩ | ⟨S, inRead, -⟩ | ⟨e, inTell, -⟩ |
      ⟨S, inProduce, free, notPublic⟩
    · simp only [unfold, rule, List.mem_singleton] at inTake
      subst inTake
      exact Set.mem_union_left _ (issuedOf n free notPublic)
    · simp [unfold, rule] at inRead
    · simp [unfold, rule] at inTell
    · simp only [unfold, rule, List.mem_cons, List.not_mem_nil, or_false] at inProduce
      rcases inProduce with rfl | rfl
      · exact Set.mem_union_left _ (issuedOf n (by simpa [Process.freeNames] using free) notPublic)
      · exact Set.mem_union_left _ (issuedOf n free notPublic)

/-- **A sound state holding a replicated atom unfolds it**, to a sound state holding a copy of that atom. -/
theorem unfold_steps {σ : State} (sound : Sound publicNames σ) {o : Occ Process} {x y : Name} {R : Process}
    (isServer : o.1 = .replicate x y R) (present : o ∈ σ.1.present) :
    ∃ σ', (unfoldTarget publicNames).Step σ σ' ∧ Sound publicNames σ' ∧
      ∃ o' ∈ σ'.1.present, o'.1 = .replicate x y R := by
  have admitted := unfolding_admits (publicNames := publicNames) (k := freshCopy σ) sound isServer present
    (absent_of_freshCopy le_rfl) (absent_of_freshCopy (Nat.le_succ _))
  refine ⟨_, ⟨_, admitted, rfl⟩, sound_after_unfolding sound admitted, (.replicate x y R, freshCopy σ + 1), ?_, rfl⟩
  exact (Ledger.mem_present_after admitted).mpr (.inr (by simp [unfolding]))

/-! ## The transport of the store with unfolding -/

/-- **The transport of the store with unfolding**: the ledger store's, as for the store that reads. -/
abbrev unfoldTransport (publicNames : Finset Name) : Transport (unfoldStore publicNames) :=
  Ledger.transport (hidden publicNames) (UnfoldRule publicNames)

/-! ## Two clients conflict on the replicated occurrence -/

variable {a y : Name}

theorem mem_twoClients {o : Occ Process} :
    o ∈ (twoClients a y).1.present ↔ o = (server a y, 0) ∨ o = (client a, 1) ∨ o = (client a, 2) := by
  simp [stateOf]

/-- A rule's taken atom is the atom of a taken occurrence, present before the firing. -/
theorem taken_atom {σ : State} {f : Fir Process × List Name} (admitted : (unfoldStore publicNames).Admits (s := σ) f)
    {S : Process} (inTake : S ∈ f.1.rule.take) : ∃ o ∈ f.1.selection.taken, o ∈ σ.1.present ∧ o.1 = S := by
  rw [← Ledger.taken_labels admitted] at inTake
  obtain ⟨o, inTaken, isS⟩ := List.mem_map.mp inTake
  exact ⟨o, inTaken, Ledger.taken_present admitted inTaken, isS⟩

/-- **At the store of `!a(y).0 | āa | āa`, every firing with unfolding takes the replicated occurrence**: the store
holds no input, parallel composition, inaction or restriction, so the only rule that applies is unfolding, and the
only replicated atom is `!a(y).0`. -/
theorem takes_server {f : Fir Process × List Name}
    (admitted : (unfoldStore publicNames).Admits (s := twoClients a y) f) : (server a y, 0) ∈ f.1.selection.taken := by
  have guestOf : ∀ {S : Process} {o : Occ Process}, o ∈ (twoClients a y).1.present → o.1 = S →
      S = server a y ∨ S = client a := by
    intro S o present same
    rcases mem_twoClients.mp present with rfl | rfl | rfl
    · exact .inl same.symm
    · exact .inr same.symm
    · exact .inr same.symm
  rcases admitted.2.2.2 with (⟨x, y', z, R, hrule, -⟩ | ⟨P, Q, hrule, -⟩ | ⟨hrule, -⟩ | ⟨x, P, n, -, hrule, -⟩) |
      ⟨x, y', R, hrule, -⟩
  · obtain ⟨o, -, present, same⟩ := taken_atom admitted (S := .input x y' R) (by rw [hrule]; simp [rule])
    rcases guestOf present same with h | h <;> simp [server, client] at h
  · obtain ⟨o, -, present, same⟩ := taken_atom admitted (S := .par P Q) (by rw [hrule]; simp [rule])
    rcases guestOf present same with h | h <;> simp [server, client] at h
  · obtain ⟨o, -, present, same⟩ := taken_atom admitted (S := .nil) (by rw [hrule]; simp [rule])
    rcases guestOf present same with h | h <;> simp [server, client] at h
  · obtain ⟨o, -, present, same⟩ := taken_atom admitted (S := .nu x P) (by rw [hrule]; simp [rule])
    rcases guestOf present same with h | h <;> simp [server, client] at h
  · obtain ⟨o, inTaken, present, same⟩ := taken_atom admitted (S := .replicate x y' R)
      (by rw [hrule]; simp [unfold, rule])
    rcases mem_twoClients.mp present with rfl | rfl | rfl
    · exact inTaken
    · simp [client] at same
    · simp [client] at same

/-- **Two unfoldings at the store of `!a(y).0 | āa | āa` are admitted and independent in no transport**: they take
the same replicated occurrence. -/
theorem two_unfoldings_conflict (aPublic : a ∈ publicNames) (T : Transport (unfoldStore publicNames)) :
    (unfoldStore publicNames).Admits (s := twoClients a y) (unfolding (server a y, 0) a y .nil 3) ∧
      (unfoldStore publicNames).Admits (s := twoClients a y) (unfolding (server a y, 0) a y .nil 5) ∧
      ¬ T.Independent (twoClients a y) (unfolding (server a y, 0) a y .nil 3)
        (unfolding (server a y, 0) a y .nil 5) := by
  have sound := Controls.twoClients_sound (publicNames := publicNames) (y := y) aPublic
  refine ⟨?_, ?_, not_independent_of_common_take (unfoldStore publicNames) T (o := (server a y, 0))
    (List.mem_singleton_self _) (List.mem_singleton_self _)⟩ <;>
    exact unfolding_admits sound rfl (by simp [stateOf]) (by simp [stateOf, client]) (by simp [stateOf, client])

/-- **No interchange is preserved at the store of `!a(y).0 | āa | āa`**, for any relation, any two source states and
any transport: every firing there takes the replicated occurrence. -/
theorem no_interchange {S : Type*} (related : S → State → Prop) (T : Transport (unfoldStore publicNames))
    (first second : S) :
    ¬ PreservesInterchange (unfoldStore publicNames) related T first second (twoClients a y) :=
  not_preservesInterchange_of_common_take (unfoldStore publicNames) related T (o := (server a y, 0))
    (fun _ admitted _ => takes_server admitted) (fun _ admitted _ => takes_server admitted)

/-- **No two source steps are completed in either order at the store of `!a(y).0 | āa | āa`.** -/
theorem no_either_order {S : Type*} (related : S → State → Prop) (first second : S) :
    ¬ CompletesInEitherOrder (unfoldStore publicNames) related first second (twoClients a y) :=
  not_completesInEitherOrder_of_common_take (unfoldStore publicNames) related (o := (server a y, 0))
    (fun _ admitted _ => takes_server admitted) (fun _ admitted _ => takes_server admitted)

/-- **The separation at two clients.** At the store of `!a(y).0 | āa | āa`, reading the replicated atom preserves the
interchange of two source steps; unfolding it preserves the interchange of none. -/
theorem separation_two_clients (aPublic : a ∈ publicNames) (T : Transport (unfoldStore publicNames)) :
    (∃ b b', source.Step (key (readback [] [(server a y, 0), (client a, 1), (client a, 2)])) b ∧
      source.Step (key (readback [] [(server a y, 0), (client a, 1), (client a, 2)])) b' ∧
      PreservesInterchange (store publicNames) (Related publicNames) (storeTransport publicNames) b b'
        (twoClients a y)) ∧
      ∀ b b', ¬ PreservesInterchange (unfoldStore publicNames) (Related publicNames) T b b' (twoClients a y) :=
  ⟨two_clients_interchange aPublic, fun b b' => no_interchange (Related publicNames) T b b'⟩

/-! ## Unfoldings are never independent in the runs of two clients -/

/-- The atoms of the runs of `!a(y).0 | āa | āa` with unfolding: the replicated input, the client, the unfolded
input and inaction. -/
def Guest (a y : Name) (S : Process) : Prop :=
  S = server a y ∨ S = client a ∨ S = .input a y .nil ∨ S = .nil

/-- **A state of the runs of `!a(y).0 | āa | āa` with unfolding**: its atoms are guests, and it holds at most one copy
of `!a(y).0`. -/
structure ClientsState (a y : Name) (σ : State) : Prop where
  guests : ∀ o ∈ σ.1.present, Guest a y o.1
  oneServer : ∀ o ∈ σ.1.present, ∀ o' ∈ σ.1.present, o.1 = server a y → o'.1 = server a y → o = o'

theorem clientsState_twoClients : ClientsState a y (twoClients a y) := by
  refine ⟨fun o present => ?_, fun o present o' present' isServer isServer' => ?_⟩
  · rcases mem_twoClients.mp present with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
  · rcases mem_twoClients.mp present with rfl | rfl | rfl <;>
      rcases mem_twoClients.mp present' with rfl | rfl | rfl <;> simp_all [server, client]

/-- A made occurrence's atom is produced by the rule. -/
theorem made_atom {σ : State} {f : Fir Process × List Name} (admitted : (unfoldStore publicNames).Admits (s := σ) f)
    {o : Occ Process} (member : o ∈ f.1.selection.made) : o.1 ∈ f.1.rule.produce := by
  rw [← (Ledger.valid_of admitted).outputs]
  exact List.mem_map_of_mem member

/-- **Every firing with unfolding keeps a state of the runs of two clients one**: a communication takes the unfolded
input and makes `0`; clearing makes nothing; unfolding takes the one replicated occurrence and makes one; no
parallel composition or restriction is there to split or issue. -/
theorem clientsState_after {σ : State} {f : Fir Process × List Name} (state : ClientsState a y σ)
    (admitted : (unfoldStore publicNames).Admits (s := σ) f) :
    ClientsState a y ((unfoldStore publicNames).result (s := σ) f admitted) := by
  have takenGuest : ∀ {S : Process}, S ∈ f.1.rule.take → Guest a y S := fun inTake => by
    obtain ⟨o, -, present, rfl⟩ := taken_atom admitted inTake
    exact state.guests o present
  -- a firing that makes no copy of `!a(y).0` keeps at most one, and makes guests when it makes `0` or nothing
  have keeps : (∀ o ∈ f.1.selection.made, o.1 = .nil) →
      ClientsState a y ((unfoldStore publicNames).result (s := σ) f admitted) := fun madeNil => by
    refine ⟨fun o member => ?_, fun o member o' member' isServer isServer' => ?_⟩
    · rcases (Ledger.mem_present_after admitted).mp member with ⟨present, -⟩ | made
      · exact state.guests o present
      · exact .inr (.inr (.inr (madeNil o made)))
    · rcases (Ledger.mem_present_after admitted).mp member with ⟨present, -⟩ | made
      · rcases (Ledger.mem_present_after admitted).mp member' with ⟨present', -⟩ | made'
        · exact state.oneServer o present o' present' isServer isServer'
        · rw [madeNil o' made'] at isServer'
          simp [server] at isServer'
      · rw [madeNil o made] at isServer
        simp [server] at isServer
  rcases admitted.2.2.2 with (⟨x, y', z, R, hrule, -⟩ | ⟨P, Q, hrule, -⟩ | ⟨hrule, -⟩ | ⟨x, P, n, -, hrule, -⟩) |
      ⟨x, y', R, hrule, -⟩
  · -- communication: the input is `a(y).0`, the continuation `0`
    have guest := takenGuest (S := .input x y' R) (by rw [hrule]; simp [rule])
    simp only [Guest, server, client, reduceCtorEq, Process.input.injEq, false_or, or_false] at guest
    obtain ⟨-, -, rfl⟩ := guest
    refine keeps fun o made => ?_
    have produced := made_atom admitted made
    rw [hrule] at produced
    simpa [rule] using produced
  · have guest := takenGuest (S := .par P Q) (by rw [hrule]; simp [rule])
    simp [Guest, server, client] at guest
  · refine keeps fun o made => ?_
    have produced := made_atom admitted made
    rw [hrule] at produced
    simp [rule] at produced
  · have guest := takenGuest (S := .nu x P) (by rw [hrule]; simp [rule])
    simp [Guest, server, client] at guest
  · -- unfolding: it takes the one copy of `!a(y).0` and makes `a(y).0` and one copy
    obtain ⟨taken, inTaken, takenPresent, isTaken⟩ := taken_atom admitted (S := .replicate x y' R)
      (by rw [hrule]; simp [unfold, rule])
    have guest := state.guests taken takenPresent
    rw [isTaken] at guest
    simp only [Guest, server, client, reduceCtorEq, Process.replicate.injEq, or_false] at guest
    obtain ⟨hx, hy, hR⟩ := guest
    rw [hx, hy, hR] at hrule isTaken
    have outputs := (Ledger.valid_of admitted).outputs
    rw [hrule] at outputs
    simp only [unfold, rule] at outputs
    obtain ⟨m₁, rest, madeEq, isInput, restMap⟩ := List.map_eq_cons_iff.mp outputs
    obtain ⟨m₂, rest', restEq, isCopy, restMap'⟩ := List.map_eq_cons_iff.mp restMap
    have noMore : rest' = [] := List.map_eq_nil_iff.mp restMap'
    have madeIs : ∀ {o : Occ Process}, o ∈ f.1.selection.made ↔ o = m₁ ∨ o = m₂ := fun {o} => by
      rw [madeEq, restEq, noMore]
      simp
    have oldNotServer : ∀ o ∈ σ.1.present, o ∉ f.1.selection.taken → o.1 ≠ server a y := fun o present notTaken same =>
      notTaken (state.oneServer taken takenPresent o present isTaken same ▸ inTaken)
    refine ⟨fun o member => ?_, fun o member o' member' isServer isServer' => ?_⟩
    · rcases (Ledger.mem_present_after admitted).mp member with ⟨present, -⟩ | made
      · exact state.guests o present
      · rcases madeIs.mp made with rfl | rfl
        · exact .inr (.inr (.inl isInput))
        · exact .inl isCopy
    · have onlyCopy : ∀ {o : Occ Process}, o ∈ ((unfoldStore publicNames).result (s := σ) f admitted).1.present →
          o.1 = server a y → o = m₂ := fun {o} member isServer => by
        rcases (Ledger.mem_present_after admitted).mp member with ⟨present, notTaken⟩ | made
        · exact absurd isServer (oldNotServer o present notTaken)
        · rcases madeIs.mp made with rfl | rfl
          · rw [isInput] at isServer
            simp [server] at isServer
          · rfl
      exact (onlyCopy member isServer).trans (onlyCopy member' isServer').symm

/-- **Every state of the runs of `!a(y).0 | āa | āa` with unfolding holds at most one copy of `!a(y).0`.** -/
theorem clientsState_reachable {σ : State}
    (reach : Relation.ReflTransGen (unfoldTarget publicNames).Step (twoClients a y) σ) : ClientsState a y σ := by
  induction reach with
  | refl => exact clientsState_twoClients
  | tail _ step state =>
      obtain ⟨f, admitted, rfl⟩ := step
      exact clientsState_after state admitted

/-- **In every run of `!a(y).0 | āa | āa` with unfolding, no two unfoldings are independent**: at every state of the
runs, two admitted unfoldings take the one copy of `!a(y).0`, in every transport. The clients are served by unfoldings
that follow one another through the replicated occurrence; where replication is read, two replicated communications
that read it are independent (`replications_independent`). -/
theorem reachable_unfoldings_conflict {σ : State}
    (reach : Relation.ReflTransGen (unfoldTarget publicNames).Step (twoClients a y) σ)
    (T : Transport (unfoldStore publicNames)) {f g : Fir Process × List Name}
    (admittedF : (unfoldStore publicNames).Admits (s := σ) f) (admittedG : (unfoldStore publicNames).Admits (s := σ) g)
    {x₁ y₁ x₂ y₂ : Name} {R₁ R₂ : Process} (unfoldsF : f.1.rule = unfold x₁ y₁ R₁)
    (unfoldsG : g.1.rule = unfold x₂ y₂ R₂) : ¬ T.Independent σ f g := by
  have state := clientsState_reachable reach
  have serverTaken : ∀ {h : Fir Process × List Name} {x' y'' : Name} {R' : Process},
      (unfoldStore publicNames).Admits (s := σ) h → h.1.rule = unfold x' y'' R' →
        ∃ o ∈ h.1.selection.taken, o ∈ σ.1.present ∧ o.1 = server a y := fun {h x' y'' R'} admitted unfolds => by
    obtain ⟨o, inTaken, present, isCopy⟩ := taken_atom admitted (S := .replicate x' y'' R')
      (by rw [unfolds]; simp [unfold, rule])
    have guest := state.guests o present
    rw [isCopy] at guest
    simp only [Guest, server, client, reduceCtorEq, or_false] at guest
    exact ⟨o, inTaken, present, by rw [isCopy, guest]; rfl⟩
  obtain ⟨o₁, inF, present₁, isServer₁⟩ := serverTaken admittedF unfoldsF
  obtain ⟨o₂, inG, present₂, isServer₂⟩ := serverTaken admittedG unfoldsG
  rw [← state.oneServer o₁ present₁ o₂ present₂ isServer₁ isServer₂] at inG
  exact not_independent_of_common_take (unfoldStore publicNames) T inF inG

/-! ## Unfolding diverges -/

/-- **A weak correspondence relates no stuck source state to a state of an infinite run**: from every state where
`Holding` holds, the target steps to one where it holds again. Each step from a state related to a stuck source state
is silent and lowers the potential, which cannot go on forever. -/
theorem not_related_of_diverging {S T : GSLT} (W : WeakCorrespondence S T) {s : S.Term}
    (stuck : ∀ b, ¬ S.Step s b) (Holding : T.Term → Prop)
    (next : ∀ t, Holding t → ∃ t', T.Step t t' ∧ Holding t') : ∀ t, Holding t → ¬ W.related s t := by
  suffices bounded : ∀ n t, W.potential s t < n → Holding t → ¬ W.related s t from
    fun t => bounded _ t (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun t below => absurd below (Nat.not_lt_zero _)
  | succ n inner =>
      intro t below holding related
      obtain ⟨t', step, holding'⟩ := next t holding
      rcases W.readStep related step with ⟨related', lower⟩ | ⟨b, stepped, -⟩
      · exact inner t' (by omega) holding' related'
      · exact stuck b stepped

/-- A sound state that holds a copy of `!a(y).0`. -/
abbrev HoldsServer (publicNames : Finset Name) (a y : Name) (σ : State) : Prop :=
  Sound publicNames σ ∧ ∃ o ∈ σ.1.present, o.1 = server a y

/-- A sound state that holds a copy of `!a(y).0` unfolds it, to another. -/
theorem holdsServer_steps {σ : State} (holding : HoldsServer publicNames a y σ) :
    ∃ σ', (unfoldTarget publicNames).Step σ σ' ∧ HoldsServer publicNames a y σ' := by
  obtain ⟨sound, o, present, isServer⟩ := holding
  obtain ⟨σ', step, sound', o', present', isServer'⟩ := unfold_steps sound isServer present
  exact ⟨σ', step, sound', o', present', isServer'⟩

theorem initial_holdsServer (aPublic : a ∈ publicNames) : HoldsServer publicNames a y (initial (server a y)) :=
  ⟨(initial_related (publicNames := publicNames) (P := server a y) fun k free => by
    rw [Finset.mem_singleton.mp (server_names free)]
    exact aPublic).sound, (server a y, 0), by simp [initial], rfl⟩

/-- **Unfolding diverges**: the store of `!a(y).0` has an infinite run, though `!a(y).0` has no step. -/
theorem diverges (aPublic : a ∈ publicNames) :
    (∀ b, ¬ source.Step (key (server a y)) b) ∧
      ∃ run : ℕ → State, run 0 = initial (server a y) ∧ ∀ i, (unfoldTarget publicNames).Step (run i) (run (i + 1)) := by
  refine ⟨server_stuck aPublic, ?_⟩
  have next : ∀ σ : {σ // HoldsServer publicNames a y σ}, ∃ σ' : {σ // HoldsServer publicNames a y σ},
      (unfoldTarget publicNames).Step σ.1 σ'.1 := fun σ => by
    obtain ⟨σ', step, holding'⟩ := holdsServer_steps σ.2
    exact ⟨⟨σ', holding'⟩, step⟩
  choose step stepped using next
  refine ⟨fun i => (Nat.rec (motive := fun _ => {σ // HoldsServer publicNames a y σ})
    ⟨initial (server a y), initial_holdsServer aPublic⟩ (fun _ σ => step σ) i).1, rfl, fun i => stepped _⟩

/-- **Where replication is read, the store of `!a(y).0` has no firing.** -/
theorem read_server_inert : ∀ σ', ¬ (target publicNames).Step (serverStore a y) σ' :=
  no_step_of_apart (fun o member => by
      simp only [stateOf, List.mem_toFinset, List.mem_singleton] at member
      rw [member]
      rfl)
    (fun i iIn o oIn x y' z R isGuard isOutput => by
      simp only [stateOf, List.mem_toFinset, List.mem_singleton] at oIn
      rw [oIn] at isOutput
      simp [server] at isOutput)

/-- **No weak correspondence hosts a replicated input with unfolding**: none relates `!a(y).0` to a sound state that
holds a copy of it, its initial state included. -/
theorem not_hosted (aPublic : a ∈ publicNames) (W : WeakCorrespondence source (unfoldTarget publicNames))
    {σ : State} (holding : HoldsServer publicNames a y σ) : ¬ W.related (key (server a y)) σ :=
  not_related_of_diverging W (server_stuck aPublic) (HoldsServer publicNames a y)
    (fun _ holding => holdsServer_steps holding) σ holding

theorem not_hosted_initial (aPublic : a ∈ publicNames) (W : WeakCorrespondence source (unfoldTarget publicNames)) :
    ¬ W.related (key (server a y)) (initial (server a y)) :=
  not_hosted aPublic W (initial_holdsServer aPublic)

/-! ## Inhabitants -/

/-- The separation at concrete names, in the transport of the store with unfolding: the two unfoldings at the store
of two clients are admitted and not independent. -/
theorem unfoldings_conflict_at_names :
    (unfoldStore {"a"}).Admits (s := twoClients "a" "y") (unfolding (server "a" "y", 0) "a" "y" .nil 3) ∧
      (unfoldStore {"a"}).Admits (s := twoClients "a" "y") (unfolding (server "a" "y", 0) "a" "y" .nil 5) ∧
      ¬ (unfoldTransport {"a"}).Independent (twoClients "a" "y") (unfolding (server "a" "y", 0) "a" "y" .nil 3)
        (unfolding (server "a" "y", 0) "a" "y" .nil 5) :=
  two_unfoldings_conflict (Finset.mem_singleton_self _) (unfoldTransport {"a"})

theorem separation_at_names (T : Transport (unfoldStore {"a"})) :
    (∀ σ', ¬ (target {"a"}).Step (serverStore "a" "y") σ') ∧
      (∃ run : ℕ → State, run 0 = initial (server "a" "y") ∧
        ∀ i, (unfoldTarget {"a"}).Step (run i) (run (i + 1))) ∧
      (∀ W : WeakCorrespondence source (unfoldTarget {"a"}),
        ¬ W.related (key (server "a" "y")) (initial (server "a" "y"))) ∧
      (∃ b b', source.Step (key (readback [] [(server "a" "y", 0), (client "a", 1), (client "a", 2)])) b ∧
        source.Step (key (readback [] [(server "a" "y", 0), (client "a", 1), (client "a", 2)])) b' ∧
        PreservesInterchange (store {"a"}) (Related {"a"}) (storeTransport {"a"}) b b' (twoClients "a" "y")) ∧
      ∀ b b', ¬ PreservesInterchange (unfoldStore {"a"}) (Related {"a"}) T b b' (twoClients "a" "y") :=
  ⟨read_server_inert, (diverges (Finset.mem_singleton_self _)).2,
    fun W => not_hosted_initial (Finset.mem_singleton_self _) W,
    (separation_two_clients (Finset.mem_singleton_self _) T).1,
    (separation_two_clients (Finset.mem_singleton_self _) T).2⟩

#print axioms sound_after_unfolding
#print axioms unfolding_admits
#print axioms unfold_steps
#print axioms takes_server
#print axioms two_unfoldings_conflict
#print axioms no_interchange
#print axioms no_either_order
#print axioms separation_two_clients
#print axioms clientsState_after
#print axioms clientsState_reachable
#print axioms reachable_unfoldings_conflict
#print axioms not_related_of_diverging
#print axioms diverges
#print axioms read_server_inert
#print axioms not_hosted
#print axioms not_hosted_initial
#print axioms unfoldings_conflict_at_names
#print axioms separation_at_names

end Mettapedia.GSLT.Compilation.Hosting.Replication.Unfolding
