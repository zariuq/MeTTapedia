module

public import Mettapedia.GSLT.Coordination.CrashConsensusImpossibility
public import Mettapedia.GSLT.Coordination.InteractionLaws.Accounts

/-!
# Taking in several places is as hard as agreeing

Several machines, each of which knows at first only its own atom, and a transform that takes an atom at each of some of
them, all in one step or not at all. Each of these atoms is also wanted at home, by a transform of that machine alone.
What does a network need to do this?

`Realizes` says what is asked of it:

* **atomic**: what the machines report together is what one run of the store has done, in which the joint transform takes
  all its atoms or none;
* **each home goes on**: every machine learns in the end what has become of its atom, also if one other machine has
  crashed. The atom is wanted at home, so there is no reason to wait for ever;
* **the joint transform is not dead**: in some run it fires.

**Whoever does all three over two places or more has solved consensus** (`Realizes.consensus`): the machines agree whether
the joint transform took the atoms. So the question is what it takes to agree, and that depends on the network.

## Without clocks, coins or copies

If the protocol is deterministic, no delay is bounded, and one machine may crash at any moment, there is no consensus, so
there is no such protocol (`not_realizable`), whatever messages are sent and whoever helps. In this model a joint
transform can be had exactly if everything it takes is in one place, where one machine alone decides (`realizable_iff`).

Each of the three demands is needed. Without the first everyone may claim what they like (`Controls.everyone_claims`).
Without the third each machine uses its atom at home, and the joint transform is dead (`Controls.everyone_alone`). And if
nobody crashes, two machines that ask each other do it (`Controls.ask_without_crash`); it is when one of them is gone that
the other one waits for ever (`Controls.ask_waits_for_ever`).

## With an agreement

This is no reason to keep the atoms on one machine. If the names of the places are known to a group that votes on one
log, a joint transform is one entry of the log. Then any majority goes on without the others (`OwnerFailover`, and
`NamedTakes` for three voters and two places), under the usual assumption that from some time on one candidate leads and a
quorum hears it (`OwnerFailoverLiveness`). And from consensus and registers every store has an implementation in which
nobody waits for anybody (`ConsensusNumbers.Universal.consensus_universal`).

So the place of an atom is not a machine but **a decision**: whoever may take the atom, asks there. A transform couples
the decisions about everything it takes: a vote about each atom alone is not enough, since the votes have to come out
alike (`told_alike`). Nor is it enough that the voters overlap, if they keep a record for each transform
(`NamedTakes.Three.separate_records`). What a transform makes needs no such decision and can go anywhere, as a message
(`HomeLocation.run_refines`).

An `await` is itself taken by its firing, and whoever cancels it takes it too. So it belongs to the same decision as the
atoms that it takes.

## Literature

The proof is a reduction to M. J. Fischer, N. A. Lynch and M. S. Paterson, *Impossibility of distributed consensus with
one faulty process*, Journal of the ACM 32, 1985. The shape, a joint step between two steps that each want one of its
things, is the pure M of R. van Glabbeek, U. Goltz and J.-W. Schicke-Uffmann, *On characterising distributability*,
Logical Methods in Computer Science 9(3:17), 2013. There nobody crashes, and it is the concurrency that has to be kept: a
plain structural conflict net that can reach a pure M is not distributable up to step failures equivalence (Theorem 5.6),
and a finitary one that can't is distributable, up to a finer equivalence (Theorem 7.1). C. Fournet and G. Gonthier, *The reflexive CHAM and the join-calculus*, POPL 1996, give each
channel one home for this reason.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.JointTakes

open Mettapedia.GSLT.Coordination.CrashConsensusImpossibility
open Mettapedia.GSLT.Coordination.InteractionLaws (Interaction)
open Mettapedia.GSLT.Coordination.InteractionLaws.Interaction (ofRules)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v

variable {n : ℕ}

/-! ## The store -/

/-- At each home there is an atom. What comes of it is made there: by the joint transform, or by the home's own. -/
inductive Thing (n : ℕ) where
  | atom (home : Fin n)
  | joint (home : Fin n)
  | own (home : Fin n)
  deriving DecidableEq

/-- **The transforms**: the joint one takes the atoms of all these homes and tells each of them. Beside it, each home
has a transform of its own that takes the atom there. -/
inductive Transforms (homes : Finset (Fin n)) : Rule (Thing n) → Prop
  | joint : Transforms homes ⟨homes.val.map .atom, 0, homes.val.map .joint, fun _ => false⟩
  | own (home : Fin n) : Transforms homes ⟨{.atom home}, 0, {.own home}, fun _ => false⟩

/-- The store at the start: some homes have their atom. -/
def store (has : Fin n → Bool) : Multiset (Thing n) := (Finset.univ.filter fun home => has home = true).val.map .atom

variable {homes : Finset (Fin n)}

theorem count_atom_store (has : Fin n → Bool) (home : Fin n) :
    (store has).count (.atom home) = if has home = true then 1 else 0 := by
  rw [store, Multiset.count_map_eq_count' _ _ (fun a b same => by injection same) home,
    Multiset.count_eq_of_nodup (Finset.nodup _)]
  simp

/-- What becomes of the atoms: an atom is still there, or it went into one of the two transforms, and the joint
transform tells all its homes or none. -/
def Accounted (homes : Finset (Fin n)) (has : Fin n → Bool) (N : Multiset (Thing n)) : Prop :=
  (∀ home ∈ homes, N.count (.atom home) + N.count (.joint home) + N.count (.own home) = if has home = true then 1 else 0) ∧
    ∀ home ∈ homes, ∀ other ∈ homes, N.count (.joint home) = N.count (.joint other)

theorem count_map_homes {f : Fin n → Thing n} (injective : Function.Injective f) {home : Fin n} (member : home ∈ homes) :
    (homes.val.map f).count (f home) = 1 := by
  rw [Multiset.count_map_eq_count' _ _ injective home, Multiset.count_eq_one_of_mem homes.nodup member]

theorem Accounted.step {has : Fin n → Bool} {N : Multiset (Thing n)} {ρ : Rule (Thing n)} (before : Accounted homes has N)
    (rule : Transforms homes ρ) (there : ρ.redex ≤ N) : Accounted homes has (ρ.result N) := by
  obtain ⟨sum, same⟩ := before
  have counts : ∀ y, ρ.take.count y ≤ N.count y := fun y =>
    (Multiset.count_le_of_le y ρ.take_le_redex).trans (Multiset.count_le_of_le y there)
  have after : ∀ y, (ρ.result N).count y = N.count y - ρ.take.count y + ρ.make.count y := fun y => by
    rw [Rule.result, Multiset.count_add, Multiset.count_sub]
  have injAtom : Function.Injective (Thing.atom (n := n)) := fun a b same => by injection same
  have injJoint : Function.Injective (Thing.joint (n := n)) := fun a b same => by injection same
  cases rule with
  | joint =>
      have zero : ∀ {f : Fin n → Thing n} {y : Thing n}, (∀ home, f home ≠ y) → (homes.val.map f).count y = 0 :=
        fun other => Multiset.count_eq_zero.mpr fun member => by
          obtain ⟨home, _, is⟩ := Multiset.mem_map.mp member
          exact other home is
      constructor
      · intro home member
        have enough := counts (.atom home)
        have all := sum home member
        simp only [after] at enough ⊢
        rw [count_map_homes injAtom member] at enough ⊢
        rw [count_map_homes injJoint member, zero (y := .joint home) (by simp), zero (y := .own home) (by simp),
          zero (y := .atom home) (by simp), zero (y := .own home) (by simp), ← all]
        omega
      · intro home member other member'
        simp only [after]
        rw [count_map_homes injJoint member, count_map_homes injJoint member', zero (y := .joint home) (by simp),
          zero (y := .joint other) (by simp), same home member other member']
  | own at' =>
      constructor
      · intro home member
        have enough := counts (.atom home)
        have all := sum home member
        simp only [after] at enough ⊢
        by_cases here : home = at'
        · subst here
          simp only [Multiset.count_singleton_self, Multiset.count_singleton, reduceCtorEq, ite_false] at enough ⊢
          omega
        · simp only [Multiset.count_singleton, Thing.atom.injEq, Thing.own.injEq, here, reduceCtorEq, ite_false] at enough ⊢
          omega
      · intro home member other member'
        simp only [after, Multiset.count_singleton, reduceCtorEq, ite_false]
        rw [same home member other member']

theorem accounts {has : Fin n → Bool} {steps : List (Rule (Thing n))} {N : Multiset (Thing n)}
    (run : (ofRules (Transforms homes)).Run (store has) steps N) : Accounted homes has N := by
  have key : ∀ {L N : Multiset (Thing n)} {steps}, (ofRules (Transforms homes)).Run L steps N →
      Accounted homes has L → Accounted homes has N := by
    intro L N steps run
    induction run with
    | nil _ => exact id
    | cons step _ ih =>
        obtain ⟨rule, ⟨there, _⟩, rfl⟩ := step
        exact fun before => ih (before.step rule there)
  refine key run ⟨fun home _ => ?_, fun home _ other _ => ?_⟩
  · rw [count_atom_store]
    simp [store]
  · simp [store]

/-! ## What is asked of a network -/

variable {S : Type u} {M : Type v} [DecidableEq M]

/-- What a machine says of its atom, in the store `N` at the end of a run: it went into the joint transform (`true`), or
it was used at home or was never there (`false`). -/
def Told (has : Fin n → Bool) (N : Multiset (Thing n)) (home : Fin n) : Bool → Prop
  | true => .joint home ∈ N
  | false => .own home ∈ N ∨ has home = false

/-- **What the places say has to come out alike**: in one run of the store the joint transform took the atom of each home
or of none. So a vote about each atom alone is not enough, because two such votes can come out differently. -/
theorem told_alike {has : Fin n → Bool} {steps : List (Rule (Thing n))} {N : Multiset (Thing n)}
    (run : (ofRules (Transforms homes)).Run (store has) steps N) {a b : Fin n} (memberA : a ∈ homes) (memberB : b ∈ homes)
    {first second : Bool} (toldA : Told has N a first) (toldB : Told has N b second) : first = second := by
  obtain ⟨sum, same⟩ := accounts run
  have never : ∀ {a b}, a ∈ homes → b ∈ homes → Told has N a true → Told has N b false → False := by
    intro a b memberA memberB wentIn stayed
    have one : 1 ≤ N.count (.joint a) := Multiset.one_le_count_iff_mem.mpr wentIn
    rw [same a memberA b memberB] at one
    have all := sum b memberB
    rcases stayed with own | absent
    · have : 1 ≤ N.count (.own b) := Multiset.one_le_count_iff_mem.mpr own
      split_ifs at all <;> omega
    · rw [absent] at all
      simp only [Bool.false_eq_true, ite_false] at all
      omega
  cases first <;> cases second
  · rfl
  · exact (never memberB memberA toldB toldA).elim
  · exact (never memberA memberB toldA toldB).elim
  · rfl

section Requirements

variable (P : Protocol n S M) (homes : Finset (Fin n))

/-- **Atomic**: what all machines say is what one run of the store has done. Only the homes of the joint transform say
anything. -/
def Atomic : Prop :=
  ∀ has σ, Runs P (initial P has) σ → ∃ steps N, (ofRules (Transforms homes)).Run (store has) steps N ∧
    ∀ home value, P.output ((run P (initial P has) σ).state home) = some value → home ∈ homes ∧ Told has N home value

/-- **Each home goes on**: it learns what has become of its atom. -/
def GoesOn : Prop :=
  ∀ r : BlockRun n S M, (∃ has, r.start = initial P has) → Valid P r → Fair P r →
    ∀ home ∈ homes, ∃ k value, P.output ((configAt P r k).state home) = some value

/-- **Also if another machine crashes**, at any moment. -/
def GoesOnAlone : Prop :=
  ∀ r : BlockRun n S M, Reachable P r.start → ∀ crashed, Valid P r → FairExcept P crashed r →
    ∀ home ∈ homes, home ≠ crashed → ∃ k value, P.output ((configAt P r k).state home) = some value

/-- **The joint transform isn't dead**: in some run it fires. -/
def Alive : Prop := ∃ has σ home, Runs P (initial P has) σ ∧ P.output ((run P (initial P has) σ).state home) = some true

/-- **A network that performs the joint transform.** The machines may send each other any messages, and machines that
have no part in the transform may help. The output of a machine is what it says of its atom. -/
structure Realizes : Prop where
  atomic : Atomic P homes
  goesOn : GoesOn P homes
  goesOnAlone : GoesOnAlone P homes
  alive : Alive P

end Requirements

/-- **Whoever performs a joint transform over two places has solved consensus**: the machines agree whether it took the
atoms, each answer is possible, and somebody answers also if another machine crashes. -/
theorem Realizes.consensus {P : Protocol n S M} (real : Realizes P homes)
    (two : ∃ home ∈ homes, ∃ other ∈ homes, home ≠ other) : TotallyCorrect P := by
  obtain ⟨home₁, member₁, home₂, member₂, apart⟩ := two
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- what two machines say agrees, since the joint transform tells all or none
    rintro _ ⟨has, σ, runs, rfl⟩ p q first second saidP saidQ
    obtain ⟨steps, N, done, told⟩ := real.atomic has σ runs
    obtain ⟨memberP, toldP⟩ := told p first saidP
    obtain ⟨memberQ, toldQ⟩ := told q second saidQ
    exact told_alike done memberP memberQ toldP toldQ
  · -- both answers are possible
    rintro (_ | _)
    · obtain ⟨r, start, valid, fair⟩ : ∃ r : BlockRun n S M, r.start = initial P (fun _ => false) ∧ Valid P r ∧
          FairExcept P home₂ r :=
        ⟨crashRun (P := P) (Fin.pos home₁) home₂ (initial P fun _ => false), rfl, crashRun_valid _ _ _,
          crashRun_fair _ _ _⟩
      obtain ⟨k, value, said⟩ := real.goesOnAlone r ⟨fun _ => false, [], trivial, start.symm⟩ home₂ valid fair home₁
        member₁ apart
      have runs := runs_prefix valid k
      rw [configAt_prefix, start] at said
      rw [start] at runs
      obtain ⟨steps, N, done, told⟩ := real.atomic _ _ runs
      obtain ⟨_, tells⟩ := told home₁ value said
      cases value
      · exact ⟨_, ⟨_, _, runs, rfl⟩, home₁, said⟩
      · have sum := (accounts done).1 home₁ member₁
        have : 1 ≤ N.count (.joint home₁) := Multiset.one_le_count_iff_mem.mpr tells
        simp only [Bool.false_eq_true, ite_false] at sum
        omega
    · obtain ⟨has, σ, home, runs, said⟩ := real.alive
      exact ⟨_, ⟨has, σ, runs, rfl⟩, home, said⟩
  · intro r start valid fair
    obtain ⟨k, value, said⟩ := real.goesOn r start valid fair home₁ member₁
    exact ⟨k, value, home₁, said⟩
  · intro r reach p valid fair
    by_cases is : home₁ = p
    · obtain ⟨k, said⟩ := real.goesOnAlone r reach p valid fair home₂ member₂ (fun same => apart (is.trans same.symm))
      exact ⟨k, home₂, fun same => apart (is.trans same.symm), said⟩
    · obtain ⟨k, said⟩ := real.goesOnAlone r reach p valid fair home₁ member₁ is
      exact ⟨k, home₁, is, said⟩

/-- **Without clocks, coins or copies nobody performs a joint transform over two places**: no deterministic protocol with
unbounded delays is atomic, lets each home go on when another machine crashes, and lets the joint transform fire. -/
theorem not_realizable (P : Protocol n S M) (two : ∃ home ∈ homes, ∃ other ∈ homes, home ≠ other) :
    ¬ Realizes P homes := fun real => not_totallyCorrect P (real.consensus two)

/-! ## In one place -/

/-- **One machine alone**: it says at once what becomes of its atom, and nobody sends anything. -/
def alone (home : Fin n) : Protocol n (Option Bool) Unit where
  init p has := if p = home then some has else none
  step _ state _ := (state, [])
  output state := state
  output_stable _ _ _ _ said := said

theorem alone_state (home : Fin n) (C : Config n (Option Bool) Unit) (σ : List (Event n Unit)) :
    (run (alone home) C σ).state = C.state := by
  induction σ generalizing C with
  | nil => rfl
  | cons e rest ih =>
      rw [run, ih]
      funext q
      simp [apply_state, result, alone]

/-- **In one place there is no difficulty.** -/
theorem one_home (home : Fin n) : Realizes (alone home) {home} := by
  have speaks : ∀ has σ q, (alone home).output ((run (alone home) (initial (alone home) has) σ).state q) =
      if q = home then some (has q) else none := fun has σ q => by
    rw [alone_state]
    rfl
  have atOnce : ∀ {C}, Reachable (alone home) C → ∃ value, (alone home).output (C.state home) = some value := by
    rintro _ ⟨has, σ, _, rfl⟩
    exact ⟨has home, by rw [speaks]; simp⟩
  refine ⟨fun has σ _ => ?_, ?_, ?_, ⟨fun _ => true, [], home, trivial, by rw [speaks]; simp⟩⟩
  · by_cases there : has home = true
    · have member : Thing.atom home ∈ store has := by
        rw [← Multiset.count_pos, count_atom_store, there]
        simp
      refine ⟨[⟨{.atom home}, 0, {.joint home}, fun _ => false⟩], _,
        .cons ⟨by simpa using Transforms.joint (homes := {home}), ⟨by simpa [Rule.redex] using member, fun _ _ => rfl⟩, rfl⟩
          (.nil _), fun q value said => ?_⟩
      rw [speaks] at said
      split_ifs at said with same
      subst same
      obtain rfl : value = true := by simpa [there] using said.symm
      exact ⟨by simp, by simp [Told, Rule.result]⟩
    · refine ⟨[], _, .nil _, fun q value said => ?_⟩
      rw [speaks] at said
      split_ifs at said with same
      subst same
      have absent : has q = false := by simpa using there
      obtain rfl : value = false := by simpa [absent] using said.symm
      exact ⟨by simp, .inr absent⟩
  · rintro r ⟨has, start⟩ _ _ q member
    obtain rfl := Finset.mem_singleton.mp member
    exact ⟨0, atOnce ⟨has, [], trivial, start.symm⟩⟩
  · intro r reach _ _ _ q member _
    obtain rfl := Finset.mem_singleton.mp member
    exact ⟨0, atOnce reach⟩

/-- **In this model, a transform whose things are wanted at home can be performed, atomically and so that every home goes
on when another crashes, exactly if everything that it takes is in one place.** -/
theorem realizable_iff (homes : Finset (Fin n)) :
    (∃ (S M : Type) (_ : DecidableEq M) (P : Protocol n S M), Realizes P homes) ↔ ∃ home, homes = {home} := by
  constructor
  · rintro ⟨S, M, _, P, real⟩
    obtain ⟨has, σ, home, runs, said⟩ := real.alive
    obtain ⟨_, _, _, told⟩ := real.atomic has σ runs
    refine ⟨home, Finset.eq_singleton_iff_unique_mem.mpr ⟨(told home true said).1, fun other member => ?_⟩⟩
    by_contra apart
    exact not_realizable P ⟨other, member, home, (told home true said).1, apart⟩ real
  · rintro ⟨home, rfl⟩
    exact ⟨_, _, inferInstance, alone home, one_home home⟩

/-! ## Each requirement is needed

Without any one of them there is a protocol that meets the others, for homes in two places. -/

namespace Controls

/-- Each of these homes can use its atom itself. -/
theorem own_run {homes : Finset (Fin n)} : ∀ (l : List (Fin n)) (L : Multiset (Thing n)),
    ((l.map .atom : List (Thing n)) : Multiset (Thing n)) ≤ L →
    ∃ steps N, (ofRules (Transforms homes)).Run L steps N ∧ (∀ home ∈ l, .own home ∈ N) ∧
      ∀ home, .own home ∈ L → .own home ∈ N
  | [], L, _ => ⟨[], L, .nil L, by simp, fun _ there => there⟩
  | home :: l, L, there => by
      set ρ : Rule (Thing n) := ⟨{.atom home}, 0, {.own home}, fun _ => false⟩
      have first : ({.atom home} : Multiset (Thing n)) ≤ L := (Multiset.singleton_le.mpr (by simp)).trans there
      have rest : ((l.map .atom : List (Thing n)) : Multiset (Thing n)) ≤ ρ.result L := by
        refine le_trans ?_ (Multiset.le_add_right _ _)
        refine le_tsub_of_add_le_left ?_
        change ({.atom home} : Multiset (Thing n)) + _ ≤ L
        rw [Multiset.singleton_add, Multiset.cons_coe]
        exact there
      obtain ⟨steps, N, run, owns, keeps⟩ := own_run l _ rest
      refine ⟨ρ :: steps, N, .cons ⟨.own home, ⟨by simpa [ρ, Rule.redex] using first, fun _ _ => rfl⟩, rfl⟩ run, ?_, ?_⟩
      · intro q member
        rcases List.mem_cons.mp member with rfl | later
        · exact keeps q (by simp [ρ, Rule.result])
        · exact owns q later
      · intro q member
        refine keeps q (Multiset.mem_add.mpr (.inl ?_))
        rw [← Multiset.count_pos, Multiset.count_sub]
        simpa [ρ, Multiset.count_singleton, Multiset.count_pos] using member

/-- **All homes together can use what they have.** -/
theorem all_own (homes : Finset (Fin n)) (has : Fin n → Bool) :
    ∃ steps N, (ofRules (Transforms homes)).Run (store has) steps N ∧ ∀ home, Told has N home false := by
  obtain ⟨steps, N, run, owns, _⟩ := own_run (homes := homes) (Finset.univ.filter fun q => has q = true).toList (store has)
    (by rw [store, ← Multiset.map_coe, Finset.coe_toList])
  refine ⟨steps, N, run, fun home => ?_⟩
  by_cases there : has home = true
  · exact .inl (owns home (by simpa using there))
  · exact .inr (by simpa using there)

/-- A protocol whose machines say at once, each for itself, what they say. -/
def atOnce (say : Fin n → Bool → Option Bool) : Protocol n (Option Bool) Unit where
  init := say
  step _ state _ := (state, [])
  output state := state
  output_stable _ _ _ _ said := said

theorem atOnce_says (say : Fin n → Bool → Option Bool) (has : Fin n → Bool) (σ : List (Event n Unit)) (q : Fin n) :
    (atOnce say).output ((run (atOnce say) (initial (atOnce say) has) σ).state q) = say q (has q) := by
  have same : ∀ C : Config n (Option Bool) Unit, (run (atOnce say) C σ).state = C.state := by
    induction σ with
    | nil => exact fun _ => rfl
    | cons e rest ih =>
        intro C
        rw [run, ih]
        funext q
        simp [apply_state, result, atOnce]
  rw [same]
  rfl

theorem atOnce_goesOn {say : Fin n → Bool → Option Bool} {homes : Finset (Fin n)}
    (speaks : ∀ q ∈ homes, ∀ b, ∃ value, say q b = some value) :
    GoesOn (atOnce say) homes ∧ GoesOnAlone (atOnce say) homes := by
  have start : ∀ C, Reachable (atOnce say) C → ∀ q ∈ homes, ∃ value, (atOnce say).output (C.state q) = some value := by
    rintro _ ⟨has, σ, _, rfl⟩ q member
    rw [atOnce_says]
    exact speaks q member _
  exact ⟨fun r ⟨has, begins⟩ _ _ q member => ⟨0, start _ ⟨has, [], trivial, begins.symm⟩ q member⟩,
    fun r reach _ _ _ q member _ => ⟨0, start _ reach q member⟩⟩

/-- **Without a live joint transform**: everyone uses their atom at home, and the joint transform never fires. -/
theorem everyone_alone (homes : Finset (Fin n)) :
    let P := atOnce fun q _ => if q ∈ homes then some false else none
    Atomic P homes ∧ GoesOn P homes ∧ GoesOnAlone P homes := by
  refine ⟨fun has σ _ => ?_, atOnce_goesOn fun q member _ => ⟨false, by simp [member]⟩⟩
  obtain ⟨steps, N, run, told⟩ := all_own homes has
  refine ⟨steps, N, run, fun home value said => ?_⟩
  rw [atOnce_says] at said
  split_ifs at said with member
  obtain rfl : false = value := by simpa using said
  exact ⟨member, told home⟩

/-- **Without atomicity**: everyone who has an atom claims that the joint transform took it. -/
theorem everyone_claims {homes : Finset (Fin n)} {home : Fin n} (member : home ∈ homes) :
    let P := atOnce fun q has => if q ∈ homes then some has else none
    GoesOn P homes ∧ GoesOnAlone P homes ∧ Alive P := by
  obtain ⟨on, alone⟩ := atOnce_goesOn (homes := homes) (say := fun q has => if q ∈ homes then some has else none)
    fun q member b => ⟨b, by simp [member]⟩
  exact ⟨on, alone, fun _ => true, [], home, trivial, by rw [atOnce_says]; simp [member]⟩

/-- The other one of two. -/
def other (q : Fin 2) : Fin 2 := 1 - q

theorem other_other (q : Fin 2) : other (other q) = q := by revert q; decide

/-- **Two machines that ask each other.** Each tells the other whether its atom is there. When both know, the joint
transform has fired if both atoms are there, and otherwise whoever has an atom uses it at home. -/
def ask : Protocol 2 (Bool × Option Bool) Bool where
  init _ has := (has, none)
  step q state message := ((state.1, state.2.or message), [(other q, state.1)])
  output state := state.2.map (state.1 && ·)
  output_stable _ state _ _ said := by
    obtain ⟨mine, _ | theirs⟩ := state
    · simp at said
    · simpa using said

/-- What the machines know and what is on its way is true. -/
structure Truthful (has : Fin 2 → Bool) (C : Config 2 (Bool × Option Bool) Bool) : Prop where
  mine : ∀ q, (C.state q).1 = has q
  theirs : ∀ q b, (C.state q).2 = some b → b = has (other q)
  told : ∀ env ∈ C.buffer, env.content = has (other env.dest)

theorem ask_true {has : Fin 2 → Bool} : ∀ (σ : List (Event 2 Bool)) {C : Config 2 (Bool × Option Bool) Bool},
    Truthful has C → Runs ask C σ → Truthful has (run ask C σ)
  | [], _, holds, _ => holds
  | e :: rest, C, holds, runs => by
      refine ask_true rest ⟨fun q => ?_, fun q b knows => ?_, fun env member => ?_⟩ runs.2
      · by_cases same : q = e.proc
        · subst same
          simpa [apply_state, result, ask] using holds.mine e.proc
        · simpa [apply_state, Function.update_of_ne same] using holds.mine q
      · by_cases same : q = e.proc
        · subst same
          simp only [apply_state, Function.update_self, result, ask] at knows
          cases before : (C.state e.proc).2 with
          | some c =>
              rw [before] at knows
              exact holds.theirs _ b (by simpa [before] using knows)
          | none =>
              rw [before] at knows
              cases e with
              | null q => simp [Event.received] at knows
              | deliver env =>
                  obtain rfl : env.content = b := by simpa [Event.received] using knows
                  exact holds.told env runs.1
        · exact holds.theirs q b (by simpa [apply_state, Function.update_of_ne same] using knows)
      · rw [apply_buffer] at member
        rcases Finset.mem_union.mp member with old | new
        · refine holds.told env ?_
          cases e with
          | null q => exact old
          | deliver env' => exact Finset.mem_of_mem_erase old
        · simp only [sent, result, ask, stamp, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_singleton] at new
          subst new
          simpa [other_other] using holds.mine e.proc

theorem ask_start (has : Fin 2 → Bool) : Truthful has (initial ask has) :=
  ⟨fun _ => rfl, fun _ _ knows => by simp [initial, ask] at knows, fun _ member => by simp [initial] at member⟩

/-- Who gets a message knows afterwards. -/
theorem ask_knows {q : Fin 2} : ∀ (σ : List (Event 2 Bool)) (C : Config 2 (Bool × Option Bool) Bool) (env : Envelope 2 Bool),
    env.dest = q → Event.deliver env ∈ σ → ∃ value, ask.output ((run ask C σ).state q) = some value
  | [], _, _, _, member => by simp at member
  | e :: rest, C, env, is, member => by
      rcases List.mem_cons.mp member with rfl | later
      · subst is
        have knows : ∃ value, ask.output ((apply ask C (.deliver env)).state env.dest) = some value := by
          rw [apply_state]
          simp only [Event.proc, Function.update_self, result, ask, Event.received]
          cases (C.state env.dest).2 <;> simp
        obtain ⟨value, knows⟩ := knows
        exact ⟨value, output_run knows rest⟩
      · exact ask_knows rest _ env is later

/-- **Without crashes**: two machines that ask each other perform the joint transform. So what makes it impossible is
that each home has to go on when the other one is gone. -/
theorem ask_without_crash : Atomic ask Finset.univ ∧ GoesOn ask Finset.univ ∧ Alive ask := by
  have fires : ∀ {has : Fin 2 → Bool}, has 0 = true → has 1 = true →
      ∃ steps N, (ofRules (Transforms Finset.univ)).Run (store has) steps N ∧ ∀ home, .joint home ∈ N := by
    intro has first second
    obtain rfl : has = fun _ => true := by
      funext q
      fin_cases q
      · exact first
      · exact second
    refine ⟨[_], _, .cons ⟨.joint, ⟨?_, fun _ _ => rfl⟩, rfl⟩ (.nil _), fun home => ?_⟩
    · simp [Rule.redex, store]
    · refine Multiset.mem_add.mpr (.inr ?_)
      exact Multiset.mem_map_of_mem Thing.joint (Finset.mem_val.mpr (Finset.mem_univ home))
  refine ⟨fun has σ runs => ?_, fun r ⟨has, start⟩ valid fair q _ => ?_, ?_⟩
  · have holds := ask_true σ (ask_start has) runs
    have means : ∀ q value, ask.output ((run ask (initial ask has) σ).state q) = some value →
        value = (has q && has (other q)) := by
      intro q value said
      have output : ∀ state : Bool × Option Bool, ask.output state = state.2.map (state.1 && ·) := fun _ => rfl
      rw [output, Option.map_eq_some_iff] at said
      obtain ⟨b, knows, rfl⟩ := said
      rw [holds.mine q, holds.theirs q b knows]
    by_cases both : has 0 = true ∧ has 1 = true
    · obtain ⟨steps, N, run, told⟩ := fires both.1 both.2
      refine ⟨steps, N, run, fun q value said => ⟨Finset.mem_univ q, ?_⟩⟩
      have : value = true := by
        rw [means q value said]
        fin_cases q <;> simp [other, both.1, both.2]
      subst this
      exact told q
    · obtain ⟨steps, N, run, told⟩ := all_own Finset.univ has
      refine ⟨steps, N, run, fun q value said => ⟨Finset.mem_univ q, ?_⟩⟩
      have : value = false := by
        rw [means q value said]
        revert both
        fin_cases q <;> cases first : has 0 <;> cases second : has 1 <;> simp [other, first, second]
      subst this
      exact told q
  · obtain ⟨j, _, e, inBlock, isOther⟩ := fair.1 (other q) 0
    obtain ⟨before, after, split⟩ := List.append_of_mem inBlock
    set C := run ask (configAt ask r j) before
    set env : Envelope 2 Bool := ⟨q, (C.state e.proc).1, e.proc, C.count e.proc, 0⟩
    have sentNow : env ∈ (apply ask C e).buffer := by
      rw [apply_buffer]
      refine Finset.mem_union_right _ ?_
      simp [sent, result, ask, stamp, env, isOther, other_other]
    have next : configAt ask r (j + 1) = run ask (apply ask C e) after := by
      show run ask (configAt ask r j) (r.blocks j) = _
      rw [split, run_append]
      rfl
    by_cases waits : env ∈ (configAt ask r (j + 1)).buffer
    · obtain ⟨k, _, delivered⟩ := fair.2 _ env waits
      obtain ⟨value, said⟩ := ask_knows (r.blocks k) (configAt ask r k) env rfl delivered
      exact ⟨k + 1, value, said⟩
    · rw [next] at waits
      obtain ⟨value, said⟩ := ask_knows after (apply ask C e) env rfl (delivered_of_gone sentNow waits)
      exact ⟨j + 1, value, by rw [next]; exact said⟩
  · refine ⟨fun _ => true, [.null 1, .deliver ⟨0, true, 1, 0, 0⟩], 0, ⟨trivial, ?_, trivial⟩, ?_⟩
    · decide
    · decide

/-- And so it can't go on when one of the two crashes. -/
theorem ask_waits_for_ever : ¬ GoesOnAlone ask Finset.univ := fun alone =>
  not_realizable ask ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide⟩
    ⟨ask_without_crash.1, ask_without_crash.2.1, alone, ask_without_crash.2.2⟩

end Controls

#print axioms Controls.everyone_alone
#print axioms Controls.everyone_claims
#print axioms Controls.ask_without_crash
#print axioms Controls.ask_waits_for_ever
#print axioms accounts
#print axioms told_alike
#print axioms Realizes.consensus
#print axioms not_realizable
#print axioms one_home
#print axioms realizable_iff

end Mettapedia.GSLT.Coordination.JointTakes
