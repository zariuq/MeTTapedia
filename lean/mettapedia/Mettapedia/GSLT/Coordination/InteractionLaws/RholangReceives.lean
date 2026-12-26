module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Absence
public import Mettapedia.GSLT.Coordination.InteractionLaws.Order
public import Mettapedia.GSLT.Coordination.InteractionLaws.PrivateNames
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.RholangForms

/-!
# Rholang's receives keep the laws of interaction

The steps are the reductions of Rholang's receive forms (`Equivalence.Rholang.RhoRule`): `for (p <- c) P` takes its
message and is done, `for (p <= c) P` takes it and stays, `for (p <<- c) P` leaves it, a join takes one message on each
of its channels, and a `select` goes on with one arm. They are a set of rules on a bag, so all conditions hold
(`rholang_exact`, `rholang_open`), and the laws read:

* where only plain receives `for (p <- c) P` take from the channel `c`, as many messages on `c` meet as many receives
  (`receives_meet_messages`): of two receives on one message exactly one gets it (`one_message`), and one receive on two
  messages gets one, and the other stays (`one_receive`). Which of them is open (`either_receive`), and no order of the
  messages is an order in which they are received (`no_order`);
* a receive is not held up by messages that its pattern doesn't match (`either_receive` asks nothing of the others);
* a peek leaves the message (`peek_leaves`), and is in the way of nobody (`after_a_peek`);
* a join has all its messages or takes none (`join_waits`);
* a receive that stays serves each message once (`contract_serves_all`);
* of a `select` only the arm whose messages are there goes on (`select_the_arm_there`);
* what a receive can do it can do beside whatever else is there, so there is no default (`goes_beside_more`);
* a name that no message on another channel carries is private until one does (`name_private_until_told`): a receiver
  without the name in its text isn't sent it, and goes on without it. The forms have no `new` of their own; a new name
  is such a name.

`Controls` has a small program for each, with a run that ends.

These are laws of the settled forms, a model of the language and not of an interpreter's code. That a join on one
channel twice takes two messages is what these rules say; an implementation may refuse such a join.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.RholangReceives

open Interaction
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids Reduces)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Rholang

universe u v w

variable {Ch Val : Type u} {Pat : Type v} {K : Type w} [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat]
  [DecidableEq K] (sat : Pat → Val → Prop) (body : K → List Val → Multiset (RhoLbl Ch Val Pat K))

/-- The soups of messages and receivers. -/
abbrev soups : Interaction (Multiset (RhoLbl Ch Val Pat K)) (RhoLbl Ch Val Pat K) := ofRules (RhoRule sat body)

/-- Its steps are Rholang's reductions. -/
theorem soups_step_iff {M N : Multiset (RhoLbl Ch Val Pat K)} :
    Reduces (RhoRule sat body) M N ↔ ∃ ρ, (soups sat body).Step M ρ N := ofRules_step_iff _

theorem rholang_exact : (soups sat body).Exact := ofRules_exact _

theorem rholang_open : (soups sat body).Open (RhoRule sat body) := ofRules_open _

variable {sat body}

/-! ## Messages and receives on a channel -/

/-- A message on the channel. -/
def MessageOn (c : Ch) : RhoLbl Ch Val Pat K → Prop
  | .msg c' _ => c' = c
  | .recv _ => False

instance (c : Ch) : DecidablePred (MessageOn (Val := Val) (Pat := Pat) (K := K) c)
  | .msg c' _ => inferInstanceAs (Decidable (c' = c))
  | .recv _ => inferInstanceAs (Decidable False)

/-- `for (p <- c) P`, a plain receive on the channel. -/
def PlainOn (c : Ch) : Recv Ch Pat K → Prop
  | .receipt .linear b [] _ => b.1 = c
  | _ => False

instance (c : Ch) : DecidablePred (PlainOn (Pat := Pat) (K := K) c)
  | .receipt .linear b [] _ => inferInstanceAs (Decidable (b.1 = c))
  | .receipt .linear _ (_ :: _) _ => inferInstanceAs (Decidable False)
  | .receipt .repeated _ _ _ => inferInstanceAs (Decidable False)
  | .receipt .peek _ _ _ => inferInstanceAs (Decidable False)
  | .select _ => inferInstanceAs (Decidable False)

/-- A plain receive on the channel, as an element of the soup. -/
def ReceiveOn (c : Ch) : RhoLbl Ch Val Pat K → Prop
  | .msg _ _ => False
  | .recv r => PlainOn c r

instance (c : Ch) : DecidablePred (ReceiveOn (Val := Val) (Pat := Pat) (K := K) c)
  | .msg _ _ => inferInstanceAs (Decidable False)
  | .recv r => inferInstanceAs (Decidable (PlainOn c r))

/-- The channels that a receiver takes messages from. A peek takes none. -/
def takesFrom : Recv Ch Pat K → List Ch
  | .receipt .linear b bs _ => (b :: bs).map Prod.fst
  | .receipt .repeated b bs _ => (b :: bs).map Prod.fst
  | .receipt .peek _ _ _ => []
  | .select arms => arms.flatMap fun arm => (arm.1 :: arm.2.1).map Prod.fst

omit [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- The messages of some binds on a channel are as many as the binds on it. -/
theorem messages_of_binds (c : Ch) {binds : List (Ch × Pat)} {vals : List Val} (accepts : Accepts sat binds vals) :
    (msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals).countP (MessageOn c) = (binds.map Prod.fst).count c := by
  induction accepts with
  | nil => rfl
  | @cons b x binds vals _ _ ih =>
      have split : msgs (RhoLbl.msg (Pat := Pat) (K := K)) (b :: binds) (x :: vals) =
          RhoLbl.msg b.1 x ::ₘ msgs RhoLbl.msg binds vals := rfl
      rw [split, Multiset.countP_cons, ih, List.map_cons, List.count_cons]
      by_cases same : b.1 = c <;> simp [MessageOn, same]

omit [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
theorem no_receive_in_messages (c : Ch) (binds : List (Ch × Pat)) (vals : List Val) :
    (msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals).countP (ReceiveOn c) = 0 := by
  rw [Multiset.countP_eq_zero]
  intro x member receive
  obtain ⟨bv, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
  exact receive

omit [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- **A step takes as many messages on the channel as plain receives on it**, if whoever takes from the channel is a
plain receive. -/
theorem message_for_receive (c : Ch) {ρ : Rule (RhoLbl Ch Val Pat K)} (rule : RhoRule sat body ρ)
    (plain : ∀ r, .recv r ∈ ρ.redex → c ∈ takesFrom r → PlainOn c r) :
    ρ.take.countP (MessageOn c) = ρ.take.countP (ReceiveOn c) := by
  cases rule with
  | @linear b bs k vals accepts =>
      change (_ ::ₘ msgs _ _ _).countP _ = (_ ::ₘ msgs _ _ _).countP _
      rw [Multiset.countP_cons, Multiset.countP_cons, messages_of_binds c accepts, no_receive_in_messages]
      have own := plain (.receipt .linear b bs k) (by simp [Rule.redex])
      by_cases takes : c ∈ takesFrom (.receipt .linear b bs k)
      · have here := own takes
        cases bs with
        | nil =>
            have same : b.1 = c := here
            simp [MessageOn, ReceiveOn, PlainOn, same]
        | cons _ _ => exact here.elim
      · have away : ((b :: bs).map Prod.fst).count c = 0 := List.count_eq_zero_of_not_mem takes
        have other : ¬ PlainOn c (.receipt .linear b bs k) := fun here => takes (by
          cases bs with
          | nil => simpa [takesFrom] using (show b.1 = c from here).symm
          | cons _ _ => exact here.elim)
        rw [away]
        simp [MessageOn, ReceiveOn, other]
  | @repeated b bs k vals accepts =>
      change (msgs _ _ _).countP _ = (msgs _ _ _).countP _
      rw [messages_of_binds c accepts, no_receive_in_messages]
      exact List.count_eq_zero_of_not_mem fun takes => plain (.receipt .repeated b bs k) (by simp [Rule.redex]) takes
  | @peek b bs k vals accepts => rfl
  | @select arms b bs k vals member accepts =>
      change (_ ::ₘ msgs _ _ _).countP _ = (_ ::ₘ msgs _ _ _).countP _
      rw [Multiset.countP_cons, Multiset.countP_cons, messages_of_binds c accepts, no_receive_in_messages]
      have away : ((b :: bs).map Prod.fst).count c = 0 := List.count_eq_zero_of_not_mem fun takes =>
        plain (.select arms) (by simp [Rule.redex]) (List.mem_flatMap.mpr ⟨_, member, takes⟩)
      rw [away]
      simp [MessageOn, ReceiveOn, PlainOn]

/-- The firing of a linear receipt. -/
def receives (b : Ch × Pat) (bs : List (Ch × Pat)) (k : K) (vals : List Val) : Rule (RhoLbl Ch Val Pat K) :=
  ⟨.recv (.receipt .linear b bs k) ::ₘ msgs .msg (b :: bs) vals, 0, body k vals, fun _ => false⟩

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
theorem receives_one_needs (c : Ch) (p : Pat) (k : K) (x : Val) :
    (receives (body := body) (c, p) [] k [x]).redex = {.recv (.receipt .linear (c, p) [] k), .msg c x} := by
  simp [receives, Rule.redex, msgs]

/-- What a run on the channel `c` is asked for: whoever takes from it is a plain receive, nothing is possible any more
at the end, and the receives that are left would accept the messages that are left. -/
structure Settled (c : Ch) (steps : List (Rule (RhoLbl Ch Val Pat K))) (N : Multiset (RhoLbl Ch Val Pat K)) : Prop where
  plain : ∀ ρ ∈ steps, ∀ r, .recv r ∈ ρ.redex → c ∈ takesFrom r → PlainOn c r
  rest : ∀ ρ L, ¬ (soups sat body).Step N ρ L
  accepts : ∀ p k x, .recv (.receipt .linear (c, p) [] k) ∈ N → .msg c x ∈ N → sat p x

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
theorem plain_shape {c : Ch} {r : Recv Ch Pat K} (plain : PlainOn c r) :
    ∃ p k, r = .receipt .linear (c, p) [] k := by
  cases r with
  | receipt kind b bs k =>
      cases kind <;> cases bs <;> simp only [PlainOn] at plain
      obtain ⟨c', p⟩ := b
      cases plain
      exact ⟨p, k, rfl⟩
  | select arms => exact plain.elim

variable {c : Ch} {M N : Multiset (RhoLbl Ch Val Pat K)} {steps : List (Rule (RhoLbl Ch Val Pat K))}

theorem Settled.pairs (settled : Settled (sat := sat) (body := body) c steps N) (run : (soups sat body).Run M steps N) :
    ∀ ρ ∈ steps, ρ.take.countP (MessageOn c) = ρ.take.countP (ReceiveOn c) := fun ρ member =>
  message_for_receive c ((ofRules_follows _).run run ρ member) (settled.plain ρ member)

theorem Settled.ends (settled : Settled (sat := sat) (body := body) c steps N) :
    N.countP (MessageOn c) = 0 ∨ N.countP (ReceiveOn c) = 0 := by
  refine (rholang_open sat body).answers.at_rest (t := N) (fun ρ L _ => settled.rest ρ L)
    fun m there message r there' receive => ?_
  cases m with
  | recv _ => exact message.elim
  | msg c' x =>
      cases message
      cases r with
      | msg _ _ => exact receive.elim
      | recv r =>
          obtain ⟨p, k, rfl⟩ := plain_shape receive
          refine ⟨_, RhoRule.linear (b := (c, p)) (bs := []) (k := k) (vals := [x])
            (.cons (settled.accepts p k x there' there) .nil), ?_, fun _ _ => rfl⟩
          have both : ({.recv (.receipt .linear (c, p) [] k), .msg c x} : Multiset (RhoLbl Ch Val Pat K)) ≤ N :=
            (Multiset.le_iff_subset (by simp)).mpr fun y member => by
              rcases Multiset.mem_cons.mp member with rfl | member
              · exact there'
              · rwa [Multiset.mem_singleton.mp member]
          exact (receives_one_needs (body := body) c p k x).le.trans both

/-- **As many messages meet as many receives.** -/
theorem receives_meet_messages (settled : Settled (sat := sat) (body := body) c steps N)
    (run : (soups sat body).Run M steps N) :
    taken (MessageOn c) steps = min (M.countP (MessageOn c) + made (MessageOn c) steps)
      (M.countP (ReceiveOn c) + made (ReceiveOn c) steps) :=
  have exact := rholang_exact sat body
  meetings (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run (settled.pairs run) settled.ends

/-- **One message, and somebody to receive it: exactly one gets it.** -/
theorem one_message (settled : Settled (sat := sat) (body := body) c steps N) (run : (soups sat body).Run M steps N)
    (one : M.countP (MessageOn c) + made (MessageOn c) steps = 1)
    (somebody : 1 ≤ M.countP (ReceiveOn c) + made (ReceiveOn c) steps) :
    taken (MessageOn c) steps = 1 ∧ taken (ReceiveOn c) steps = 1 :=
  have exact := rholang_exact sat body
  exactly_one (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run (settled.pairs run) settled.ends
    one somebody

/-- **One receive, and something to receive: it gets exactly one message, and the others stay.** -/
theorem one_receive (settled : Settled (sat := sat) (body := body) c steps N) (run : (soups sat body).Run M steps N)
    (one : M.countP (ReceiveOn c) + made (ReceiveOn c) steps = 1)
    (something : 1 ≤ M.countP (MessageOn c) + made (MessageOn c) steps) :
    taken (ReceiveOn c) steps = 1 ∧ N.countP (MessageOn c) + 1 = M.countP (MessageOn c) + made (MessageOn c) steps :=
  have exact := rholang_exact sat body
  one_receiver (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run (settled.pairs run) settled.ends
    one something

/-- **A message and a receive that are there can meet**, whichever they are: so each of two receives can get the
message, and each of two messages can be the one that is received. -/
theorem either_receive {p : Pat} {k : K} {x : Val} (accepts : sat p x)
    (there : ({.recv (.receipt .linear (c, p) [] k), .msg c x} : Multiset (RhoLbl Ch Val Pat K)) ≤ M) :
    ∃ N, (soups sat body).Step M (receives (body := body) (c, p) [] k [x]) N :=
  rholang_open sat body (s := M) (RhoRule.linear (b := (c, p)) (bs := []) (k := k) (vals := [x])
    (.cons accepts .nil)) ⟨(receives_one_needs c p k x).le.trans there, fun _ _ => rfl⟩

/-- **The messages on a channel are in no order.** Where two different messages are there, and a receive that accepts
both, they aren't received in order, whatever line one makes of a soup. -/
theorem no_order {p : Pat} {k : K} {x y : Val} (differ : x ≠ y) (accepts : sat p x) (accepts' : sat p y)
    (there : ({.recv (.receipt .linear (c, p) [] k), .msg c x} : Multiset (RhoLbl Ch Val Pat K)) ≤ M)
    (there' : ({.recv (.receipt .linear (c, p) [] k), .msg c y} : Multiset (RhoLbl Ch Val Pat K)) ≤ M)
    {line : Multiset (RhoLbl Ch Val Pat K) → List (RhoLbl Ch Val Pat K)}
    (inLine : ∀ soup, soup.countP (MessageOn c) = (line soup).countP fun x => MessageOn c x) :
    ¬ (soups sat body).InOrder line (MessageOn c) := by
  intro order
  obtain ⟨_, step⟩ := either_receive (body := body) accepts there
  obtain ⟨_, step'⟩ := either_receive (body := body) accepts' there'
  have takes : ∀ z, Takes (MessageOn c) (receives (body := body) (c, p) [] k [z]) := fun z =>
    ⟨.msg c z, by simp [receives, msgs], rfl⟩
  obtain ⟨m, message, here, here'⟩ :=
    order.both_take_the_oldest inLine (rholang_exact sat body).finds step step' (takes _) (takes _)
  have only : ∀ z, m ∈ (receives (body := body) (c, p) [] k [z]).take → m = .msg c z := fun z member => by
    change m ∈ RhoLbl.recv (.receipt .linear (c, p) [] k) ::ₘ msgs RhoLbl.msg [(c, p)] [z] at member
    rcases Multiset.mem_cons.mp member with rfl | same
    · exact message.elim
    · exact List.mem_singleton.mp (Multiset.mem_coe.mp same)
  have same := (only _ here).symm.trans (only _ here')
  simp only [RhoLbl.msg.injEq, true_and] at same
  exact differ same

/-- **And never both**: a message that is there once and isn't sent again is taken by at most one step. -/
theorem never_both {x : Val} (run : (soups sat body).Run M steps N) (one : M.count (.msg c x) ≤ 1)
    (notAgain : ∀ ρ ∈ steps, RhoLbl.msg c x ∉ ρ.make) :
    steps.Pairwise fun ρ ρ' => ¬ (.msg c x ∈ ρ.take ∧ .msg c x ∈ ρ'.take) := by
  have := ((rholang_exact sat body).spends (RhoLbl.msg c x = ·)).one_taker run one
    fun ρ member makes => notAgain ρ member (makes_eq_iff.mp makes)
  simpa only [takes_eq_iff] using this

/-! ## Peeks, joins, contracts, selects -/

/-- **A peek leaves its messages.** -/
theorem peek_leaves {b : Ch × Pat} {bs : List (Ch × Pat)} {k : K} {vals : List Val} {m : RhoLbl Ch Val Pat K}
    (step : (soups sat body).Step M
      ⟨{.recv (.receipt .peek b bs k)}, msgs .msg (b :: bs) vals, body k vals, fun _ => false⟩ N)
    (peeked : m ∈ msgs RhoLbl.msg (b :: bs) vals) : m ∈ N :=
  read_stays (rholang_exact sat body).finds ((rholang_exact sat body).leaves _) step peeked

/-- **After a peek whoever was ready is still possible**: another peek, or the receive that takes the message. -/
theorem after_a_peek {b : Ch × Pat} {bs : List (Ch × Pat)} {k : K} {vals : List Val}
    (accepts : Accepts sat (b :: bs) vals)
    {ρ : Rule (RhoLbl Ch Val Pat K)} (rule : RhoRule sat body ρ) (ready : ρ.Enabled M)
    (there : (⟨{.recv (.receipt .peek b bs k)}, msgs .msg (b :: bs) vals, body k vals, fun _ => false⟩ :
      Rule (RhoLbl Ch Val Pat K)).Enabled M) (other : .recv (.receipt .peek b bs k) ∉ ρ.redex) :
    ∃ L, (soups sat body).Run M
      [⟨{.recv (.receipt .peek b bs k)}, msgs .msg (b :: bs) vals, body k vals, fun _ => false⟩, ρ] L :=
  (rholang_open sat body).after_reader rule (RhoRule.peek accepts) (rhoRule_positive ρ rule)
    (fun _ _ => (rholang_exact sat body).leaves _) ready there fun _ need taken =>
      other (Multiset.mem_singleton.mp taken ▸ need)

/-- **A join has all its messages, or it waits**, and then it takes none. -/
theorem join_waits {b : Ch × Pat} {bs : List (Ch × Pat)} {k : K} {vals : List Val} {m : RhoLbl Ch Val Pat K}
    (needs : m ∈ msgs RhoLbl.msg (b :: bs) vals) (missing : m ∉ M) :
    ∀ N, ¬ (soups sat body).Step M (receives (body := body) b bs k vals) N :=
  (rholang_exact sat body).finds.waits (x := m)
    (by simpa [receives, Rule.redex] using Or.inr needs) missing

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- No reduction takes a receive that stays. -/
theorem contract_not_taken {ρ : Rule (RhoLbl Ch Val Pat K)} (rule : RhoRule sat body ρ) (b : Ch × Pat)
    (bs : List (Ch × Pat)) (k : K) : .recv (.receipt .repeated b bs k) ∉ ρ.take := by
  have none (binds : List (Ch × Pat)) (vals : List Val) :
      .recv (.receipt .repeated b bs k) ∉ msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals := fun member => by
    obtain ⟨_, _, same⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
    cases same
  cases rule with
  | linear _ => exact fun member => (Multiset.mem_cons.mp member).elim (fun same => by cases same) (none _ _)
  | repeated _ => exact none _ _
  | peek _ => exact fun member => by cases Multiset.mem_singleton.mp member
  | select _ _ => exact fun member => (Multiset.mem_cons.mp member).elim (fun same => by cases same) (none _ _)

/-- **A receive that stays serves each message once.** `for (p <= c) P` is there and accepts what comes on `c`. Where a
run comes to rest, it is still there, and as many messages on `c` were taken as were there and were sent. -/
theorem contract_serves_all {p : Pat} {k : K} (run : (soups sat body).Run M steps N)
    (there : .recv (.receipt .repeated (c, p) [] k) ∈ M) (rest : ∀ ρ L, ¬ (soups sat body).Step N ρ L)
    (accepts : ∀ x, .msg c x ∈ N → sat p x) :
    .recv (.receipt .repeated (c, p) [] k) ∈ N ∧
      taken (MessageOn c) steps = M.countP (MessageOn c) + made (MessageOn c) steps := by
  have exact := rholang_exact sat body
  refine server_serves_all (exact.spends _) (exact.leaves _) (exact.leaves _) run there
    (fun ρ member => contract_not_taken ((ofRules_follows _).run run ρ member) _ _ _) fun still => ?_
  by_contra some
  obtain ⟨m, there', message⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero some)
  cases m with
  | recv _ => exact message
  | msg c' x =>
      have same : c' = c := message
      rw [same] at there'
      have both : ({.msg c x, .recv (.receipt .repeated (c, p) [] k)} : Multiset (RhoLbl Ch Val Pat K)) ≤ N :=
        (Multiset.le_iff_subset (by simp)).mpr fun y member => by
          rcases Multiset.mem_cons.mp member with rfl | member
          · exact there'
          · rwa [Multiset.mem_singleton.mp member]
      have needs : (⟨msgs .msg [(c, p)] [x], {.recv (.receipt .repeated (c, p) [] k)}, body k [x], fun _ => false⟩ :
          Rule (RhoLbl Ch Val Pat K)).redex = {.msg c x, .recv (.receipt .repeated (c, p) [] k)} := by
        simp [Rule.redex, msgs]
      obtain ⟨L, step⟩ := rholang_open sat body (s := N)
        (RhoRule.repeated (b := (c, p)) (bs := []) (k := k) (vals := [x]) (.cons (accepts x there') .nil))
        ⟨needs.le.trans both, fun _ _ => rfl⟩
      exact rest _ L step

/-- **There is no default**: what a receive can do it can do beside whatever else is there. So no arm of a `select` goes
on only where a message isn't there. -/
theorem goes_beside_more {ρ : Rule (RhoLbl Ch Val Pat K)} (rule : RhoRule sat body ρ) (ready : ρ.Enabled M)
    {larger : Multiset (RhoLbl Ch Val Pat K)} (more : M ≤ larger) : ∃ L, (soups sat body).Step larger ρ L :=
  (rholang_open sat body).goes_beside_more rule (rhoRule_positive ρ rule) ready more

/-- The firing of an arm of a `select`. -/
def selects (arms : List (Arm Ch Pat K)) (b : Ch × Pat) (bs : List (Ch × Pat)) (k : K) (vals : List Val) :
    Rule (RhoLbl Ch Val Pat K) :=
  ⟨.recv (.select arms) ::ₘ msgs .msg (b :: bs) vals, 0, body k vals, fun _ => false⟩

/-- **A `select` goes on with the arm whose messages are there.** If one choice of messages for an arm is there, and
each other lacks something, then it can go on with that one, and with no other. -/
theorem select_the_arm_there {arms : List (Arm Ch Pat K)} {b : Ch × Pat} {bs : List (Ch × Pat)} {k : K}
    {vals : List Val}
    (member : (b, bs, k) ∈ arms) (accepts : Accepts sat (b :: bs) vals)
    (ready : (selects (body := body) arms b bs k vals).Enabled M)
    (others : ∀ b' bs' k' vals', (b', bs', k') ∈ arms → Accepts sat (b' :: bs') vals' →
      selects (body := body) arms b' bs' k' vals' ≠ selects (body := body) arms b bs k vals →
        ∃ m ∈ msgs RhoLbl.msg (b' :: bs') vals', m ∉ M) :
    (∃ N, (soups sat body).Step M (selects (body := body) arms b bs k vals) N) ∧
      ∀ σ N, (soups sat body).Step M σ N → .recv (.select arms) ∈ σ.take →
        σ = selects (body := body) arms b bs k vals := by
  have none : ∀ (binds : List (Ch × Pat)) (vals : List Val),
      .recv (.select arms) ∉ msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals := fun binds vals member => by
    obtain ⟨_, _, same⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
    cases same
  have only := only_alternative (alternatives := fun σ => RhoRule sat body σ ∧ .recv (.select arms) ∈ σ.take)
    ((rholang_open sat body).of_le fun _ among => among.1).answers (rholang_exact sat body).finds
    ⟨RhoRule.select member accepts, Multiset.mem_cons_self (RhoLbl.recv (.select arms)) (msgs .msg (b :: bs) vals)⟩
    ready fun σ ⟨rule, chosen⟩ differ => ?_
  · exact ⟨only.1, fun σ N step chosen => only.2 σ N ⟨step.1, chosen⟩ step⟩
  cases rule with
  | linear _ => exact absurd chosen fun h => (Multiset.mem_cons.mp h).elim (fun same => by cases same) (none _ _)
  | repeated _ => exact absurd chosen (none _ _)
  | peek _ => exact absurd chosen fun h => by cases Multiset.mem_singleton.mp h
  | @select arms' b' bs' k' vals' member' accepts' =>
      rcases Multiset.mem_cons.mp (show RhoLbl.recv (.select arms) ∈
        RhoLbl.recv (.select arms') ::ₘ msgs RhoLbl.msg (b' :: bs') vals' from chosen) with same | inside
      · cases same
        obtain ⟨m, need, missing⟩ := others b' bs' k' vals' member' accepts' differ
        exact ⟨m, by simpa [Rule.redex] using Or.inr need, missing⟩
      · exact absurd inside (none _ _)

/-! ## A new name is private until it is told

`new x in P` makes a channel that nobody else has. Others are the receivers that don't have it in their text. -/

section NewNames

variable (inVal : Val → Ch → Prop) (inCont : K → Ch → Prop)

/-- The receiver has the name in its text: as one of its channels, or in a continuation. -/
def InText : Recv Ch Pat K → Ch → Prop
  | .receipt _ b bs k, n => (∃ bind ∈ b :: bs, bind.1 = n) ∨ inCont k n
  | .select arms, n => ∃ arm ∈ arms, (∃ bind ∈ arm.1 :: arm.2.1, bind.1 = n) ∨ inCont arm.2.2 n

/-- The message or receiver has the name: it is a message on this channel or with the name in it, or a receiver with the
name in its text. -/
def HasName (n : Ch) : RhoLbl Ch Val Pat K → Prop
  | .msg c x => c = n ∨ inVal x n
  | .recv r => InText inCont r n

/-- It can be found without the name: a message on another channel. A receiver is found by nobody. -/
def OnAnother (n : Ch) : RhoLbl Ch Val Pat K → Prop
  | .msg c _ => c ≠ n
  | .recv _ => False

/-- What a continuation makes has only names that are in its text and names that it received. -/
def GoesByText (body : K → List Val → Multiset (RhoLbl Ch Val Pat K)) : Prop :=
  ∀ k vals n, ∀ x ∈ body k vals, HasName inVal inCont n x → inCont k n ∨ ∃ v ∈ vals, inVal v n

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- Each rule uses one receiver and messages on some of its channels, and makes one of its continuations. -/
theorem one_receiver_uses {ρ : Rule (RhoLbl Ch Val Pat K)} (rule : RhoRule sat body ρ) :
    ∃ r binds k vals, ρ.redex = .recv r ::ₘ msgs .msg binds vals ∧ ρ.make = body k vals ∧ Accepts sat binds vals ∧
      (∀ bind ∈ binds, InText inCont r bind.1) ∧ ∀ n, inCont k n → InText inCont r n := by
  cases rule with
  | @linear b bs k vals accepts =>
      exact ⟨.receipt .linear b bs k, b :: bs, k, vals, by simp [Rule.redex], rfl, accepts,
        fun bind member => Or.inl ⟨bind, member, rfl⟩, fun _ => Or.inr⟩
  | @repeated b bs k vals accepts =>
      exact ⟨.receipt .repeated b bs k, b :: bs, k, vals, (add_comm _ _).trans (Multiset.singleton_add _ _), rfl,
        accepts, fun bind member => Or.inl ⟨bind, member, rfl⟩, fun _ => Or.inr⟩
  | @peek b bs k vals accepts =>
      exact ⟨.receipt .peek b bs k, b :: bs, k, vals, by simp [Rule.redex], rfl, accepts,
        fun bind member => Or.inl ⟨bind, member, rfl⟩, fun _ => Or.inr⟩
  | @select arms b bs k vals member accepts =>
      exact ⟨.select arms, b :: bs, k, vals, by simp [Rule.redex], rfl, accepts,
        fun bind among => ⟨_, member, Or.inl ⟨bind, among, rfl⟩⟩, fun _ named => ⟨_, member, Or.inr named⟩⟩

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- Every value that is received is in a message that is used. -/
theorem received_from {binds : List (Ch × Pat)} {vals : List Val} (accepts : Accepts sat binds vals) {v : Val}
    (received : v ∈ vals) : ∃ bind ∈ binds, .msg bind.1 v ∈ msgs (RhoLbl.msg (Pat := Pat) (K := K)) binds vals := by
  induction accepts with
  | nil => exact absurd received List.not_mem_nil
  | @cons b x binds vals _ _ ih =>
      rcases List.mem_cons.mp received with rfl | later
      · exact ⟨b, List.mem_cons_self, by simp [msgs]⟩
      · obtain ⟨bind, member, sent⟩ := ih later
        refine ⟨bind, List.mem_cons_of_mem _ member, ?_⟩
        simp only [msgs, List.zip_cons_cons, List.map_cons, Multiset.mem_coe, List.mem_cons] at sent ⊢
        exact Or.inr sent

variable {inVal inCont} {n : Ch} {before after : List (Rule (RhoLbl Ch Val Pat K))} {ρ : Rule (RhoLbl Ch Val Pat K)}

omit [DecidableEq Ch] [DecidableEq Val] [DecidableEq Pat] [DecidableEq K] in
/-- **A receiver without the name** gets it only in a message on another channel. -/
theorem stranger_uninformed (honest : GoesByText inVal inCont body) (rule : RhoRule sat body ρ)
    (stranger : ∀ r, .recv r ∈ ρ.redex → ¬ InText inCont r n) :
    Uninformed (HasName inVal inCont n) (OnAnother n) ρ := by
  obtain ⟨r, binds, k, vals, redex, make, accepts, channels, text⟩ := one_receiver_uses inCont rule
  have without : ¬ InText inCont r n := stranger r (redex ▸ Multiset.mem_cons_self _ _)
  refine .of_seen (fun x uses has => ?_) fun none x makes has => ?_
  · rcases Multiset.mem_cons.mp (redex ▸ uses) with rfl | message
    · exact without has
    · obtain ⟨⟨bind, v⟩, among, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp message)
      exact fun same => without (same ▸ channels bind (List.of_mem_zip among).1)
  · rcases honest k vals n x (make ▸ makes) has with named | ⟨v, received, named⟩
    · exact without (text n named)
    · obtain ⟨bind, _, sent⟩ := received_from (K := K) accepts received
      exact none (.msg bind.1 v) (redex ▸ Multiset.mem_cons_of_mem sent) (Or.inr named)

/-- **A new name is private until it is told.** At the start no message on another channel has the name `n`, and no
reduction before sent one. Then a receiver without the name isn't sent it, and goes on without it. A receiver that waits
with the name in its text tells it to nobody. -/
theorem name_private_until_told (honest : GoesByText inVal inCont body)
    (run : (soups sat body).Run M (before ++ ρ :: after) N) (start : ∀ c x, .msg c x ∈ M → c ≠ n → ¬ inVal x n)
    (silent : ∀ σ ∈ before, ∀ c x, .msg c x ∈ σ.make → c ≠ n → ¬ inVal x n)
    (stranger : ∀ r, .recv r ∈ ρ.redex → ¬ InText inCont r n) :
    (∀ x ∈ ρ.redex, ¬ HasName inVal inCont n x) ∧ ∀ x ∈ ρ.make, ¬ HasName inVal inCont n x := by
  classical
  have quiet : ∀ soup : Multiset (RhoLbl Ch Val Pat K), (∀ c x, .msg c x ∈ soup → c ≠ n → ¬ inVal x n) →
      ∀ x ∈ soup, ¬ Told (HasName inVal inCont n) (OnAnother n) x := by
    rintro soup none (⟨c, x⟩ | r) member ⟨has, other⟩
    · exact none c x member other (has.resolve_left other)
    · exact other
  have rule : RhoRule sat body ρ := (ofRules_follows _).run run ρ (by simp)
  exact private_until_told (rholang_exact sat body).finds ((rholang_exact sat body).spends _) run (quiet _ start)
    (fun σ member ⟨x, makes, told⟩ => quiet _ (silent σ member) x makes told) (stranger_uninformed honest rule stranger)

end NewNames

/-! ## Runs that end

Small programs: what every run that ends has done, and that such runs exist. Every pattern accepts every message, and
whoever has received something sends it on, on a channel of his own. -/

namespace Controls

abbrev Item : Type := RhoLbl ℕ ℕ Unit ℕ

def any : Unit → ℕ → Prop := fun _ _ => True

/-- What was received first is sent on, on the channel `k`. -/
def sendsOn (k : ℕ) (vals : List ℕ) : Multiset Item := {.msg k (vals.headD 0)}

abbrev system : Interaction (Multiset Item) Item := soups any sendsOn

/-- `for (x <- c) k!(x)` -/
def hears (c k : ℕ) : Item := .recv (.receipt .linear (c, ()) [] k)

/-- The continuations of a receive. -/
def continuations : Recv ℕ Unit ℕ → List ℕ
  | .receipt _ _ _ k => [k]
  | .select arms => arms.map fun arm => arm.2.2

/-- Each reduction uses a receive, a message on one of the channels it listens to, and sends on one of the channels of
its continuations. -/
theorem rule_shape {ρ : Rule Item} (rule : RhoRule any sendsOn ρ) : ∃ r, .recv r ∈ ρ.redex ∧
    (∃ k ∈ continuations r, ∃ x, ρ.make = {.msg k x}) ∧
      ∃ c, (c ∈ takesFrom r ∨ ∃ b bs k, r = .receipt .peek b bs k ∧ c = b.1) ∧ ∃ x, .msg c x ∈ ρ.redex := by
  cases rule with
  | @linear b bs k vals accepts =>
      cases accepts with
      | @cons _ x _ vals _ _ =>
          exact ⟨.receipt .linear b bs k, by simp [Rule.redex], ⟨k, by simp [continuations], _, rfl⟩, b.1,
            .inl (by simp [takesFrom]), x, by simp [Rule.redex, msgs]⟩
  | @repeated b bs k vals accepts =>
      cases accepts with
      | @cons _ x _ vals _ _ =>
          exact ⟨.receipt .repeated b bs k, by simp [Rule.redex], ⟨k, by simp [continuations], _, rfl⟩, b.1,
            .inl (by simp [takesFrom]), x, by simp [Rule.redex, msgs]⟩
  | @peek b bs k vals accepts =>
      cases accepts with
      | @cons _ x _ vals _ _ =>
          exact ⟨.receipt .peek b bs k, by simp [Rule.redex], ⟨k, by simp [continuations], _, rfl⟩, b.1,
            .inr ⟨b, bs, k, rfl, rfl⟩, x, by simp [Rule.redex, msgs]⟩
  | @select arms b bs k vals member accepts =>
      cases accepts with
      | @cons _ x _ vals _ _ =>
          exact ⟨.select arms, by simp [Rule.redex], ⟨k, List.mem_map.mpr ⟨_, member, rfl⟩, _, rfl⟩, b.1,
            .inl (List.mem_flatMap.mpr ⟨_, member, by simp⟩), x, by simp [Rule.redex, msgs]⟩

variable {M N : Multiset Item} {steps : List (Rule Item)}

/-- Nobody sends a receive, so whoever receives was there at the start. -/
theorem receives_of_start (run : system.Run M steps N) : ∀ ρ ∈ steps, ∀ r, .recv r ∈ ρ.redex → .recv r ∈ M := by
  intro ρ member r needs
  by_contra missing
  refine Spends.unused (S := system) (p := (· = .recv r)) (fun _ _ => (rholang_exact _ _).spends _)
    (rholang_exact _ _).finds run (fun x there is => missing (is ▸ there))
    (fun σ member' ⟨x, makes, is⟩ => ?_) ρ member _ needs rfl
  obtain ⟨_, _, ⟨k, _, y, only⟩, _⟩ := rule_shape ((ofRules_follows _).run run σ member')
  rw [only] at makes
  exact absurd ((Multiset.mem_singleton.mp makes).symm.trans is) (by simp)

/-- The channels that a receive listens to first. -/
def Listens (r : Recv ℕ Unit ℕ) (c : ℕ) : Prop := c ∈ takesFrom r ∨ ∃ b bs k, r = .receipt .peek b bs k ∧ c = b.1

/-- Where no message is on a channel that somebody listens to, nothing is possible. -/
theorem quiet {N : Multiset Item} (apart : ∀ r, .recv r ∈ N → ∀ c, Listens r c → ∀ x, .msg c x ∉ N) :
    ∀ ρ L, ¬ system.Step N ρ L := by
  intro ρ L step
  obtain ⟨r, needs, _, c, listens, x, message⟩ := rule_shape step.1
  have finds := (rholang_exact any sendsOn).finds
  exact apart r (finds.all_there step needs) c listens x (finds.all_there step message)

/-- On the channel `0` nobody sends, if no continuation there at the start does. -/
theorem nothing_sent (run : system.Run M steps N) (others : ∀ r, .recv r ∈ M → 0 ∉ continuations r) :
    made (MessageOn 0) steps = 0 :=
  made_eq_zero_iff.mpr fun ρ member ⟨x, makes, message⟩ => by
    obtain ⟨r, needs, ⟨k, among, y, only⟩, _⟩ := rule_shape ((ofRules_follows _).run run ρ member)
    rw [only] at makes
    obtain rfl := Multiset.mem_singleton.mp makes
    obtain rfl : k = 0 := message
    exact others r (receives_of_start run ρ member r needs) among

theorem nobody_comes (run : system.Run M steps N) (c : ℕ) : made (ReceiveOn c) steps = 0 :=
  made_eq_zero_iff.mpr fun ρ member ⟨x, makes, receive⟩ => by
    obtain ⟨_, _, ⟨k, _, y, only⟩, _⟩ := rule_shape ((ofRules_follows _).run run ρ member)
    rw [only] at makes
    obtain rfl := Multiset.mem_singleton.mp makes
    exact receive

/-- The end of a run of plain receives is settled. -/
theorem settled (ends : system.Ends M steps N) (plain : ∀ r, .recv r ∈ M → 0 ∈ takesFrom r → PlainOn 0 r) :
    Settled (sat := any) (body := sendsOn) 0 steps N :=
  ⟨fun ρ member r needs takes => plain r (receives_of_start ends.1 ρ member r needs) takes, ends.2,
    fun _ _ _ _ _ => trivial⟩

/-- **One message and two receives**: a run ends, with the message for the second; and in every run that ends exactly
one gets it. -/
theorem one_message_two_receives :
    system.Ends {.msg 0 7, hears 0 1, hears 0 2} [receives (body := sendsOn) (0, ()) [] 2 [7]] {.msg 2 7, hears 0 1} ∧
      ∀ steps N, system.Ends {.msg 0 7, hears 0 1, hears 0 2} steps N →
        taken (MessageOn 0) steps = 1 ∧ taken (ReceiveOn 0) steps = 1 := by
  refine ⟨⟨.cons ⟨.linear (.cons trivial .nil), by decide, by decide⟩ (.nil _), quiet ?_⟩, fun steps N ends => ?_⟩
  · simp [hears, Listens, takesFrom]
  · have plain : ∀ r, .recv r ∈ ({.msg 0 7, hears 0 1, hears 0 2} : Multiset Item) → 0 ∈ takesFrom r → PlainOn 0 r := by
      simp [hears, takesFrom, PlainOn]
    refine one_message (settled ends plain) ends.1 ?_ ?_
    · rw [nothing_sent ends.1 (by simp [hears, continuations])]; decide
    · rw [nobody_comes ends.1]; decide

/-- **Two messages and one receive**: a run ends, with the later message; and in every run that ends it has taken one,
and the other is left. -/
theorem two_messages_one_receive :
    system.Ends {.msg 0 7, .msg 0 8, hears 0 1} [receives (body := sendsOn) (0, ()) [] 1 [8]] {.msg 1 8, .msg 0 7} ∧
      ∀ steps N, system.Ends {.msg 0 7, .msg 0 8, hears 0 1} steps N →
        taken (ReceiveOn 0) steps = 1 ∧ N.countP (MessageOn 0) = 1 := by
  refine ⟨⟨.cons ⟨.linear (.cons trivial .nil), by decide, by decide⟩ (.nil _), quiet (by simp)⟩,
    fun steps N ends => ?_⟩
  have plain : ∀ r, .recv r ∈ ({.msg 0 7, .msg 0 8, hears 0 1} : Multiset Item) → 0 ∈ takesFrom r → PlainOn 0 r := by
    simp [hears, takesFrom, PlainOn]
  have sent := nothing_sent ends.1 (by simp [hears, continuations])
  have came := nobody_comes ends.1 0
  have both : Multiset.countP (MessageOn 0) ({.msg 0 7, .msg 0 8, hears 0 1} : Multiset Item) = 2 := by decide
  have alone : Multiset.countP (ReceiveOn 0) ({.msg 0 7, .msg 0 8, hears 0 1} : Multiset Item) = 1 := by decide
  obtain ⟨one, left⟩ := one_receive (settled ends plain) ends.1 (by omega) (by omega)
  exact ⟨one, by omega⟩

/-- `for (x <= c) k!(x)` -/
def stays (c k : ℕ) : Item := .recv (.receipt .repeated (c, ()) [] k)

/-- **Two messages and a receive that stays**: a run ends; and in every run that ends both were taken, and it still
waits. -/
theorem contract_serves_both : system.Ends {.msg 0 7, .msg 0 8, stays 0 1}
      [⟨{.msg 0 7}, {stays 0 1}, {.msg 1 7}, fun _ => false⟩, ⟨{.msg 0 8}, {stays 0 1}, {.msg 1 8}, fun _ => false⟩]
      {.msg 1 7, .msg 1 8, stays 0 1} ∧
    ∀ steps N, system.Ends {.msg 0 7, .msg 0 8, stays 0 1} steps N →
      stays 0 1 ∈ N ∧ taken (MessageOn 0) steps = 2 := by
  refine ⟨⟨.cons (m := {.msg 1 7, .msg 0 8, stays 0 1}) ⟨.repeated (b := (0, ())) (bs := []) (k := 1) (vals := [7])
      (.cons trivial .nil), by decide, by decide⟩ (.cons ⟨.repeated (b := (0, ())) (bs := []) (k := 1) (vals := [8])
      (.cons trivial .nil), by decide, by decide⟩ (.nil _)), quiet ?_⟩, fun steps N ends => ?_⟩
  · simp [stays, Listens, takesFrom]
  · obtain ⟨still, all⟩ := contract_serves_all (c := 0) (p := ()) (k := 1) ends.1 (by simp [stays]) ends.2
      fun _ _ => trivial
    rw [nothing_sent ends.1 (by simp [stays, continuations])] at all
    exact ⟨still, all.trans (by decide)⟩

/-- `for (x <<- c) k!(x)` -/
def peeks (c k : ℕ) : Item := .recv (.receipt .peek (c, ()) [] k)

/-- **A peek and a receive**: if the peek comes first, both get the message. -/
theorem peek_first : system.Run {.msg 0 7, peeks 0 1, hears 0 2}
    [⟨{peeks 0 1}, {.msg 0 7}, {.msg 1 7}, fun _ => false⟩, receives (body := sendsOn) (0, ()) [] 2 [7]]
    {.msg 1 7, .msg 2 7} :=
  .cons (m := {.msg 1 7, .msg 0 7, hears 0 2}) ⟨.peek (b := (0, ())) (bs := []) (k := 1) (vals := [7])
    (.cons trivial .nil), by decide, by decide⟩ (.cons ⟨.linear (.cons trivial .nil), by decide, by decide⟩ (.nil _))

/-- `for (x <- 0 & y <- 1) k!(x)` -/
def joins (k : ℕ) : Item := .recv (.receipt .linear (0, ()) [(1, ())] k)

/-- **A join**: while a message on `1` is missing it takes none, and the message on `0` goes to who wants it alone. -/
theorem join_holds_nothing :
    (∀ x y N, ¬ system.Step {.msg 0 7, joins 2, hears 0 3} (receives (body := sendsOn) (0, ()) [(1, ())] 2 [x, y]) N) ∧
      system.Step {.msg 0 7, joins 2, hears 0 3} (receives (body := sendsOn) (0, ()) [] 3 [7]) {.msg 3 7, joins 2} ∧
      system.Step {.msg 0 7, .msg 1 8, joins 2} (receives (body := sendsOn) (0, ()) [(1, ())] 2 [7, 8]) {.msg 2 7} :=
  ⟨fun x y => join_waits (m := .msg 1 y) (by simp [msgs]) (by simp [joins, hears]),
    ⟨.linear (.cons trivial .nil), by decide, by decide⟩,
    ⟨.linear (.cons trivial (.cons trivial .nil)), by decide, by decide⟩⟩

/-- **A `select`** of a message on `0` or on `1`: only one on `1` is there, so it goes on with that arm. -/
theorem select_of_the_one_there : let arms : List (Arm ℕ Unit ℕ) := [((0, ()), [], 2), ((1, ()), [], 3)]
    (∃ N, system.Step {.msg 1 8, .recv (.select arms)} (selects (body := sendsOn) arms (1, ()) [] 3 [8]) N) ∧
      ∀ σ N, system.Step {.msg 1 8, .recv (.select arms)} σ N → .recv (.select arms) ∈ σ.take →
        σ = selects (body := sendsOn) arms (1, ()) [] 3 [8] := by
  intro arms
  refine select_the_arm_there (by simp [arms]) (.cons trivial .nil)
      (by decide) fun b' bs' k' vals' member accepts differ => ?_
  simp only [arms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · cases accepts with
    | @cons _ x _ _ _ none => cases none; exact ⟨.msg 0 x, by simp [msgs], by simp⟩
  · cases accepts with
    | @cons _ x _ _ _ none =>
        cases none
        refine ⟨.msg 1 x, by simp [msgs], fun there => differ ?_⟩
        obtain rfl : x = 8 := by simpa using there
        rfl

/-- Sends the number `k` on the channel that was received. -/
def answersOn (k : ℕ) (vals : List ℕ) : Multiset Item := {.msg (vals.headD k) k}

theorem answersOn_byText : GoesByText (Pat := Unit) (fun v n => v = n) (fun k n => k = n) answersOn := by
  intro k vals n x makes has
  obtain rfl := Multiset.mem_singleton.mp makes
  rcases has with rfl | rfl
  · cases vals with
    | nil => exact Or.inl rfl
    | cons v _ => exact Or.inr ⟨v, List.mem_cons_self, rfl⟩
  · exact Or.inl rfl

/-- **Once the name `5` is told, the stranger has it and uses it**: he is sent it on `0`, and answers on it. -/
theorem told_and_used : (soups any answersOn).Run {.msg 0 5, hears 0 1, hears 5 2}
    [receives (body := answersOn) (0, ()) [] 1 [5], receives (body := answersOn) (5, ()) [] 2 [1]] {.msg 1 2} :=
  .cons (m := {.msg 5 1, hears 5 2}) ⟨.linear (.cons trivial .nil), by decide, by decide⟩
    (.cons ⟨.linear (.cons trivial .nil), by decide, by decide⟩ (.nil _))

/-- **As long as it isn't told, he gets something else.** Somebody talks on `5` and then on `0`, and the stranger is
sent `3`. That he doesn't get `5` is the law. -/
theorem whispered : (soups any answersOn).Run {.msg 5 0, hears 5 3, hears 0 1}
      ([receives (body := answersOn) (5, ()) [] 3 [0]] ++ receives (body := answersOn) (0, ()) [] 1 [3] :: [])
        {.msg 3 1} ∧
    ∀ x ∈ (receives (body := answersOn) (0, ()) [] 1 [3]).make,
      ¬ HasName (fun v n => v = n) (fun k n => k = n) 5 x := by
  have run : (soups any answersOn).Run {.msg 5 0, hears 5 3, hears 0 1}
      ([receives (body := answersOn) (5, ()) [] 3 [0]] ++ receives (body := answersOn) (0, ()) [] 1 [3] :: [])
        {.msg 3 1} :=
    .cons (m := {.msg 0 3, hears 0 1}) ⟨.linear (.cons trivial .nil), by decide, by decide⟩
      (.cons ⟨.linear (.cons trivial .nil), by decide, by decide⟩ (.nil _))
  refine ⟨run, (name_private_until_told answersOn_byText run ?_ ?_ ?_).2⟩
  · simp [hears]
  · intro σ member c x makes _ named
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨-, rfl⟩ := RhoLbl.msg.inj (Multiset.mem_singleton.mp makes)
    exact absurd named (by decide)
  · intro r member
    obtain rfl : r = .receipt .linear (0, ()) [] 1 := by simpa [receives_one_needs] using member
    simp [InText]

end Controls

#print axioms rholang_exact
#print axioms receives_meet_messages
#print axioms one_message
#print axioms one_receive
#print axioms either_receive
#print axioms no_order
#print axioms never_both
#print axioms peek_leaves
#print axioms after_a_peek
#print axioms join_waits
#print axioms contract_serves_all
#print axioms goes_beside_more
#print axioms select_the_arm_there
#print axioms name_private_until_told
#print axioms Controls.one_message_two_receives
#print axioms Controls.two_messages_one_receive
#print axioms Controls.contract_serves_both
#print axioms Controls.peek_first
#print axioms Controls.join_holds_nothing
#print axioms Controls.select_of_the_one_there
#print axioms Controls.told_and_used
#print axioms Controls.whispered

end Mettapedia.GSLT.Coordination.InteractionLaws.RholangReceives
