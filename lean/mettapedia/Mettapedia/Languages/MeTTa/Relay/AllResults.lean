module

public import Mettapedia.Languages.MeTTa.Relay.Handler

/-!
# Certifying every possible answer of a request program

Interpret the four operations of the free request language as an
all-results predicate transformer. This is the partial-correctness,
demonic reading of choice; cf. Maillard et al., *Dijkstra Monads for All*
(2019). Evidence can be attached before choosing a handler.

For the converse, a finite multiset handler can realize a single
successful path even if a question recurs with different replies.
A fixed single-valued handler need not realize it.

**What the answers mean.** A *world* gives every question its reply. The answers of a program, in three ways of running
it, are the answers that it has in worlds:

* **Replies that are remembered** (call by need). `once` asks each question at most once and passes the reply on. Its
  answers are those that the program has in some world whose replies are offered (`once_iff`).
* **Laws about the world** (`ByNeed`). A new question gets any reply that leaves a lawful world, and an answer keeps
  the replies that it has looked at. The answers are those that the program has in lawful worlds (`byNeed_iff`). What was
  looked at is a reason that needs no law: every world with these replies gives the answer (`ByNeed.holds`). So an
  answer that was found under some laws stands under others exactly as long as its reason is possible there
  (`ByNeed.carry`), and it makes no difference whether a law is told before the run or after it (`tell_before_or_after`).
* **Worlds that remember** (`Responder`): the reply may depend on what has been asked before, as with a space that is
  edited, a clock or another agent. Replies that are drawn anew at each use mean such worlds (`anew_iff`), and
  so does running beside anything that keeps a state of its own (`Machine.run_eq_play`).

Asking the same question twice separates them: `Controls.never_mixed`, `Controls.mixed`, `Controls.moved`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.AllResults

open Handler

variable {Q A : Type} {R : Q → Type} {P : A → Type}

/-- One proof per returned occurrence, one family per request. -/
def Reasons (P : A → Type) : Program Q R A → Type
  | .ret a => P a
  | .fail => Unit
  | .choose p q => Reasons P p × Reasons P q
  | .ask q k => (r : R q) → Reasons P (k r)

def certify (P : A → Type) : (p : Program Q R A) → Reasons P p → Program Q R (Sigma P)
  | .ret x, h => .ret ⟨x,h⟩
  | .fail, _ => .fail
  | .choose p q, h => .choose (certify P p h.1) (certify P q h.2)
  | .ask q k, h => .ask q fun r => certify P (k r) (h r)

/-- Erasing the reasons recovers the *syntax*, including every choice
and every request continuation. -/
theorem forget (p : Program Q R A) (h : Reasons P p) :
    continueWith (fun z => .ret z.fst) (certify P p h) = p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => exact congrArg₂ Program.choose (ip h.1) (iq h.2)
  | ask q k ih => exact congrArg (Program.ask q) (funext fun r => ih r (h r))

theorem observed (s : Server R) (p : Program Q R A) (h : Reasons P p) :
    (observe s (certify P p h)).bind (dispatch fun z => {Verdict.ok z.fst}) =
      observe s p := by
  have law := observe_bind s (fun z : Sigma P => Program.ret z.fst) (certify P p h)
  rw [forget] at law
  exact law.symm

/-- A reachable value has an actual certified occurrence. Projection
loses its witness, not the possibility of reaching that value. -/
theorem witness_iff (s : Server R) (p : Program Q R A) (h : Reasons P p) (a : A) :
    (∃ e : P a, Verdict.ok ⟨a,e⟩ ∈ observe s (certify P p h)) ↔
      Verdict.ok a ∈ observe s p := by
  rw [← observed s p h,Multiset.mem_bind]
  constructor
  · rintro ⟨e,mem⟩
    exact ⟨.ok ⟨a,e⟩,mem,by simp [dispatch]⟩
  · rintro ⟨v,mem,out⟩
    cases v with
    | waiting | bad => simp [dispatch] at out
    | ok z =>
      obtain ⟨b,e⟩ := z
      simp only [dispatch,Multiset.mem_singleton,Verdict.ok.injEq] at out
      subst a
      exact ⟨e,mem⟩

/-- Adding alternatives to a responder cannot remove an existing
answer. The claim is about support, not equality of counts. -/
theorem grow {s t : Server R}
    (extendsBy : ∀ q v, v ∈ s q → v ∈ t q)
    (p : Program Q R A) (a : A) (ok : Verdict.ok a ∈ observe s p) :
    Verdict.ok a ∈ observe t p := by
  induction p with
  | ret | fail => exact ok
  | choose p q ip iq =>
    rw [observe,Multiset.mem_add] at ok ⊢
    exact ok.imp ip iq
  | ask q k ih =>
    rw [observe,Multiset.mem_bind] at ok ⊢
    obtain ⟨v,hv,got⟩ := ok
    refine ⟨v,extendsBy q v hv,?_⟩
    cases v with
    | ok r => exact ih r got
    | waiting | bad => exact got

/-- A later occurrence of this request may need a *different* reply
from the same multiset. Add the first reply without overwriting it. -/
theorem can_answer (q : Q) (k : R q → Program Q R A) (r : R q)
    (s : Server R) (a : A) (ok : Verdict.ok a ∈ observe s (k r)) :
    ∃ t : Server R, Verdict.ok a ∈ observe t (.ask q k) := by
  classical
  let t : Server R := Function.update s q (Verdict.ok r ::ₘ s q)
  have incl (i : Q) (v) (hv : v ∈ s i) : v ∈ t i := by
    by_cases same : i = q
    · subst i
      simp [t,hv]
    · simpa only [t,Function.update_of_ne same] using hv
  refine ⟨t,?_⟩
  rw [observe,Multiset.mem_bind]
  exact ⟨.ok r, by simp [t],grow incl (k r) a ok⟩

/-- No proof is required for a branch with no successful answer.
The converse uses finite bags of replies, not one fixed reply per
question. Choice here selects witnesses for the whole reply family. -/
theorem exact_reasons (P : A → Type) (p : Program Q R A) :
    Nonempty (Reasons P p) ↔
      ∀ (s : Server R) (a : A), Verdict.ok a ∈ observe s p → Nonempty (P a) := by
  constructor
  · rintro ⟨h⟩ s a ha
    rw [← observed s p h,Multiset.mem_bind] at ha
    obtain ⟨v,_,hit⟩ := ha
    cases v with
    | waiting | bad => simp [dispatch] at hit
    | ok z =>
      simp only [dispatch,Multiset.mem_singleton,Verdict.ok.injEq] at hit
      exact ⟨hit.symm ▸ z.snd⟩
  · intro all
    induction p with
    | ret a => exact all (fun _ => 0) a (by simp [observe])
    | fail => exact ⟨()⟩
    | choose p q ip iq =>
      obtain ⟨hp⟩ := ip fun s a h => all s a (by rw [observe,Multiset.mem_add]; exact .inl h)
      obtain ⟨hq⟩ := iq fun s a h => all s a (by rw [observe,Multiset.mem_add]; exact .inr h)
      exact ⟨(hp,hq)⟩
    | ask q k ih =>
      have each (r : R q) : Nonempty (Reasons P (k r)) := by
        apply ih r
        intro s a ok
        obtain ⟨t,yes⟩ := can_answer q k r s a ok
        exact all t a yes
      exact ⟨fun r => Classical.choice (each r)⟩

/-- A handler that answers the same question with the same value
on each use. This leaves choice inside the program unconstrained. -/
def fixed (f : ∀ q, R q) : Server R := fun q => {.ok (f q)}

/-- Precisely when testing every fixed responder suffices for all
answer properties. This tests each possible result separately: the
responders realizing two results need not be the same. -/
theorem fixed_tests_iff (p : Program Q R A) :
    (∀ P : A → Type, (∀ (f : ∀ q, R q) (a : A),
       Verdict.ok a ∈ observe (fixed f) p → Nonempty (P a)) → Nonempty (Reasons P p)) ↔
    ∀ (s : Server R) (a : A), Verdict.ok a ∈ observe s p →
      ∃ f : ∀ q, R q, Verdict.ok a ∈ observe (fixed f) p := by
  constructor
  · intro test s a ok
    let P (x : A) := PLift (∃ f : ∀ q, R q, Verdict.ok x ∈ observe (fixed f) p)
    have h := test P fun f _ mem => ⟨⟨⟨f,mem⟩⟩⟩
    obtain ⟨w⟩ := (exact_reasons P p).mp h s a ok
    exact w.down
  · intro supported P test
    apply (exact_reasons P p).mpr
    intro s a ok
    obtain ⟨f,mem⟩ := supported s a ok
    exact test f a mem

/-- No query is repeated along a branch. Siblings may ask exactly
the same question. -/
def Fresh (past : List Q) : Program Q R A → Prop
  | .ret _ | .fail => True
  | .choose p q => Fresh past p ∧ Fresh past q
  | .ask q k => q ∉ past ∧ ∀ r, Fresh (q :: past) (k r)

/-- A sufficient structural test for fixed-reply testing. Starting
with any responder supplies defaults on unvisited questions. Extend
it only along the path realizing the chosen answer. -/
theorem fix_path {s : Server R} {p : Program Q R A} {a : A} {past : List Q}
    (base : ∀ q, R q) (fresh : Fresh past p) (ok : Verdict.ok a ∈ observe s p) :
    ∃ f : ∀ q, R q, (∀ i ∈ past, f i = base i) ∧ (∀ i, f i = base i ∨ Verdict.ok (f i) ∈ s i) ∧
      Verdict.ok a ∈ observe (fixed f) p := by
  classical
  induction p generalizing past base with
  | ret => exact ⟨base,fun _ _ => rfl,fun _ => .inl rfl,ok⟩
  | fail => exact ⟨base,fun _ _ => rfl,fun _ => .inl rfl,ok⟩
  | choose p q ip iq =>
    rw [observe,Multiset.mem_add] at ok
    rcases ok with hp | hq
    · obtain ⟨f,same,offered,hit⟩ := ip base fresh.1 hp
      exact ⟨f,same,offered,by rw [observe,Multiset.mem_add]; exact .inl hit⟩
    · obtain ⟨f,same,offered,hit⟩ := iq base fresh.2 hq
      exact ⟨f,same,offered,by rw [observe,Multiset.mem_add]; exact .inr hit⟩
  | ask q k ih =>
    rw [observe,Multiset.mem_bind] at ok
    obtain ⟨v,mem,hit⟩ := ok
    cases v with
    | waiting | bad => simp [dispatch] at hit
    | ok r =>
      obtain ⟨f,same,offered,answer⟩ := ih r (Function.update base q r) (fresh.2 r) hit
      have chose : f q = r := by simpa using same q (List.mem_cons_self ..)
      refine ⟨f,?_,?_,?_⟩
      · intro i mem
        exact (same i (List.mem_cons_of_mem q mem)).trans
          (Function.update_of_ne (show i ≠ q from fun eq => fresh.1 (eq ▸ mem)) _ _)
      · intro i
        by_cases here : i = q
        · subst here
          exact .inr (chose ▸ mem)
        · simpa only [Function.update_of_ne here] using offered i
      · rw [observe,Multiset.mem_bind]
        exact ⟨.ok r,by simp [fixed,chose],answer⟩

theorem observe_fixed_ask (w : ∀ q, R q) (q : Q) (k : R q → Program Q R A) :
    observe (fixed w) (.ask q k) = observe (fixed w) (k (w q)) := by
  simp [observe,fixed,dispatch]

/-! ## Replies that are remembered -/

/-- The replies known so far: a part of a world. -/
abbrev Known (R : Q → Type) := ∀ q, Option (R q)

/-- The world `w` goes on from what is known. -/
def Extends (known : Known R) (w : ∀ q, R q) : Prop := ∀ q r, known q = some r → w q = r

theorem extends_nothing (w : ∀ q, R q) : Extends (fun _ => none) w := fun _ _ h => nomatch h

section Remembered

variable [DecidableEq Q]

def learn (known : Known R) (q : Q) (r : R q) : Known R := Function.update known q (some r)

theorem extends_learn {known : Known R} {q : Q} {r : R q} {w : ∀ q, R q}
    (same : ∀ s, known q = some s → s = r) :
    Extends (learn known q r) w ↔ w q = r ∧ Extends known w := by
  constructor
  · intro h
    have here : w q = r := h q r (by simp [learn])
    refine ⟨here,fun i s hs => ?_⟩
    by_cases eq : i = q
    · subst eq
      rw [here,same s hs]
    · exact h i s (by rw [learn,Function.update_of_ne eq]; exact hs)
  · rintro ⟨here,old⟩ i s hs
    by_cases eq : i = q
    · subst eq
      rw [learn,Function.update_self] at hs
      exact here.trans (Option.some.inj hs)
    · exact old i s (by rwa [learn,Function.update_of_ne eq] at hs)

/-- The program that asks each question at most once and passes the reply on: call by need, written out. What it still
asks after some replies are known is the open rest of the program. -/
def once (known : Known R) : Program Q R A → Program Q R A
  | .ret a => .ret a
  | .fail => .fail
  | .choose p q => .choose (once known p) (once known q)
  | .ask q k => match known q with
    | some r => once known (k r)
    | none => .ask q fun r => once (learn known q r) (k r)

/-- In a world that goes on from what is known, nothing changes, not even how often an answer comes. -/
theorem observe_once {known : Known R} {w : ∀ q, R q} (goes : Extends known w) (p : Program Q R A) :
    observe (fixed w) (once known p) = observe (fixed w) p := by
  induction p generalizing known with
  | ret | fail => rfl
  | choose p q ip iq => simp only [once,observe,ip goes,iq goes]
  | ask q k ih =>
    rw [observe_fixed_ask,once]
    cases h : known q with
    | some r =>
      rw [goes q r h]
      exact ih r goes
    | none =>
      simp only
      rw [observe_fixed_ask]
      exact ih (w q) ((extends_learn (fun s hs => by simp [h] at hs)).mpr ⟨rfl,goes⟩)

theorem once_fresh (p : Program Q R A) {known : Known R} {past : List Q}
    (asked : ∀ q ∈ past, known q ≠ none) : Fresh past (once known p) := by
  induction p generalizing known past with
  | ret | fail => trivial
  | choose p q ip iq => exact ⟨ip asked,iq asked⟩
  | ask q k ih =>
    rw [once]
    cases h : known q with
    | some r => exact ih r asked
    | none =>
      refine ⟨fun mem => asked q mem h,fun r => ih r fun i mem => ?_⟩
      by_cases eq : i = q
      · subst eq
        simp [learn]
      · rw [learn,Function.update_of_ne eq]
        exact asked i ((List.mem_cons.mp mem).resolve_left eq)

/-- **Call by need in worlds.** If each question has a reply on offer, the answers with remembered replies are the answers
that the program has in a world whose replies are on offer. -/
theorem once_iff {s : Server R} (offer : ∀ q, ∃ r, Verdict.ok r ∈ s q) (p : Program Q R A) (a : A) :
    Verdict.ok a ∈ observe s (once (fun _ => none) p) ↔
      ∃ w : ∀ q, R q, (∀ q, Verdict.ok (w q) ∈ s q) ∧ Verdict.ok a ∈ observe (fixed w) p := by
  constructor
  · intro ok
    choose base offered using offer
    obtain ⟨w,_,from_,hit⟩ := fix_path base (once_fresh p (past := []) (by simp)) ok
    refine ⟨w,fun q => ?_,by rwa [observe_once (extends_nothing w)] at hit⟩
    rcases from_ q with eq | mem
    · exact eq ▸ offered q
    · exact mem
  · rintro ⟨w,offered,hit⟩
    rw [← observe_once (extends_nothing w)] at hit
    refine grow (fun q v hv => ?_) _ a hit
    rw [fixed,Multiset.mem_singleton] at hv
    exact hv ▸ offered q

/-! ### Laws about the world -/

/-- A lawful world goes on from what is known. -/
def Possible (law : Set (∀ q, R q)) (known : Known R) : Prop := ∃ w ∈ law, Extends known w

/-- An answer by need under a law, with the replies known before and after. A question that was asked before gets the same
reply again. A new one gets any reply that leaves a lawful world. -/
def ByNeed (law : Set (∀ q, R q)) : Program Q R A → Known R → A → Known R → Prop
  | .ret a, known, b, after => b = a ∧ after = known
  | .fail, _, _, _ => False
  | .choose p q, known, b, after => ByNeed law p known b after ∨ ByNeed law q known b after
  | .ask q k, known, b, after => ∃ r, (∀ s, known q = some s → s = r) ∧
      Possible law (learn known q r) ∧ ByNeed law (k r) (learn known q r) b after

variable {law more other : Set (∀ q, R q)} {p : Program Q R A} {known after : Known R} {a : A}

/-- **What was looked at is a reason.** Every world with these replies, lawful or not, gives the answer. -/
theorem ByNeed.holds (run : ByNeed law p known a after) {w : ∀ q, R q} (goes : Extends after w) :
    Extends known w ∧ Verdict.ok a ∈ observe (fixed w) p := by
  induction p generalizing known with
  | ret b =>
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨goes,by simp [observe]⟩
  | fail => exact run.elim
  | choose p q ip iq =>
    rw [observe,Multiset.mem_add]
    rcases run with run | run
    · exact ⟨(ip run).1,.inl (ip run).2⟩
    · exact ⟨(iq run).1,.inr (iq run).2⟩
  | ask q k ih =>
    obtain ⟨r,same,_,rest⟩ := run
    obtain ⟨old,hit⟩ := ih r rest
    obtain ⟨here,old⟩ := (extends_learn same).mp old
    exact ⟨old,by rw [observe_fixed_ask,here]; exact hit⟩

theorem ByNeed.possible (run : ByNeed law p known a after) (start : Possible law known) : Possible law after := by
  induction p generalizing known with
  | ret b => exact run.2 ▸ start
  | fail => exact run.elim
  | choose p q ip iq => exact run.elim (ip · start) (iq · start)
  | ask q k ih =>
    obtain ⟨r,_,left,rest⟩ := run
    exact ih r rest left

theorem byNeed_of_world {w : ∀ q, R q} (lawful : w ∈ law) (goes : Extends known w)
    (hit : Verdict.ok a ∈ observe (fixed w) p) : ∃ after, ByNeed law p known a after ∧ Extends after w := by
  induction p generalizing known with
  | ret b =>
    rw [observe,Multiset.mem_singleton] at hit
    exact ⟨known,⟨Verdict.ok.inj hit,rfl⟩,goes⟩
  | fail => simp [observe] at hit
  | choose p q ip iq =>
    rw [observe,Multiset.mem_add] at hit
    rcases hit with hit | hit
    · obtain ⟨after,run,on⟩ := ip goes hit
      exact ⟨after,.inl run,on⟩
    · obtain ⟨after,run,on⟩ := iq goes hit
      exact ⟨after,.inr run,on⟩
  | ask q k ih =>
    rw [observe_fixed_ask] at hit
    have same : ∀ s, known q = some s → s = w q := fun s hs => (goes q s hs).symm
    have on := (extends_learn same).mpr ⟨rfl,goes⟩
    obtain ⟨after,run,last⟩ := ih (w q) on hit
    exact ⟨after,⟨w q,same,⟨w,lawful,on⟩,run⟩,last⟩

/-- **The answers by need under a law are the answers in lawful worlds.** -/
theorem byNeed_iff (start : Possible law known) :
    (∃ after, ByNeed law p known a after) ↔
      ∃ w ∈ law, Extends known w ∧ Verdict.ok a ∈ observe (fixed w) p := by
  constructor
  · rintro ⟨after,run⟩
    obtain ⟨w,lawful,goes⟩ := run.possible start
    exact ⟨w,lawful,run.holds goes⟩
  · rintro ⟨w,lawful,goes,hit⟩
    obtain ⟨after,run,_⟩ := byNeed_of_world lawful goes hit
    exact ⟨after,run⟩

/-- **What an edit leaves standing.** An answer found under one law is an answer under another one, with the same reason,
if that reason is possible there. -/
theorem ByNeed.carry (run : ByNeed law p known a after) (still : Possible other after) :
    ByNeed other p known a after := by
  induction p generalizing known with
  | ret | fail => exact run
  | choose p q ip iq => exact run.imp ip iq
  | ask q k ih =>
    obtain ⟨r,same,_,rest⟩ := run
    obtain ⟨w,lawful,goes⟩ := still
    exact ⟨r,same,⟨w,lawful,(rest.holds goes).1⟩,ih r rest⟩

/-- **Tell, then run, or run, then tell.** Under a further law there are the same answers for the same reasons: those of
before whose reason is still possible. -/
theorem tell_before_or_after :
    ByNeed (law ∩ more) p known a after ∧ Possible (law ∩ more) known ↔
      ByNeed law p known a after ∧ Possible (law ∩ more) after := by
  constructor
  · rintro ⟨run,start⟩
    have last := run.possible start
    exact ⟨run.carry (last.imp fun _ h => ⟨h.1.1,h.2⟩),last⟩
  · rintro ⟨run,last⟩
    obtain ⟨w,lawful,goes⟩ := last
    exact ⟨run.carry ⟨w,lawful,goes⟩,w,lawful,(run.holds goes).1⟩

/-- An answer is decided by the laws if it is the only one by need, and that is: the only one in any lawful world. -/
theorem decided_iff (start : Possible law known) :
    (∀ b after, ByNeed law p known b after → b = a) ↔
      ∀ w ∈ law, Extends known w → ∀ b, Verdict.ok b ∈ observe (fixed w) p → b = a := by
  constructor
  · intro only w lawful goes b hit
    obtain ⟨after,run,_⟩ := byNeed_of_world lawful goes hit
    exact only b after run
  · intro only b after run
    obtain ⟨w,lawful,goes⟩ := run.possible start
    exact only w lawful (run.holds goes).1 b (run.holds goes).2

end Remembered

/-! ## Worlds that remember -/

/-- What was asked and replied, the latest first. -/
abbrev Past (R : Q → Type) := List (Σ q, R q)

/-- A world whose replies may depend on what has happened. -/
abbrev Responder (R : Q → Type) := Past R → ∀ q, R q

/-- The answers of a program beside a world that remembers. -/
def play (world : Responder R) : Program Q R A → Past R → Multiset A
  | .ret a, _ => {a}
  | .fail, _ => 0
  | .choose p q, past => play world p past + play world q past
  | .ask q k, past => play world (k (world past q)) (⟨q,world past q⟩ :: past)

/-- A world that does not look at the past is a fixed one. -/
theorem play_fixed (w : ∀ q, R q) (p : Program Q R A) (past : Past R) :
    (play (fun _ => w) p past).map Verdict.ok = observe (fixed w) p := by
  induction p generalizing past with
  | ret | fail => simp [play,observe]
  | choose p q ip iq => simp only [play,observe,Multiset.map_add,ip,iq]
  | ask q k ih => rw [observe_fixed_ask,play,ih]

theorem play_offered {s : Server R} {world : Responder R} (offered : ∀ past q, Verdict.ok (world past q) ∈ s q)
    {p : Program Q R A} {past : Past R} {a : A} (hit : a ∈ play world p past) : Verdict.ok a ∈ observe s p := by
  induction p generalizing past with
  | ret b => simpa [play,observe] using hit
  | fail => simp [play] at hit
  | choose p q ip iq =>
    rw [play,Multiset.mem_add] at hit
    rw [observe,Multiset.mem_add]
    exact hit.imp ip iq
  | ask q k ih =>
    rw [observe,Multiset.mem_bind]
    exact ⟨_,offered past q,ih _ hit⟩

theorem world_for_path {s : Server R} {p : Program Q R A} {a : A} (past : Past R) (base : Responder R)
    (offered : ∀ past q, Verdict.ok (base past q) ∈ s q) (ok : Verdict.ok a ∈ observe s p) :
    ∃ world : Responder R, (∀ past q, Verdict.ok (world past q) ∈ s q) ∧
      (∀ h : Past R, h.length < past.length → world h = base h) ∧ a ∈ play world p past := by
  classical
  induction p generalizing past base with
  | ret b => exact ⟨base,offered,fun _ _ => rfl,by simpa [play,observe] using ok⟩
  | fail => simp [observe] at ok
  | choose p q ip iq =>
    rw [observe,Multiset.mem_add] at ok
    rcases ok with ok | ok
    · obtain ⟨world,on,old,hit⟩ := ip past base offered ok
      exact ⟨world,on,old,by rw [play,Multiset.mem_add]; exact .inl hit⟩
    · obtain ⟨world,on,old,hit⟩ := iq past base offered ok
      exact ⟨world,on,old,by rw [play,Multiset.mem_add]; exact .inr hit⟩
  | ask q k ih =>
    rw [observe,Multiset.mem_bind] at ok
    obtain ⟨v,mem,ok⟩ := ok
    cases v with
    | waiting | bad => simp [dispatch] at ok
    | ok r =>
      let next : Responder R := Function.update base past (Function.update (base past) q r)
      have on : ∀ h i, Verdict.ok (next h i) ∈ s i := by
        intro h i
        by_cases now : h = past
        · subst now
          by_cases here : i = q
          · subst here
            simpa [next] using mem
          · simpa [next,Function.update_of_ne here] using offered h i
        · simpa [next,Function.update_of_ne now] using offered h i
      obtain ⟨world,offers,old,hit⟩ := ih r (⟨q,r⟩ :: past) next on ok
      have reply : world past q = r := by
        rw [old past (by simp)]
        simp [next]
      refine ⟨world,offers,fun h less => ?_,by rw [play,reply]; exact hit⟩
      rw [old h (less.trans (by simp))]
      exact Function.update_of_ne (fun eq => absurd less (by simp [eq])) _ _

/-- **Replies drawn anew at each use** are the replies of worlds that may answer differently each time. -/
theorem anew_iff {s : Server R} (offer : ∀ q, ∃ r, Verdict.ok r ∈ s q) (p : Program Q R A) (a : A) :
    Verdict.ok a ∈ observe s p ↔
      ∃ world : Responder R, (∀ past q, Verdict.ok (world past q) ∈ s q) ∧ a ∈ play world p [] := by
  constructor
  · intro ok
    choose base offered using offer
    obtain ⟨world,on,_,hit⟩ := world_for_path [] (fun _ => base) (fun _ => offered) ok
    exact ⟨world,on,hit⟩
  · rintro ⟨world,offered,hit⟩
    exact play_offered offered hit

/-- Something beside the program that keeps a state of its own: a space, a clock, a store. -/
structure Machine (R : Q → Type) where
  State : Type
  reply : State → ∀ q, R q
  next : State → Q → State

namespace Machine

variable (m : Machine R)

/-- Running with the state at hand. -/
def run : Program Q R A → m.State → Multiset A
  | .ret a, _ => {a}
  | .fail, _ => 0
  | .choose p q, now => run p now + run q now
  | .ask q k, now => run (k (m.reply now q)) (m.next now q)

/-- The state after a past. -/
def after (start : m.State) : Past R → m.State
  | [] => start
  | ⟨q,_⟩ :: past => m.next (after start past) q

/-- The world that such a thing is, seen from the program. -/
def world (start : m.State) : Responder R := fun past => m.reply (m.after start past)

/-- **Effects in worlds.** Running beside a state is playing against the world that it is. -/
theorem run_eq_play (start : m.State) (p : Program Q R A) (past : Past R) :
    m.run p (m.after start past) = play (m.world start) p past := by
  induction p generalizing past with
  | ret | fail => rfl
  | choose p q ip iq => rw [run,play,ip,iq]
  | ask q k ih => exact ih _ (⟨q,m.world start past q⟩ :: past)

end Machine

namespace Controls

inductive Action where | draft | send
  deriving DecidableEq

def twice : Program Unit (fun _ => Bool) Action :=
  .ask () fun x => .ask () fun y => .ret (if x = y then .draft else .send)

theorem constant_answers (f : Unit → Bool) :
    observe (fixed f) twice = {.ok .draft} := by
  simp [twice,fixed,observe,dispatch]

def both : Server (fun _ : Unit => Bool) := fun _ => {.ok true, .ok false}

theorem mixed :
    observe both twice = {.ok .draft, .ok .send, .ok .send, .ok .draft} := by
  simp [twice,both,observe,dispatch]
  exact Multiset.cons_swap ..

theorem missed : ¬ Nonempty (Reasons (fun a => PLift (a = .draft)) twice) := by
  intro h
  obtain ⟨w⟩ := (exact_reasons _ _).mp h both .send (by rw [mixed]; simp)
  cases w.down

/-- With remembered replies the two uses agree. -/
theorem never_mixed : Verdict.ok .send ∉ observe both (once (fun _ => none) twice) := by
  intro h
  obtain ⟨w,_,hit⟩ := (once_iff (fun _ => ⟨true,by simp [both]⟩) twice .send).mp h
  rw [constant_answers] at hit
  simp at hit

/-- A light that changes at each look. -/
def blinking : Machine (fun _ : Unit => Bool) := ⟨Bool,fun now _ => now,fun now _ => !now⟩

/-- No fixed world gives this answer, and a world that remembers does. -/
theorem moved : blinking.run twice true = {.send} ∧
    ∀ f : Unit → Bool, Verdict.ok .send ∉ observe (fixed f) twice :=
  ⟨rfl,fun f => by rw [constant_answers]; simp⟩

/-- Without a reply on offer the two readings differ, if the question is not needed for the answer. -/
theorem nothing_on_offer :
    Verdict.ok () ∈ observe (fun _ : Unit => (0 : Multiset (Verdict Bool)))
      (once (fun _ => none) (.choose (.ret ()) (.ask () fun _ => .ret ()))) ∧
    ¬ ∃ w : Unit → Bool, ∀ q, Verdict.ok (w q) ∈ (0 : Multiset (Verdict Bool)) := by
  constructor
  · simp [once,observe]
  · rintro ⟨w,h⟩
    simpa using h ()

end Controls

end Mettapedia.Languages.MeTTa.Relay.AllResults
