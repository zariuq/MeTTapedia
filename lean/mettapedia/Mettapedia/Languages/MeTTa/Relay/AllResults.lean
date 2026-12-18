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
    ∃ f : ∀ q, R q, (∀ i ∈ past, f i = base i) ∧ Verdict.ok a ∈ observe (fixed f) p := by
  classical
  induction p generalizing past base with
  | ret => exact ⟨base,fun _ _ => rfl,ok⟩
  | fail => exact ⟨base,fun _ _ => rfl,ok⟩
  | choose p q ip iq =>
    rw [observe,Multiset.mem_add] at ok
    rcases ok with hp | hq
    · obtain ⟨f,same,hit⟩ := ip base fresh.1 hp
      exact ⟨f,same,by rw [observe,Multiset.mem_add]; exact .inl hit⟩
    · obtain ⟨f,same,hit⟩ := iq base fresh.2 hq
      exact ⟨f,same,by rw [observe,Multiset.mem_add]; exact .inr hit⟩
  | ask q k ih =>
    rw [observe,Multiset.mem_bind] at ok
    obtain ⟨v,_,hit⟩ := ok
    cases v with
    | waiting | bad => simp [dispatch] at hit
    | ok r =>
      obtain ⟨f,same,answer⟩ := ih r (Function.update base q r) (fresh.2 r) hit
      refine ⟨f,?_,?_⟩
      · intro i mem
        exact (same i (List.mem_cons_of_mem q mem)).trans
          (Function.update_of_ne (show i ≠ q from fun eq => fresh.1 (eq ▸ mem)) _ _)
      · have chose : f q = r := by simpa using same q (List.mem_cons_self ..)
        rw [observe,Multiset.mem_bind]
        exact ⟨.ok r,by simp [fixed,chose],answer⟩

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

end Controls

end Mettapedia.Languages.MeTTa.Relay.AllResults
