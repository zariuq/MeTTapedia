module

public import Mettapedia.Languages.MeTTa.Relay.Consultation
public import Mettapedia.Languages.MeTTa.Relay.Readiness

/-!
# A path is not a decision procedure

Review observes only the past part of a dependent program. A number counts
successful interactions, both decisions and replies. The menus along this
path can be reconstructed for a new policy. They are mathematical inputs
to a later test, not part of the stored transcript.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Adaptive

open Handler Channel Consultation Readiness
open Mettapedia.CategoryTheory.SelectionUnderSubstitution

variable {Q A B W : Type} {R : Q → Type}

inductive Event (W : Type) (R : Q → Type) where
  | chose (site : ℕ) (left : Bool)
  | read (entry : Entry ℕ W R)

def Event.erase : Event W R → Journal.Event R
  | .chose _ true => .left
  | .chose _ false => .right
  | .read e => e.event

abbrev Menu (R : Q → Type) (A : Type) := Bool → Program Q R A
abbrev Choice (R : Q → Type) (A : Type) := Menu R A × Bool

def menu (l r : Program Q R A) : Menu R A := fun side => if side then l else r

section Review

variable [DecidableEq Q] [∀ q, DecidableEq (R q)] (decode : Decoder W R)

def review : ℕ → Program Q R A → List (Event W R) →
    Option (Program Q R A × List (Choice R A))
  | _, p, [] => some (p, [])
  | i, .choose l r, .chose j b :: es =>
    if i = j then
      (review (i+1) (menu l r b) es).map fun (t, xs) => (t, (menu l r,b) :: xs)
    else none
  | i, .ask q k, .read e :: es =>
    if h : e.question = q then
      if i = e.site ∧ decode e.question e.message.payload = .ok e.answer then
        review (i+1) (k (h ▸ e.answer)) es
      else none
    else none
  | _, _, _ :: _ => none

def audit (policy : Menu R A → Option Bool) (xs : List (Choice R A)) : Prop :=
  ∀ c ∈ xs, policy c.1 = some c.2

theorem suffix {p t : Program Q R A} {es : List (Event W R)}
    {xs : List (Choice R A)} {i : ℕ} (ok : review decode i p es = some (t,xs))
    (more : Journal.Tape R) :
    Journal.replay p (es.map Event.erase ++ more) = Journal.replay t more := by
  induction es generalizing p i xs with
  | nil => simp [review] at ok; rw [ok.1]; rfl
  | cons e es ih =>
    cases e <;> cases p <;> try contradiction
    · rename_i j b l r
      simp only [review] at ok
      split at ok
      · simp only [Option.map_eq_some_iff] at ok
        obtain ⟨⟨u,ys⟩, tail, eq⟩ := ok
        cases eq
        cases b <;> exact ih tail
      · contradiction
    · rename_i e q k
      rcases e with ⟨j,a,d,v⟩
      simp only [review] at ok
      split at ok
      · rename_i h
        subst a
        split at ok
        · simpa [Journal.replay, Event.erase, Entry.event] using ih ok
        · contradiction
      · contradiction

/-- Replaying the stored prefix through any further computation needs
no new choices. Whether a strategy would *make* them is a separate test. -/
theorem continued (f : A → Program Q R B)
    {p t : Program Q R A} {es : List (Event W R)}
    {xs : List (Choice R A)} {i : ℕ} (ok : review decode i p es = some (t,xs)) :
    review decode i (continueWith f p) es =
      some (continueWith f t, xs.map (fun c => (extend c.1 f, c.2))) := by
  induction es generalizing p i xs with
  | nil => simp [review] at ok; simp [review,ok]
  | cons e es ih =>
    cases e <;> cases p <;> try contradiction
    · rename_i j b l r
      simp only [review] at ok
      split at ok
      · rename_i h
        simp only [Option.map_eq_some_iff] at ok
        obtain ⟨⟨u,ys⟩, tail, eq⟩ := ok
        cases eq
        have push : menu (continueWith f l) (continueWith f r) = extend (menu l r) f := by
          funext z; cases z <;> rfl
        simp only [review, ← h, ↓reduceIte, continueWith, push, List.map_cons]
        rw [show extend (menu l r) f b = continueWith f (menu l r b) from rfl, ih tail]
        rfl
      · contradiction
    · simp only [review] at ok
      simp only [review, continueWith]
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      simp_all

/-- A new entry visits the next actual ordinal. Nothing issues or
consumes a second offer for any earlier decision or reply. -/
theorem append {p t : Program Q R A} {es : List (Event W R)}
    {xs : List (Choice R A)} {i : ℕ} (ok : review decode i p es = some (t,xs))
    (more : List (Event W R)) :
    review decode i p (es ++ more) =
      (review decode (i + es.length) t more).map fun (r, ys) => (r, xs ++ ys) := by
  induction es generalizing p i xs with
  | nil =>
    simp [review] at ok
    simp [ok]
  | cons e es ih =>
    cases e <;> cases p <;> try contradiction
    · simp only [review] at ok
      split at ok
      · rename_i h
        simp only [Option.map_eq_some_iff] at ok
        obtain ⟨⟨u,ys⟩, tail, eq⟩ := ok
        cases eq
        simp [review, ← h, ih tail, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
      · contradiction
    · simp only [review] at ok
      simp only [List.cons_append, review, List.length_cons]
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      simp_all [Nat.add_assoc, Nat.add_comm 1]

open Mettapedia.Machines.VersionedValidation.DeferredStep
open Mettapedia.CognitiveArchitecture.GodelClaw.GateChain

/-- A successful release at the current question extends the same
audited prefix. It needs no permissions from unchosen alternatives. -/
theorem published {D : Type} [DecidableEq D] {gates : D → List (Gate (ℕ × Q))}
    {p : Program Q R A} {es : List (Event W R)} {xs : List (Choice R A)}
    {q : Q} {k : R q → Program Q R A} {i : ℕ}
    (cut : review decode i p es = some (.ask q k,xs))
    (offer : Selection decode gates (i + es.length) q)
    {now : D} {s t : State (Cell W)} {e : Entry ℕ W R}
    (later : Later offer.before s) (won : offer.release now s = some (e,t)) :
    chainAllows (gates now) (i + es.length, q) = true ∧
    ∃ r, decode q offer.message.payload = .ok r ∧
      review decode i p (es ++ [Event.read e]) = some (k r,xs) ∧
      ∀ tail, Journal.replay p ((es ++ [Event.read e]).map Event.erase ++ tail) =
        Journal.replay (k r) tail := by
  obtain ⟨permission,_,r,recorded,hr⟩ := offer.received later won
  have step : review decode i p (es ++ [Event.read e]) = some (k r,xs) := by
    rw [append decode cut, recorded]
    simp [review, hr]
  exact ⟨permission,r,hr,step,suffix decode step⟩

end Review

/-- Exactly the independent tests required before *any* continuation
can be attached. Necessity uses only globally uniform postprocessors;
one failing site is enough to falsify the audit. -/
theorem reuse_iff (s : Selector (Program Q R) Bool (Option Bool))
    (xs : List (Choice R A)) :
    (∀ {X : Type} (f : A → Program Q R X),
        audit s (xs.map (fun c => (extend c.1 f, c.2)))) ↔
      ∀ c ∈ xs, Safe @s c.1 (some c.2) := by
  constructor
  · intro h c hc X f
    exact h f _ (List.mem_map_of_mem hc)
  · intro h X f row hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact h c hc f

theorem readiness_iff (xs : List (Choice R A)) :
    (∀ {X : Type} (f : A → Program Q R X),
        audit (fun m => some (prefer m)) (xs.map (fun c => (extend c.1 f, c.2)))) ↔
      ∀ c ∈ xs, ready (c.1 false) = none ∧ c.2 = true := by
  rw [reuse_iff (fun {_} m => some (prefer m))]
  constructor
  · intro h c hc
    exact (safe_iff ..).mp (fun f => Option.some.inj (h c hc f))
  · intro h c hc X f
    exact congrArg some ((safe_iff ..).mpr (h c hc) f)

namespace Controls

local instance (n : ℕ) : DecidableEq (Evidence n) := inferInstanceAs (DecidableEq (Fin (n+1)))

def ranking : Menu Evidence ℕ → Option Bool := fun m => some (prefer m)

def receipt : Entry ℕ ℕ Evidence := ⟨1,1,⟨7,0⟩,⟨0,by decide⟩⟩

def waiting : Program ℕ Evidence ℕ := .ask 1 (fun a => .ret a.val)

def data : List (Event ℕ Evidence) := [.chose 0 true,.read receipt]

/-- Only the unused arm changes. Every later replay is preserved,
yet the original choice of the left arm is no longer recommended. -/
theorem sibling :
    let run := review (Channel.Controls.decode false) 0 (A := ℕ)
    let old := menu waiting .fail
    let new := menu waiting (.ret 1)
    run (.choose waiting .fail) data = some (.ret 0,[(old,true)]) ∧
    run (.choose waiting (.ret 1)) data = some (.ret 0,[(new,true)]) ∧
    audit ranking [(old,true)] ∧ ¬ audit ranking [(new,true)] := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> simp [audit,ranking,prefer,menu,ready]

theorem graft :
    let m : Menu Evidence ℕ := menu waiting (.ret 1)
    prefer m = false ∧ prefer (extend m (fun _ => waiting)) = true ∧
      prefer (extend m (fun n => .ret (n+1))) = false := by
  exact ⟨rfl,rfl,rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.Relay.Adaptive
