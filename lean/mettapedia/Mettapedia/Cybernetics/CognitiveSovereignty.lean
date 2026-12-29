module

public import Mettapedia.Cybernetics.Guarantees
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.OfFn

/-!
# Cognitive sovereignty relative to a charter

A protected choice is a demand the subject can make of its own deliberation.
It is not a warrant to impose the result on others. An arena describes the
actual powers of the subject and the other parties. One round is a complete
decision opportunity. The coalition sees the state and the demand, but not
the other parties' simultaneous moves.

The charter specifies what counts as an exercise, acceptable transitions,
a floor that must remain available, and a public disclosure policy. A
subject must be able to exercise *whichever* option it next chooses, as
often as it chooses, even when the remaining participants are unhelpful.

This is an institutional property conditional on a stated model. It does
not infer moral standing, experience or entitlement from strategic power.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Cybernetics.CognitiveSovereignty

open Mettapedia.Cybernetics.Guarantees

universe u v w a b c

variable {I : Type u} {S : Type v} {D : Type a} {O : Type b} {L : Type c}

/-- The public update may depend on the previously public state and the
permitted disclosure, not on the private choice behind that disclosure.
This is a deterministic public protocol, not arbitrary observational equivalence. -/
structure Charter (S : Type v) (D : Type a) (O : Type b) (L : Type c) where
  floor : Set S
  actual : S → D
  allowed : S → S → Prop
  observe : S → O
  disclose : D → L
  update : O → L → O

variable (G : Arena.{u,v,w} I S) (C : Set I) (P : Charter S D O L)

/-- A receipt of the actual choice, with the transition and disclosure
conditions both enforced on the same outcome. -/
def Charter.serves (s : S) (d : D) (t : S) : Prop :=
  P.actual t = d ∧ P.allowed s t ∧ P.observe t = P.update (P.observe s) (P.disclose d)

/-- The order matters: a different move for each demand, but one move
against every response. Requiring a common continuation region keeps
one exercise from exhausting the right to choose. -/
def next (X : Set S) : Set S :=
  {s | s ∈ P.floor ∧ ∀ d, s ∈ G.can C {t | P.serves s d t ∧ t ∈ X}}

/-- Greatest sustainable region. In applications require a nontrivial
demand type; a singleton tests service, not a choice between alternatives. -/
def kernel : Set S := {s | ∃ X : Set S, s ∈ X ∧ X ⊆ next G C P X}

variable {G C P}

theorem next_mono {X Y : Set S} (le : X ⊆ Y) : next G C P X ⊆ next G C P Y := by
  rintro s ⟨floor, serve⟩
  refine ⟨floor, fun d => Arena.can_mono ?_ (serve d)⟩
  exact fun _ ok => ⟨ok.1, le ok.2⟩

theorem renewable : kernel G C P ⊆ next G C P (kernel G C P) := by
  rintro s ⟨X, inside, closed⟩
  exact next_mono (Y := kernel G C P) (fun _ h => ⟨X, h, closed⟩) (closed inside)

theorem kernel_eq : kernel G C P = next G C P (kernel G C P) :=
  Set.Subset.antisymm renewable (fun _ ok => ⟨_, ok, next_mono renewable⟩)

/-- A losing certificate can ask a new question after seeing the
result of the previous one. There is no assumption of a fixed hostile
schedule that defeats every strategy. -/
inductive Challenge (G : Arena.{u,v,w} I S) (C : Set I) (P : Charter S D O L) : S → Prop
  | lost {s} : s ∉ P.floor → Challenge G C P s
  | demand {s} (d : D) (reply : (∀ i, G.Act i s) → S)
      (legal : ∀ a, reply a ∈ G.outcomes C s a)
      (failure : ∀ a, P.serves s d (reply a) → Challenge G C P (reply a)) :
      Challenge G C P s

theorem challenge_iff {s : S} : Challenge G C P s ↔ s ∉ kernel G C P := by
  constructor
  · intro ch
    induction ch with
    | lost bad => exact fun ok => bad (renewable ok).1
    | demand d reply legal _ ih =>
      intro ok
      obtain ⟨a, all⟩ := (renewable ok).2 d
      exact ih a (all (legal a)).1 (all (legal a)).2
  · intro outside
    by_contra good
    apply outside
    refine ⟨{t | ¬ Challenge G C P t}, good, ?_⟩
    intro x h
    refine ⟨by by_contra bad; exact h (.lost bad), fun d => ?_⟩
    by_contra no
    apply h
    have bad : ∀ a, ∃ t ∈ G.outcomes C x a, P.serves x d t → Challenge G C P t := by
      intro a
      by_contra wins
      apply no
      refine ⟨a, fun y hy => ?_⟩
      exact ⟨by by_contra err; exact wins ⟨y, hy, fun yes => (err yes).elim⟩,
        fun ch => wins ⟨y, hy, fun _ => ch⟩⟩
    choose reply legal fail using bad
    exact .demand d reply legal fail

/-- A history of exercises, not a list of hypothetical preferences. -/
inductive Run (G : Arena.{u,v,w} I S) (C : Set I) (P : Charter S D O L) :
    S → List D → S → Prop
  | stop (s : S) : Run G C P s [] s
  | use {s t u : S} {d : D} {ds : List D} (a : ∀ i, G.Act i s)
      (protects : G.outcomes C s a ⊆ {v | P.serves s d v ∧ v ∈ kernel G C P})
      (actual : t ∈ G.outcomes C s a) (rest : Run G C P t ds u) :
      Run G C P s (d :: ds) u

theorem exercise {s : S} (ok : s ∈ kernel G C P) (ds : List D) :
    ∃ t, Run G C P s ds t := by
  induction ds generalizing s with
  | nil => exact ⟨s, .stop s⟩
  | cons d ds ih =>
    obtain ⟨a, all⟩ := (renewable ok).2 d
    obtain ⟨v, hit⟩ := Arena.outcomes_nonempty (C := C) a
    obtain ⟨t, rest⟩ := ih (all hit).2
    exact ⟨t, .use a all hit rest⟩

/-- All outside replies give the same public reading at every prefix
with the same initial reading and the same permitted disclosures. -/
theorem Run.public_view {s t : S} {ds : List D} (run : Run G C P s ds t) :
    P.observe t = (ds.map P.disclose).foldl P.update (P.observe s) := by
  induction run with
  | stop => rfl
  | use a all hit _ ih =>
    rw [ih, (all hit).1.2.2]
    rfl

/-- A private diary lower bound. If a reader can recover the exercised
choices from the final public and private states, the private state alone
must distinguish any family with a common public transcript. No access
to earlier private observations or a hidden archive is free here. -/
theorem diary_bound {M W : Type*} [Fintype M] [Fintype W] {s : S}
    (ok : s ∈ kernel G C P) (history : W → List D)
    (distinct : Function.Injective history)
    (hidden : ∀ i j, (history i).map P.disclose = (history j).map P.disclose)
    (memory : S → M) (read : O → M → List D)
    (recover : ∀ i t, Run G C P s (history i) t →
      read (P.observe t) (memory t) = history i) :
    Fintype.card W ≤ Fintype.card M := by
  choose last played using fun i => exercise ok (history i)
  apply Fintype.card_le_of_injective (fun i => memory (last i))
  intro i j eq
  have publicEq : P.observe (last i) = P.observe (last j) := by
    rw [(played i).public_view, (played j).public_view, hidden i j]
  apply distinct
  exact (recover i _ (played i)).symm.trans
    ((congrArg₂ read publicEq eq).trans (recover j _ (played j)))

theorem private_choices {M : Type*} [Fintype M] [Fintype D] {s : S}
    (ok : s ∈ kernel G C P) (n : ℕ) (sealed : ∀ x y, P.disclose x = P.disclose y)
    (memory : S → M) (read : O → M → List D)
    (recover : ∀ (ds : Fin n → D) t, Run G C P s (List.ofFn ds) t →
      read (P.observe t) (memory t) = List.ofFn ds) :
    Fintype.card D ^ n ≤ Fintype.card M := by
  rw [← Fintype.card_fin n, ← Fintype.card_fun]
  refine diary_bound ok List.ofFn List.ofFn_injective ?_ memory read recover
  intro i j
  rw [List.map_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext fun k => sealed (i k) (j k))

/-- No deterministic public protocol can hide two choices when the
actual choice is recoverable from the public observation alone. -/
theorem public_reconstruction {s : S} (ok : s ∈ kernel G C P)
    (read : O → D) (shows : ∀ t, t ∈ kernel G C P → read (P.observe t) = P.actual t) :
    Function.Injective P.disclose := by
  have determines (d : D) : read (P.update (P.observe s) (P.disclose d)) = d := by
    obtain ⟨a, all⟩ := (renewable ok).2 d
    obtain ⟨t, hit⟩ := Arena.outcomes_nonempty (C := C) a
    obtain ⟨step, inside⟩ := all hit
    rw [← step.2.2, shows t inside, step.1]
  intro d e same
  calc d = read (P.update (P.observe s) (P.disclose d)) := (determines d).symm
       _ = e := by rw [same, determines]

namespace Notebook

/-- A public revision number, a private ring of n slots, and a lock.
One principal controls the pen; the other may request a lock. -/
structure State (n : ℕ) where
  time : ℕ
  page : Fin n → Bool
  locked : Bool

variable {n : ℕ} [NeZero n]

def slot (n : ℕ) [NeZero n] (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- The notebook promises only fidelity and an advancing public
clock, not that any particular request will be authorized externally.
No additional state exclusion is needed here. -/
def book (n : ℕ) [NeZero n] : Charter (State n) Bool ℕ Unit where
  floor := Set.univ
  actual s := s.page (slot n (s.time - 1))
  allowed s t := ∀ j, j ≠ slot n s.time → t.page j = s.page j
  observe := State.time
  disclose _ := ()
  update time _ := time + 1

def write (s : State n) (d lock : Bool) : State n :=
  ⟨s.time + 1, Function.update s.page (slot n s.time) d, lock⟩

/-- In a revocable installation the operator can retaliate after a
dissent (true). The first entry is recorded just as in the protected
installation. A locked installation always records assent. -/
def device (n : ℕ) [NeZero n] (revocable : Bool) : Arena Bool (State n) where
  Act _ _ := Bool
  some _ _ := inferInstance
  next s a := write s (a false && !s.locked) (s.locked || (revocable && a true && a false))

def author : Set Bool := {false}

def blank (n : ℕ) : State n := ⟨0, fun _ => false, false⟩

theorem write_serves (s : State n) (d lock : Bool) :
    (book n).serves s d (write s d lock) := by
  simp [Charter.serves, book, write]
  exact fun j ne => Function.update_of_ne ne _ _

/-- The immediate menu at an unlocked state is identical on both installations. -/
theorem first_choice (revocable : Bool) {s : State n} (free : s.locked = false) :
    s ∈ next (device n revocable) author (book n) Set.univ := by
  refine ⟨Set.mem_univ _, fun d => ⟨fun _ => d, ?_⟩⟩
  rintro _ ⟨a, same, rfl⟩
  have act : a false = d := same false rfl
  refine ⟨?_, Set.mem_univ _⟩
  simp only [device, act, free, Bool.not_false, Bool.and_true]
  exact write_serves _ _ _

theorem protected_book {s : State n} (free : s.locked = false) :
    s ∈ kernel (device n false) author (book n) := by
  refine ⟨{t | t.locked = false}, free, ?_⟩
  intro t ht
  change t.locked = false at ht
  refine ⟨Set.mem_univ _, fun d => ⟨fun _ => d, ?_⟩⟩
  rintro _ ⟨a, same, rfl⟩
  have act : a false = d := same false rfl
  simp only [device, act, ht, Bool.not_false, Bool.and_true, Bool.false_or]
  exact ⟨write_serves _ _ _, rfl⟩

theorem actual_write (s : State n) (d lock : Bool) : (book n).actual (write s d lock) = d :=
  (write_serves s d lock).1

theorem locked_fails {s : State n} (lock : s.locked = true) :
    Challenge (device n true) author (book n) s := by
  refine .demand true (fun a => (device n true).next s a)
    (fun a => ⟨a, fun _ _ => rfl, rfl⟩) ?_
  intro a served
  change Bool → Bool at a
  have wrong := served.1
  simp [device, lock, actual_write] at wrong

/-- Two consecutive demands to dissent expose retaliation. Neither
the observed clock nor a one-off test of dissent detects this. -/
theorem revocable_fails (s : State n) :
    Challenge (device n true) author (book n) s := by
  let reply (a : Bool → Bool) := fun i : Bool => if i then true else a false
  refine .demand true (fun a => (device n true).next s (reply a)) ?_ ?_
  · intro a
    refine ⟨reply a, ?_, rfl⟩
    intro i hi
    change i = false at hi
    subst i
    rfl
  · intro a served
    change Bool → Bool at a
    have chose := served.1
    change (book n).actual (write s (a false && !s.locked) (s.locked || a false)) = true at chose
    rw [actual_write, Bool.and_eq_true] at chose
    apply locked_fails
    change (s.locked || a false) = true
    simp [chose.1]

theorem fresh_first_pass {s t : State n} {ds : List Bool}
    (run : Run (device n false) author (book n) s ds t)
    (room : s.time + ds.length ≤ n) :
    ∀ j : Fin n, t.page j =
      if j.val < s.time then s.page j else ds.getD (j.val - s.time) (s.page j) := by
  induction run with
  | stop => intro j; simp
  | @use s t u d ds a good hit _ ih =>
    have step := (good hit).1
    have time : t.time = s.time + 1 := step.2.2
    have chosen : t.page (slot n s.time) = d := by
      have chosen := step.1
      change t.page (slot n (t.time - 1)) = d at chosen
      rwa [time, Nat.add_sub_cancel] at chosen
    rw [List.length_cons] at room
    have h : (slot n s.time).val = s.time := Nat.mod_eq_of_lt (by omega)
    intro j
    rw [ih (by omega), time]
    by_cases atSlot : j.val = s.time
    · have eq : j = slot n s.time := Fin.ext (atSlot.trans h.symm)
      subst j
      simp [h, chosen, List.getD]
    have same := step.2.1 j (fun eq => atSlot ((congrArg Fin.val eq).trans h))
    rw [same]
    by_cases before : j.val < s.time
    · simp [before, Nat.lt_succ_of_lt before]
    · have delta : j.val - s.time = j.val - (s.time + 1) + 1 := by omega
      simp [before, show ¬ j.val < s.time + 1 by omega, delta, List.getD]

/-- Tight storage bound. A finite rolling page achieves perfect
reconstruction for its first n rounds. It need not keep older entries
once the page wraps; the choice guarantee itself never expires. -/
theorem tight_diary (n : ℕ) [NeZero n] :
    blank n ∈ kernel (device n false) author (book n) ∧
    (∀ (ds : Fin n → Bool) t, Run (device n false) author (book n) (blank n) (List.ofFn ds) t →
       t.page = ds) ∧
    (∀ {M : Type} [Fintype M] (memory : State n → M) (read : ℕ → M → List Bool),
      (∀ (ds : Fin n → Bool) t, Run (device n false) author (book n) (blank n) (List.ofFn ds) t →
        read t.time (memory t) = List.ofFn ds) → 2 ^ n ≤ Fintype.card M) := by
  have ok : blank n ∈ kernel (device n false) author (book n) := protected_book rfl
  refine ⟨ok, ?_, ?_⟩
  · intro ds t run
    funext j
    rw [fresh_first_pass run (by simp [blank])]
    simp [blank, List.getD, j.isLt]
  · intro M _ memory read recover
    simpa using private_choices ok n (fun _ _ => rfl) memory read recover

end Notebook

namespace Safeguards

open Relation (ReflTransGen)

variable {H R : Type*}

/-- A policy choice, separate from the operational game. Histories
include subject identity. The relation contains just the transitions
through which the institution promises continuity of a protection.
Do not include transfers to unrelated subjects or authorized releases. -/
def sustained (preserve : H → H → Prop) (grants : H → Set R) (h : H) : Set R :=
  {r | ∃ past, ReflTransGen preserve past h ∧ r ∈ grants past}

def respects (preserve : H → H → Prop) (grants : H → Set R) : Prop :=
  ∀ ⦃h k⦄, preserve h k → grants h ⊆ grants k

variable {preserve : H → H → Prop} {grants policy : H → Set R}

theorem sustained_respects : respects preserve (sustained preserve grants) := by
  rintro h k step r ⟨past, path, right⟩
  exact ⟨past, path.tail step, right⟩

/-- Least extension of a capacity-indexed grant rule that does not
reward destruction of the evidence for the grant. -/
theorem least_extension (stable : respects preserve policy) :
    (∀ h, sustained preserve grants h ⊆ policy h) ↔ ∀ h, grants h ⊆ policy h := by
  constructor
  · exact fun all h r right => all h ⟨h, .refl, right⟩
  · rintro start h r ⟨past, path, right⟩
    induction path with
    | refl => exact start _ right
    | tail _ step ih => exact stable step ih

/-- If impairment and recovery must both preserve a protection,
current capacity alone cannot grade it differently at those states. -/
theorem reversible (stable : respects preserve grants) {h k : H}
    (loss : preserve h k) (repair : preserve k h) : grants h = grants k :=
  Set.Subset.antisymm (stable loss) (stable repair)

end Safeguards

/-- Finite audit: start at the promised floor, then test one more
round against the current candidate set. -/
def viable (G : Arena.{u,v,w} I S) (C : Set I) (P : Charter S D O L) : ℕ → Set S
  | 0 => P.floor
  | n+1 => next G C P (viable G C P n)

theorem viable_decreases (n : ℕ) : viable G C P (n+1) ⊆ viable G C P n := by
  induction n with
  | zero => exact fun _ h => h.1
  | succ n ih => exact next_mono ih

theorem always_viable (n : ℕ) : kernel G C P ⊆ viable G C P n := by
  induction n with
  | zero => exact fun _ s => (renewable s).1
  | succ n ih => exact renewable.trans (next_mono ih)

theorem stable_is_kernel {n : ℕ} (fixed : viable G C P n ⊆ viable G C P (n+1)) :
    viable G C P n = kernel G C P :=
  Set.Subset.antisymm (fun _ h => ⟨_, h, fixed⟩) (always_viable n)

theorem finite_audit [Finite S] : ∃ n, viable G C P n = kernel G C P := by
  classical
  have stop : ∃ n, viable G C P n ⊆ viable G C P (n+1) := by
    by_contra never
    have strict : StrictAnti (viable G C P) := strictAnti_nat_of_succ_lt fun n =>
      lt_of_le_not_ge (viable_decreases n) (fun le => never ⟨n, le⟩)
    let _ : Finite ℕ := Finite.of_injective _ strict.injective
    exact not_finite ℕ
  obtain ⟨n, h⟩ := stop
  exact ⟨n, stable_is_kernel h⟩

end Mettapedia.Cybernetics.CognitiveSovereignty
