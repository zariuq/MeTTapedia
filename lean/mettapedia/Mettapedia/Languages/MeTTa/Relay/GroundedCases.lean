module

public import Mettapedia.Languages.MeTTa.Relay.RetainedAnswers
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

/-!
# Interpreting a closed family by literal values

Constructor names have a meaning in a separately given carrier of
host values. Restrict a dependent computation on those values to its
constructor methods. When does this work in both directions?

Two tests suffice, even for an infinite signature. Recovering a
constructor from every value tests coverage. Returning its name from
each method tests separation. A provisional elimination on the values
seen so far only answers a weaker question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.GroundedCases

variable {Tag Value : Type} (denote : Tag → Value)

abbrev Methods (P : Value → Type) := ∀ i, P (denote i)

def restrict (P : Value → Type) (h : ∀ a, P a) : Methods denote P :=
  fun i => h (denote i)

def Exact : Prop :=
  ∀ P : Value → Type, Function.Bijective (restrict denote P)

def Recoverable : Prop :=
  ∃ h : Value → Tag, Function.LeftInverse h denote

def Covered : Prop :=
  Nonempty (∀ a, {i // denote i = a})

theorem tests (ok : Exact denote) : Recoverable denote ∧ Covered denote := by
  obtain ⟨h, same⟩ := (ok (fun _ => Tag)).2 (fun i => i)
  obtain ⟨k, _⟩ := (ok (fun a => {i // denote i = a})).2 (fun i => ⟨i,rfl⟩)
  exact ⟨⟨h,fun i => congrFun same i⟩,⟨k⟩⟩

theorem sufficient (test : Recoverable denote ∧ Covered denote) :
    Function.Bijective denote := by
  obtain ⟨⟨_,left⟩,⟨h⟩⟩ := test
  exact ⟨left.injective, fun a => ⟨_, (h a).property⟩⟩

variable (e : Tag ≃ Value)

/-- Reindex along the actual representation. Transport matters for
a motive whose result type depends on the selected value. -/
def eliminate (P : Value → Type) (arms : Methods e P) (a : Value) : P a :=
  (e.apply_symm_apply a) ▸ arms (e.symm a)

theorem at_constructor (P : Value → Type) (arms : Methods e P) (i : Tag) :
    eliminate e P arms (e i) = arms i := by
  have along (j : Tag) (same : j = i) :
      (congrArg e same ▸ arms j : P (e i)) = arms i := by
    subst j
    rfl
  exact along _ (e.symm_apply_apply i)

def methodEquiv (P : Value → Type) : (∀ a, P a) ≃ Methods e P where
  toFun := restrict e P
  invFun := eliminate e P
  left_inv h := by
    funext a
    obtain ⟨i,rfl⟩ := e.surjective a
    exact at_constructor e P _ i
  right_inv arms := funext (at_constructor e P arms)

theorem criterion : Exact denote ↔ Function.Bijective denote := by
  refine ⟨fun h => sufficient denote (tests denote h), ?_⟩
  intro both P
  exact (methodEquiv (Equiv.ofBijective denote both) P).bijective

theorem two_tests : Exact denote ↔ Recoverable denote ∧ Covered denote :=
  ⟨tests denote, fun h => (criterion denote).mpr (sufficient denote h)⟩

/-- A translated family may have a different context, result and
constructor order. Pointwise agreement on the translated methods is
necessary and sufficient for agreement on every input. -/
theorem substitute {Γ Δ Other : Type} (σ : Δ → Γ) (P : Γ → Value → Type)
    (Q : Δ → Value → Type) (map : ∀ δ v, P (σ δ) v → Q δ v)
    (arms : ∀ γ, Methods e (P γ)) (f : Other ≃ Value)
    (next : ∀ δ, Methods f (Q δ)) :
    (∀ δ v, map δ v (eliminate e (P (σ δ)) (arms (σ δ)) v) =
        eliminate f (Q δ) (next δ) v) ↔
      ∀ δ i, map δ (e i) (arms (σ δ) i) = eliminate f (Q δ) (next δ) (e i) := by
  constructor
  · intro all δ i
    simpa only [at_constructor] using all δ (e i)
  · intro all δ v
    obtain ⟨i,rfl⟩ := e.surjective v
    rw [at_constructor]
    exact all δ i

/-- Two different constructors with the same literal can prescribe
different methods. Missing a literal prevents a total decoding. -/
theorem conflated {i j : Tag} (different : i ≠ j) (same : denote i = denote j) :
    ¬ Exact denote :=
  fun ok => different (((criterion denote).mp ok).1 same)

theorem absent (a : Value) (missing : ∀ i, denote i ≠ a) : ¬ Exact denote := by
  intro ok
  obtain ⟨i,eq⟩ := ((criterion denote).mp ok).2 a
  exact missing i eq

theorem two_values (tag : Fin 2 → Bool) : Exact tag ↔ tag 0 ≠ tag 1 := by
  rw [criterion, Fintype.bijective_iff_injective_and_card]
  constructor
  · intro h eq
    exact (by decide : (0 : Fin 2) ≠ 1) (h.1 eq)
  · intro distinct
    refine ⟨?_, by simp⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [distinct, distinct.symm]

section Retained

open Handler AllResults RetainedAnswers

variable {Q A : Type} {R : Q → Type} (known : Known R)

/-- An unanswered guard stores its entire body. It has not yet
inspected any later request, even one whose answer is already known. -/
def retain : Program Q R Value → Program Q R Value
  | .ret a => .ret a
  | .fail => .fail
  | .choose p q => .choose (retain p) (retain q)
  | .ask q k => match known q with
    | none => .ask q k
    | some a => retain (k a)

/-- Structural leaves include the continuations at *all* possible
replies. For the residual program this records exactly the arms
still present in the code, including branches that may never fire. -/
def Leaves : Program Q R Value → Value → Prop
  | .ret a, b => b = a
  | .fail, _ => False
  | .choose p q, b => Leaves p b ∨ Leaves q b
  | .ask _ k, b => ∃ a, Leaves (k a) b

theorem same_code (g : Program Q R Value) (left right : Value → Program Q R A) :
    continueWith left g = continueWith right g ↔
      ∀ a, Leaves g a → left a = right a := by
  induction g with
  | ret a => simp [continueWith, Leaves]
  | fail => simp [continueWith, Leaves]
  | choose p q ip iq =>
    rw [continueWith, continueWith, Program.choose.injEq, ip, iq]
    constructor
    · rintro ⟨hl,hr⟩ a (mem | mem)
      · exact hl a mem
      · exact hr a mem
    · intro eq
      exact ⟨fun a h => eq a (.inl h), fun a h => eq a (.inr h)⟩
  | ask q k ih =>
    simp only [continueWith, Program.ask.injEq, heq_eq_eq, true_and, funext_iff, ih, Leaves]
    constructor
    · rintro eq a ⟨r,h⟩
      exact eq r a h
    · intro eq r a h
      exact eq a ⟨r,h⟩

theorem retain_run (g : Program Q R Value) (arms : Value → Program Q R A) :
    run known (continueWith arms (retain known g)) = run known (continueWith arms g) := by
  induction g with
  | ret | fail => rfl
  | choose p q ip iq => simp only [retain, continueWith, run, ip, iq]
  | ask q k ih =>
    cases h : known q with
    | none => simp [retain, h]
    | some v => simpa only [retain, h, continueWith, run] using ih v

/-- A client can replace all arms absent from the retained code.
Resumption only has to preserve replies actually used by the revised
computation, at this same observation. No global weakening is assumed. -/
theorem handoff (more : Known R) (g : Program Q R Value)
    (old next : Value → Program Q R A)
    (localEq : ∀ a, Leaves (retain known g) a → old a = next a)
    (stable : Preserves known more (continueWith next g)) :
    (run known (continueWith old g)).bind (wake more) = run more (continueWith next g) := by
  rw [← retain_run known g old, (same_code _ _ _).mpr localEq,
      retain_run, RetainedAnswers.resume _ stable]

/-- Selection by typed methods gives precisely the effectful program
of a direct interpretation, before a server or a budget is chosen. -/
theorem interpret (g : Program Q R Value) (direct : Value → Program Q R A)
    (arms : Tag → Program Q R A) :
    continueWith (eliminate e (fun _ => Program Q R A) arms) (retain known g) =
      continueWith direct (retain known g) ↔
      ∀ i, Leaves (retain known g) (e i) → arms i = direct (e i) := by
  rw [same_code]
  constructor
  · intro h i leaf
    simpa only [at_constructor] using h (e i) leaf
  · intro h a
    obtain ⟨i,rfl⟩ := e.surjective a
    rw [at_constructor]
    exact h i

def branch {Q : Type} {R : Q → Type} (yes no : Program Q R A) (b : Bool) :=
  if b then yes else no

/-- An unanswered question still retains both arms. Learning that the
decision was true makes the other arm irrelevant to this program. -/
theorem delayed_arm (yes no alt : Program Unit (fun _ => Bool) A) (diff : no ≠ alt) :
    let g : Program Unit (fun _ => Bool) Bool := .ask () Program.ret
    let issued := retain (fun _ => none) g
    let selected := retain (fun _ => some true) g
    continueWith (branch yes no) issued ≠ continueWith (branch yes alt) issued ∧
    continueWith (branch yes no) selected = continueWith (branch yes alt) selected := by
  intro g issued selected
  constructor
  · intro same
    have e := (same_code _ _ _).mp same false
    exact diff (e ⟨false,rfl⟩)
  · rfl

end Retained

section Cuts

/-- Iterate a change in the argument of a decision. A step receives
a function which can be called at a different input. -/
def cut (closed : Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (Nat.rec (motive := fun _ => Bool) closed (fun _ _ => !closed))
    (fun _ previous x => previous (Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => n) x))

theorem cut_spec (closed : Bool) (k x : ℕ) :
    cut closed k x = if k < x then !closed else closed := by
  induction k generalizing x with
  | zero => cases x <;> simp [cut]
  | succ k ih =>
    cases x with
    | zero =>
      change cut closed k 0 = _
      rw [ih]
      simp
    | succ x =>
      change cut closed k x = _
      rw [ih]
      simp

theorem orders (k x : ℕ) :
    cut false k x = decide (k < x) ∧ cut true k x = decide (x ≤ k) ∧
    cut false x k = decide (x < k) ∧ cut true x k = decide (k ≤ x) := by
  rcases Nat.lt_trichotomy k x with lt | eq | gt
  · simp [cut_spec, lt, Nat.le_of_lt lt, Nat.not_le.mpr lt, Nat.not_lt.mpr (Nat.le_of_lt lt)]
  · subst k
    simp [cut_spec]
  · simp [cut_spec, gt, Nat.le_of_lt gt, Nat.not_le.mpr gt, Nat.not_lt.mpr (Nat.le_of_lt gt)]

/-- At every bound the last discarded input and the first retained
input determine the only possible replacement threshold. -/
theorem cut_translation (k amount target : ℕ) :
    (∀ x, cut false target (x + amount) = cut false k x) ↔ target = k + amount := by
  constructor
  · intro test
    have low := test k
    have high := test (k + 1)
    simp only [cut_spec, Nat.lt_irrefl, Nat.lt_succ_self, Bool.not_false, ite_false, ite_true]
      at low high
    split at low <;> split at high <;> first | contradiction | omega
  · rintro rfl x
    simp [cut_spec]

end Cuts

end Mettapedia.Languages.MeTTa.Relay.GroundedCases
