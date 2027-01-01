module

public import Mettapedia.GSLT.Coordination.InteractionLaws.HalfComputed

/-!
# Repeated variables in a request for a partially computed term

The structural question in `HalfComputed.asks` returns the values
captured at each occurrence. A repeated variable imposes another
condition. Two occurrences of the same call may compute independently.
Equal spellings today can give distinct results tomorrow.

Require certainty only for equalities demanded by the pattern. A
single occurrence can still bind an unfinished computation. The
decision below uses a sufficient rigidity test for syntactic equality
under a fixed definition environment. An application can know more
through sharing or a proof of uniqueness.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.RepeatedPatterns

open LiveWords.InStores (Atom)
open HalfComputed
open Relation

universe u

variable {W : Type u} (defined : W → Bool) (equation : Atom W → Atom W → Prop)
abbrev Binding (W : Type u) := ℕ × Atom W

/-- A closed tree with no defined operation at any node. -/
def rigid : Atom W → Bool
  | .var _ => false
  | .leaf _ => true
  | .node f l r => !defined f && rigid l && rigid r

variable {defined equation}

theorem fixed {a b : Atom W} (h : rigid defined a)
    (path : ReflTransGen (Computes defined equation) a b) : b = a := by
  have terminal : ∀ {p q}, Computes defined equation p q → rigid defined p = false := by
    intro p q next
    induction next with
    | call f _ => simp [rigid, f]
    | left _ ih => simp [rigid, ih]
    | right _ ih => simp [rigid, ih]
  cases path.cases_head with
  | inl eq => exact eq.symm
  | inr step =>
    obtain ⟨_, next, _⟩ := step
    exact (Bool.false_ne_true ((terminal next).symm.trans h)).elim

/-- Pairwise tests lift along an order-preserving refinement. -/
private theorem pairs {A : Type u} {r p : A → A → Prop} {xs ys : List A}
    (pres : ∀ {x y z t}, r x y → r z t → p x z → p y t)
    (path : List.Forall₂ r xs ys) (before : xs.Pairwise p) : ys.Pairwise p := by
  induction path with
  | nil => exact .nil
  | @cons a b xs ys h tail ih =>
    obtain ⟨all, rest⟩ := List.pairwise_cons.mp before
    refine .cons ?_ (ih rest)
    clear rest ih before
    induction tail with
    | nil => simp
    | cons rel _ ih =>
      rw [List.forall_mem_cons] at all ⊢
      exact ⟨pres h rel all.1, ih all.2⟩

variable (defined)

def agreed (a b : Binding W) : Prop :=
  a.1 = b.1 → rigid defined a.2 ∧ a.2 = b.2

def possible (a b : Binding W) : Prop :=
  a.1 = b.1 → rigid defined a.2 → rigid defined b.2 → a.2 = b.2

variable [DecidableEq W]

instance : DecidableRel (agreed defined) := fun _ _ => by unfold agreed; infer_instance
instance : DecidableRel (possible defined) := fun _ _ => by unfold possible; infer_instance

/-- Reject a definite clash even if another pair is still open. -/
def check (xs : List (Binding W)) : Verdict (List (Binding W)) :=
  if xs.Pairwise (possible defined) then
    if xs.Pairwise (agreed defined) then .fits xs else .notYet
  else .never

def ask (p t : Atom W) : Verdict (List (Binding W)) :=
  match asks defined p t with
  | .fits xs => check defined xs
  | .never => .never
  | .notYet => .notYet

variable {defined} {xs ys : List (Binding W)}

omit [DecidableEq W] in
theorem agree_later (rel : Later defined equation xs ys)
    (h : xs.Pairwise (agreed defined)) : ys.Pairwise (agreed defined) := by
  refine pairs ?_ rel h
  rintro a b c d ⟨ab, left⟩ ⟨cd, right⟩ prior same
  obtain ⟨stable, eq⟩ := prior (ab.trans (same.trans cd.symm))
  have b' := fixed stable left
  have d' := fixed (show rigid defined c.2 from eq ▸ stable) right
  exact ⟨b'.symm ▸ stable, b'.trans (eq.trans d'.symm)⟩

omit [DecidableEq W] in
theorem possible_earlier (rel : Later defined equation xs ys)
    (h : ys.Pairwise (possible defined)) : xs.Pairwise (possible defined) := by
  refine pairs (r := fun (y x : Binding W) =>
    x.1 = y.1 ∧ ReflTransGen (Computes defined equation) x.2 y.2)
    ?_ (List.Forall₂.flip rel) h
  rintro b a d c ⟨ab, left⟩ ⟨cd, right⟩ later same l r
  have b' := fixed l left
  have d' := fixed r right
  have eq := later (ab.symm.trans (same.trans cd)) (b'.symm ▸ l) (d'.symm ▸ r)
  exact b'.symm.trans (eq.trans d')

/-- The reported bindings give a consistent partial assignment. -/
theorem one_value {zs : List (Binding W)} (ok : check defined xs = .fits zs) :
    zs.Pairwise (fun a b => a.1 = b.1 → a.2 = b.2) := by
  unfold check at ok
  split_ifs at ok with _ stable
  cases ok
  exact stable.imp fun h same => (h same).2

/-- Existing stable answers stay answers. Definite clashes stay
clashes even if some of the other components continue computing. -/
theorem certain (p : Atom W) :
    Certain (Computes defined equation) (Later defined equation) (ask defined p) := by
  have raw := ask_certain (defined := defined) (equation := equation) p
  constructor
  · intro a b x step before
    unfold ask at before
    cases h : asks defined p a with
    | notYet | never => rw [h] at before; contradiction
    | fits xs =>
      rw [h] at before
      obtain ⟨ys, on, rel⟩ := raw.fits step h
      simp only [check] at before
      split_ifs at before with _ good
      cases before
      have stable := agree_later rel good
      have may : ys.Pairwise (possible defined) :=
        stable.imp fun a eq _ _ => (a eq).2
      exact ⟨ys, by simp [ask, on, check, may, stable], rel⟩
  · intro a b step before
    unfold ask at before
    cases h : asks defined p a with
    | notYet => rw [h] at before; contradiction
    | never => simp [ask, raw.never step h]
    | fits xs =>
      rw [h] at before
      obtain ⟨ys, on, rel⟩ := raw.fits step h
      have no : ¬ xs.Pairwise (possible defined) := by
        intro yes
        simp [check, yes] at before
        split at before <;> contradiction
      simp [ask, on, check, show ¬ ys.Pairwise (possible defined) from
        fun good => no (possible_earlier rel good)]

namespace Controls

/-- Two occurrences of the same term can reduce independently. -/
def call : Atom ℕ := .node 1 (.leaf 2) (.leaf 3)
def isCall (f : ℕ) := f == 1
def choose (x y : Atom ℕ) : Prop :=
  x = call ∧ (y = .leaf 2 ∨ y = .leaf 3)
def pair (x y : Atom ℕ) : Atom ℕ := .node 0 x y
def pattern := pair (.var 0) (.var 0)

theorem capture_is_weaker :
    asks isCall pattern (pair (.leaf 2) (.leaf 3)) = .fits [(0, .leaf 2), (0, .leaf 3)] ∧
    ask isCall pattern (pair (.leaf 2) (.leaf 3)) = .never := by
  exact ⟨rfl, rfl⟩

theorem single_use :
    ask isCall (pair (.var 0) (.var 1)) (pair call call) = .fits [(0, call), (1, call)] := by
  rfl

abbrev Step := Computes isCall choose

theorem split :
    ask isCall pattern (pair call call) = .notYet ∧
    (ReflTransGen Step (pair call call) (pair (.leaf 2) (.leaf 2)) ∧
     ask isCall pattern (pair (.leaf 2) (.leaf 2)) = .fits [(0, .leaf 2), (0, .leaf 2)]) ∧
    (ReflTransGen Step (pair call call) (pair (.leaf 2) (.leaf 3)) ∧
     ask isCall pattern (pair (.leaf 2) (.leaf 3)) = .never) := by
  have two : Step call (.leaf 2) := .call rfl ⟨rfl, .inl rfl⟩
  have three : Step call (.leaf 3) := .call rfl ⟨rfl, .inr rfl⟩
  have left : Step (pair call call) (pair (.leaf 2) call) := .left two
  exact ⟨rfl, ⟨(ReflTransGen.single left).tail (.right two), rfl⟩,
    ⟨(ReflTransGen.single left).tail (.right three), rfl⟩⟩

/-- Any stable test distinguishing the two outcomes must leave the
earlier comparison open, even if it inspects the code of both calls. -/
theorem wait_for_equality {Found : Type u} {later : Found → Found → Prop}
    {test : Atom ℕ → Verdict Found} (stable : Certain Step later test) {x : Found}
    (accept : test (pair (.leaf 2) (.leaf 2)) = .fits x)
    (reject : test (pair (.leaf 2) (.leaf 3)) = .never) :
    test (pair call call) = .notYet := by
  have two : Step call (.leaf 2) := .call rfl ⟨rfl, .inl rfl⟩
  have three : Step call (.leaf 3) := .call rfl ⟨rfl, .inr rfl⟩
  have left : Step (pair call call) (pair (.leaf 2) call) := .left two
  cases h : test (pair call call) with
  | notYet => rfl
  | never =>
    have off := stable.never (.right two) (stable.never left h)
    cases accept.symm.trans off
  | fits z =>
    obtain ⟨_, partialFit, _⟩ := stable.fits left h
    obtain ⟨_, on, _⟩ := stable.fits (.right three) partialFit
    cases reject.symm.trans on

end Controls

#print axioms one_value
#print axioms certain
#print axioms Controls.capture_is_weaker
#print axioms Controls.single_use
#print axioms Controls.split
#print axioms Controls.wait_for_equality

end Mettapedia.GSLT.Coordination.InteractionLaws.RepeatedPatterns
