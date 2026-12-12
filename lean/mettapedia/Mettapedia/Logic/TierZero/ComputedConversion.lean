module

public import Mettapedia.Logic.TierZero.Kernel
public import Mettapedia.Logic.Relation.NormalFormDecision

/-!
# Conversion computed by declared rules, as tier-0 derivations

A tier-0 proof supplies every step: each node is one rule instance, and checking reads it. Some logics we host decide
a conversion `a ≡ b` otherwise: their checker reduces both sides with the logic's computation rules and compares the
results. This module is the general theory of that, and of where it stops. There are three situations:

* the proof supplies every step of the conversion (tier 0);
* the checker computes the conversion by declared rules on terms;
* the conversion needs typing, and is not a relation on terms.

A **declared computation** (`DeclaredComputation`) has terms, rule names and positions, and for each rule and
position a partial function on terms (`DeclaredComputation.fire`): a firing is determined by its rule and position.
One firing is a step (`DeclaredComputation.Step`).

* **Conversion is a tier-0 presentation** (`conversion`). Judgments are pairs `(a, b)`, read `a ≡ b`. The rules are
  reflexivity, symmetry, transitivity and one firing, whose arguments are the term, the rule and the position, and
  whose instance exists exactly when the firing answers. A judgment is derivable without hypotheses exactly when its
  two terms are related by the equivalence closure of the steps (`derivable_iff_eqvGen`).
* **A computed conversion is a derivation** (`derivation_of_common_reduct`): when `a` reaches `c` in `m` firings and
  `b` reaches `c` in `n` firings, `a ≡ b` is derivable, and the tier-0 walk accepts a proof of it with at most
  `2 * (m + n) + 4` nodes.
* **A checker whose strategy is not trusted** (`DeclaredComputation.convCheck`). A strategy proposes the next rule
  and position for a term, or stops. The checker follows it on both sides for at most `fuel` proposals each, fires
  only what the computation accepts, and answers `yes` when the two results are the same term and `unknown`
  otherwise; it has no answer `no`. A `yes` is a derivation for every strategy (`convCheck_sound`), with an accepted
  proof of at most `4 * fuel + 4` nodes (`convCheck_proof`), so a wrong strategy can only fail to answer. More fuel
  keeps a `yes` (`convCheck_mono`). When the steps are confluent and the strategy reaches a normal form of each side,
  every conversion is answered `yes` (`convCheck_complete`). When the steps are confluent and the two sides have
  reached distinct normal forms, they are not convertible (`not_eqvGen_of_normal_ne`): a `no` is licensed by that
  theorem, not answered by the checker.
* **What a proof can conclude** (`conclusions_connected`): every judgment an accepted proof concludes relates two
  terms connected by the firings in the proof, each taken in either direction. So a tier-0 proof of a conversion
  contains a firing node for every step of some such path between its two terms, however short the statement.
  `ComputedConversionControls` makes this a separation: for the predecessor computation, every accepted tier-0 proof
  of `2 ^ n ≡ 0` has at least `2 ^ n` nodes, while the checker answers `yes` at fuel `2 ^ n + 1`.
* **Conversion that depends on typing** (`ProofIrrelevance.not_relation_on_terms`). Under proof irrelevance two
  variables are convertible when both are proofs. Which variables are proofs is decided by the context, so no
  relation on raw terms is that conversion, and no declared computation computes it
  (`ProofIrrelevance.not_computed`).

The general facts about tier-0 walks used here are `run_closed` (a set closed under the instances of a proof's nodes
contains everything the walk concludes) and the construction of walks node by node. Normal forms, confluence and
conversion by normal forms are those of `Mettapedia.Logic.Relation.NormalFormDecision`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.ComputedConversion

open _root_.Relation
open Mettapedia.Logic.Relation (IsNormal Confluent conv_iff_normalForm_eq_of_confluent)

universe u

/-! ## Declared computation -/

/-- **A declared computation**: terms, rule names, positions, and for each rule and position a partial function on
terms. A firing is determined by its rule and position. -/
structure DeclaredComputation where
  /-- The terms. -/
  T : Type u
  /-- The rule names. -/
  Rule : Type u
  /-- The positions. -/
  Pos : Type u
  /-- The firing of a rule at a position of a term: its result, when the rule applies there. -/
  fire : Rule → Pos → T → Option T

namespace DeclaredComputation

variable (C : DeclaredComputation.{u})

/-- One firing takes `a` to `b`. -/
def Step (a b : C.T) : Prop :=
  ∃ rule pos, C.fire rule pos a = some b

/-- `a` reaches `c` in `m` firings. -/
inductive Reaches : ℕ → C.T → C.T → Prop
  /-- No firing. -/
  | refl (a : C.T) : Reaches 0 a a
  /-- One firing, then `m` more. -/
  | head {m : ℕ} {a b c : C.T} (rule : C.Rule) (pos : C.Pos) :
      C.fire rule pos a = some b → Reaches m b c → Reaches (m + 1) a c

variable {C}

/-- Firings are steps. -/
theorem Reaches.reflTransGen {m : ℕ} {a c : C.T} (reach : C.Reaches m a c) : ReflTransGen C.Step a c := by
  induction reach with
  | refl => exact .refl
  | head rule pos fired _ ih => exact .head ⟨rule, pos, fired⟩ ih

/-- A run of steps is a run of some number of firings. -/
theorem reflTransGen_iff_reaches {a c : C.T} : ReflTransGen C.Step a c ↔ ∃ m, C.Reaches m a c := by
  refine ⟨fun steps => ?_, fun ⟨_, reach⟩ => reach.reflTransGen⟩
  induction steps using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head step _ ih =>
      obtain ⟨rule, pos, fired⟩ := step
      obtain ⟨m, reach⟩ := ih
      exact ⟨m + 1, .head rule pos fired reach⟩

/-- A term is normal exactly when no rule fires at any position of it. -/
theorem isNormal_iff {a : C.T} : IsNormal C.Step a ↔ ∀ rule pos, C.fire rule pos a = none := by
  constructor
  · intro normal rule pos
    cases fired : C.fire rule pos a with
    | none => rfl
    | some b => exact absurd ⟨rule, pos, fired⟩ (normal b)
  · rintro stuck b ⟨rule, pos, fired⟩
    rw [stuck rule pos] at fired
    cases fired

end DeclaredComputation

/-! ## The conversion judgment as a tier-0 presentation -/

/-- The rules of the conversion judgment. -/
inductive ConversionRule : Type u where
  /-- `a ≡ a`. -/
  | refl
  /-- From `a ≡ b`, `b ≡ a`. -/
  | symm
  /-- From `a ≡ b` and `b ≡ c`, `a ≡ c`. -/
  | trans
  /-- `a ≡ b` when a rule fires at a position of `a` with result `b`. -/
  | firing
  deriving DecidableEq, Repr

/-- The arguments of a conversion rule: the terms of reflexivity, symmetry and transitivity, or the term, the rule and
the position of a firing. -/
inductive ConversionArguments (T Rule Pos : Type u) : Type u where
  /-- The terms `[a]`, `[a, b]` or `[a, b, c]`. -/
  | terms (ts : List T)
  /-- The term, the rule and the position. -/
  | firing (a : T) (rule : Rule) (pos : Pos)

/-- The instance of a conversion rule at its arguments. There is none when the arguments do not fit the rule, or when
the firing does not answer. -/
def ruleInstance (C : DeclaredComputation.{u}) :
    ConversionRule.{u} → ConversionArguments C.T C.Rule C.Pos → Option (List (C.T × C.T) × (C.T × C.T))
  | .refl, .terms [a] => some ([], (a, a))
  | .symm, .terms [a, b] => some ([(a, b)], (b, a))
  | .trans, .terms [a, b, c] => some ([(a, b), (b, c)], (a, c))
  | .firing, .firing a rule pos => (C.fire rule pos a).map fun b => ([], (a, b))
  | _, _ => none

/-- **The conversion judgment of a declared computation, as a tier-0 presentation.** No premise is a side
condition. -/
abbrev conversion (C : DeclaredComputation.{u}) : Presentation.{u} where
  J := C.T × C.T
  R := ConversionRule.{u}
  A := ConversionArguments C.T C.Rule C.Pos
  inst := ruleInstance C
  side _ := false

variable {C : DeclaredComputation.{u}}

/-- Every instance of a conversion rule concludes a pair related by any equivalence relation that relates its premises
and, for a firing, the firing's term and result. -/
theorem ruleInstance_closed {E : C.T → C.T → Prop} (equivalence : Equivalence E) {r : ConversionRule.{u}}
    {args : ConversionArguments C.T C.Rule C.Pos} {ps : List (C.T × C.T)} {c : C.T × C.T}
    (hi : ruleInstance C r args = some (ps, c))
    (firing : ∀ a rule pos b, r = .firing → args = .firing a rule pos → C.fire rule pos a = some b → E a b)
    (premises : ∀ p ∈ ps, E p.1 p.2) : E c.1 c.2 := by
  unfold ruleInstance at hi
  split at hi
  · cases hi
    exact equivalence.refl _
  · cases hi
    exact equivalence.symm (premises _ List.mem_cons_self)
  · rename_i a b d
    cases hi
    exact equivalence.trans (premises (a, b) List.mem_cons_self)
      (premises (b, d) (List.mem_cons_of_mem _ List.mem_cons_self))
  · obtain ⟨b, fired, same⟩ := Option.map_eq_some_iff.mp hi
    cases same
    exact firing _ _ _ _ rfl rfl fired
  · cases hi

/-- A derivable conversion relates terms in the equivalence closure of the steps. -/
theorem eqvGen_of_derivable {j : (conversion C).J} (derivable : Derivable (conversion C) [] j) :
    EqvGen C.Step j.1 j.2 := by
  induction derivable with
  | hyp mem => exact absurd mem List.not_mem_nil
  | rule hi _ ih =>
      exact ruleInstance_closed (EqvGen.is_equivalence _) hi
        (fun _ rule pos _ _ _ fired => EqvGen.rel _ _ ⟨rule, pos, fired⟩) (fun p mem => ih p mem rfl)

/-- Terms in the equivalence closure of the steps are derivably convertible. -/
theorem derivable_of_eqvGen {a b : C.T} (convertible : EqvGen C.Step a b) : Derivable (conversion C) [] (a, b) := by
  induction convertible with
  | rel x y step =>
      obtain ⟨rule, pos, fired⟩ := step
      exact Derivable.rule (P := conversion C) (r := .firing) (a := .firing x rule pos) (ps := []) (c := (x, y))
        (by simp [ruleInstance, fired]) (by simp)
  | refl x =>
      exact Derivable.rule (P := conversion C) (r := .refl) (a := .terms [x]) (ps := []) (c := (x, x)) rfl
        (by simp)
  | symm x y _ ih =>
      exact Derivable.rule (P := conversion C) (r := .symm) (a := .terms [x, y]) (ps := [(x, y)]) (c := (y, x)) rfl
        (by simpa using ih)
  | trans x y z _ _ first second =>
      exact Derivable.rule (P := conversion C) (r := .trans) (a := .terms [x, y, z]) (ps := [(x, y), (y, z)])
        (c := (x, z)) rfl (by simpa using And.intro first second)

/-- **The conversion presentation derives exactly the equivalence closure of the steps.** -/
theorem derivable_iff_eqvGen (a b : C.T) : Derivable (conversion C) [] (a, b) ↔ EqvGen C.Step a b :=
  ⟨eqvGen_of_derivable, derivable_of_eqvGen⟩

/-- Accepted tier-0 proofs of `a ≡ b` exist exactly when `a` and `b` are in the equivalence closure of the steps. -/
theorem check_iff_eqvGen [DecidableEq C.T] (a b : C.T) :
    (∃ proof root, check (P := conversion C) [] proof root (a, b) = true) ↔ EqvGen C.Step a b :=
  (check_iff_derivable (P := conversion C) [] (a, b)).trans (derivable_iff_eqvGen a b)

/-! ## Invariants of an accepted proof -/

section Invariants

variable {P : Presentation.{u}} [DecidableEq P.J]

/-- A set containing every judgment the children name contains every judgment premise the children discharge. -/
theorem discharge_closed (S : Set P.J) {look : Kid → Option P.J} (named : ∀ k j, look k = some j → j ∈ S) :
    ∀ (ps : List P.J) (kids : List Kid), discharge look ps kids = true → ∀ p ∈ ps, P.side p = false → p ∈ S
  | [], _, _ => by simp
  | p :: ps, kids, h => by
      intro q mem notSide
      by_cases sp : P.side p = true
      · have rest : discharge look ps kids = true := by simpa [discharge, sp] using h
        rcases List.mem_cons.mp mem with rfl | mem'
        · simp [sp] at notSide
        · exact discharge_closed S named ps kids rest q mem' notSide
      · have sp' : P.side p = false := by simpa using sp
        cases kids with
        | nil => simp [discharge, sp'] at h
        | cons k ks =>
            simp only [discharge, sp', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at h
            rcases List.mem_cons.mp mem with rfl | mem'
            · exact named k _ h.1
            · exact discharge_closed S named ps ks h.2 q mem' notSide

/-- **Invariants of a proof**: a set of judgments that contains the hypotheses and the conclusions so far, and is
closed under the instance of every node of a proof, contains every judgment the walk concludes. -/
theorem run_closed (S : Set P.J) {hyps : List P.J} (hypsIn : ∀ j ∈ hyps, j ∈ S) :
    ∀ (done : List P.J) (proof : List (Node P)) (out : List P.J),
      (∀ node ∈ proof, ∀ ps c, P.inst node.1 node.2.1 = some (ps, c) →
        (∀ p ∈ ps, P.side p = false → p ∈ S) → c ∈ S) →
      (∀ j ∈ done, j ∈ S) → run hyps done proof = some out → ∀ j ∈ out, j ∈ S
  | done, [], out, _, doneIn, h => by
      simp only [run, Option.some.injEq] at h
      subst h
      exact doneIn
  | done, (r, a, kids) :: rest, out, closed, doneIn, h => by
      simp only [run] at h
      cases hi : P.inst r a with
      | none => simp [hi] at h
      | some pc =>
          obtain ⟨ps, c⟩ := pc
          simp only [hi] at h
          by_cases hd : discharge (lookup hyps done) ps kids = true
          · simp only [hd, ↓reduceIte] at h
            refine run_closed S hypsIn (done ++ [c]) rest out
              (fun node mem => closed node (List.mem_cons_of_mem _ mem)) ?_ h
            intro j mem
            rcases List.mem_append.mp mem with inDone | inC
            · exact doneIn j inDone
            · rw [List.mem_singleton.mp inC]
              refine closed (r, a, kids) List.mem_cons_self ps c hi
                (discharge_closed S (fun k j found => ?_) ps kids hd)
              cases k with
              | hyp i => exact hypsIn j (List.mem_of_getElem? found)
              | node n => exact doneIn j (List.mem_of_getElem? found)
          · simp [hd] at h

end Invariants

/-- The firings a conversion proof performs: some node of the proof fires a rule at a position of `a`, with result
`b`. -/
def Fires (proof : List (Node (conversion C))) (a b : C.T) : Prop :=
  ∃ rule pos kids, (ConversionRule.firing, ConversionArguments.firing a rule pos, kids) ∈ proof ∧
    C.fire rule pos a = some b

/-- **Conclusions stay within the components of the proof's own firings**: every judgment an accepted conversion proof
concludes relates two terms connected by the firings in the proof. -/
theorem conclusions_connected [DecidableEq C.T] {proof : List (Node (conversion C))} {out : List (C.T × C.T)}
    (walk : run [] [] proof = some out) : ∀ j ∈ out, EqvGen (Fires proof) j.1 j.2 :=
  run_closed {j : C.T × C.T | EqvGen (Fires proof) j.1 j.2} (by simp) [] proof out
    (fun node mem ps c hi premises =>
      ruleInstance_closed (E := EqvGen (Fires proof)) (EqvGen.is_equivalence _) hi
        (fun a rule pos b isFiring isAt fired => by
          obtain ⟨r, args, kids⟩ := node
          simp only at isFiring isAt
          subst isFiring isAt
          exact EqvGen.rel _ _ ⟨rule, pos, kids, mem, fired⟩)
        (fun p mem' => premises p mem' rfl))
    (by simp) walk

/-! ## A computed conversion is a derivation -/

section Construction

variable {P : Presentation.{u}}

/-- A child keeps naming its judgment when the walk concludes more. -/
private theorem lookup_append {hyps done : List P.J} {k : Kid} {j : P.J} (more : List P.J)
    (found : lookup hyps done k = some j) : lookup hyps (done ++ more) k = some j := by
  cases k with
  | hyp i => exact found
  | node n =>
      obtain ⟨hn, _⟩ := List.getElem?_eq_some_iff.mp found
      simpa [lookup, List.getElem?_append_left hn] using found

/-- The last conclusion is named by its position. -/
private theorem lookup_last (hyps done : List P.J) (j : P.J) :
    lookup hyps (done ++ [j]) (.node done.length) = some j := by
  simp [lookup]

/-- A node whose instance exists and whose children discharge its premises adds its conclusion. -/
private theorem run_cons [DecidableEq P.J] {hyps done : List P.J} {r : P.R} {a : P.A} {kids : List Kid}
    {rest : List (Node P)} {ps : List P.J} {c : P.J} (hi : P.inst r a = some (ps, c))
    (hd : discharge (lookup hyps done) ps kids = true) :
    run hyps done ((r, a, kids) :: rest) = run hyps (done ++ [c]) rest := by
  simp [run, hi, hd]

end Construction

/-- One premise of a conversion rule, discharged by a child naming it. -/
private theorem discharge_one [DecidableEq C.T] {look : Kid → Option (C.T × C.T)} {k : Kid} {p : C.T × C.T}
    (named : look k = some p) : discharge (P := conversion C) look [p] [k] = true := by
  simp [discharge, named]

/-- Two premises of a conversion rule, discharged by children naming them. -/
private theorem discharge_two [DecidableEq C.T] {look : Kid → Option (C.T × C.T)} {k₁ k₂ : Kid}
    {p₁ p₂ : C.T × C.T} (named₁ : look k₁ = some p₁) (named₂ : look k₂ = some p₂) :
    discharge (P := conversion C) look [p₁, p₂] [k₁, k₂] = true := by
  simp [discharge, named₁, named₂]

/-- Along `m` firings from `x` to `c`, a walk whose conclusions include `a ≡ x` extends by `2 * m` nodes (a firing and
a transitivity for each firing) to conclusions that include `a ≡ c`. -/
private theorem extend_along [DecidableEq C.T] {m : ℕ} {x c : C.T} (reach : C.Reaches m x c) :
    ∀ (a : C.T) (done : List (C.T × C.T)) (root : Kid), lookup (P := conversion C) [] done root = some (a, x) →
      ∃ (ext : List (Node (conversion C))) (more : List (C.T × C.T)) (root' : Kid),
        ext.length = 2 * m ∧ run [] done ext = some (done ++ more) ∧
          lookup (P := conversion C) [] (done ++ more) root' = some (a, c) := by
  induction reach with
  | refl x =>
      intro a done root found
      exact ⟨[], [], root, rfl, by simp [run], by simpa using found⟩
  | @head m x y c rule pos fired _ ih =>
      intro a done root found
      obtain ⟨ext, more, root', length, walk, named⟩ :=
        ih a (done ++ [(x, y)] ++ [(a, y)]) (.node (done ++ [(x, y)]).length) (lookup_last _ _ _)
      refine ⟨(.firing, .firing x rule pos, []) :: (.trans, .terms [a, x, y], [root, .node done.length]) :: ext,
        (x, y) :: (a, y) :: more, root', by simp [length]; ring, ?_, by simpa using named⟩
      rw [run_cons (ps := []) (c := (x, y)) (by simp [ruleInstance, fired]) rfl,
        run_cons (ps := [(a, x), (x, y)]) (c := (a, y)) rfl
          (discharge_two (lookup_append [(x, y)] found) (lookup_last _ _ _)), walk]
      simp

/-- **A computed conversion is a derivation**: when `a` reaches `c` in `m` firings and `b` reaches `c` in `n` firings,
`a ≡ b` is derivable, and the tier-0 walk accepts a proof of it with at most `2 * (m + n) + 4` nodes: a reflexivity,
a firing and a transitivity for each firing on either side, then a symmetry and a transitivity. -/
theorem derivation_of_common_reduct [DecidableEq C.T] {a b c : C.T} {m n : ℕ}
    (left : C.Reaches m a c) (right : C.Reaches n b c) :
    Derivable (conversion C) [] (a, b) ∧ ∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root (a, b) = true ∧ proof.length ≤ 2 * (m + n) + 4 := by
  suffices short : ∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root (a, b) = true ∧ proof.length ≤ 2 * (m + n) + 4 by
    obtain ⟨proof, root, accepted, size⟩ := short
    exact ⟨check_sound accepted, proof, root, accepted, size⟩
  obtain ⟨ext₁, more₁, root₁, length₁, walk₁, named₁⟩ :=
    extend_along left a ([] ++ [(a, a)]) (.node ([] : List (C.T × C.T)).length) (lookup_last _ _ _)
  obtain ⟨ext₂, more₂, root₂, length₂, walk₂, named₂⟩ :=
    extend_along right b ([] ++ [(a, a)] ++ more₁ ++ [(b, b)]) (.node ([] ++ [(a, a)] ++ more₁).length)
      (lookup_last _ _ _)
  set done := [] ++ [(a, a)] ++ more₁ ++ [(b, b)] ++ more₂ with done_def
  have named₁' : lookup (P := conversion C) [] (done ++ [(c, b)]) root₁ = some (a, c) := by
    have := lookup_append ([(b, b)] ++ more₂ ++ [(c, b)]) named₁
    simpa only [done_def, List.append_assoc] using this
  have walk : run (P := conversion C) [] [] ((.refl, .terms [a], []) :: (ext₁ ++ (.refl, .terms [b], []) ::
      (ext₂ ++ [(.symm, .terms [b, c], [root₂]), (.trans, .terms [a, c, b], [root₁, .node done.length])]))) =
      some (done ++ [(c, b)] ++ [(a, b)]) := by
    rw [run_cons (ps := []) (c := (a, a)) rfl rfl, run_append, walk₁, Option.bind_some,
      run_cons (ps := []) (c := (b, b)) rfl rfl, run_append, walk₂, Option.bind_some,
      run_cons (ps := [(b, c)]) (c := (c, b)) rfl (discharge_one named₂),
      run_cons (ps := [(a, c), (c, b)]) (c := (a, b)) rfl (discharge_two named₁' (lookup_last _ _ _))]
    rfl
  refine ⟨(.refl, .terms [a], []) :: (ext₁ ++ (.refl, .terms [b], []) ::
      (ext₂ ++ [(.symm, .terms [b, c], [root₂]), (.trans, .terms [a, c, b], [root₁, .node done.length])])),
    .node (done ++ [(c, b)]).length, ?_, by simp [length₁, length₂]; omega⟩
  simp only [check, walk, decide_eq_true_eq]
  exact lookup_last _ _ _

/-! ## A checker with fuel whose strategy is not trusted -/

/-- The answer of the conversion checker. There is no answer `no`. -/
inductive Answer where
  /-- The two sides reached the same term. -/
  | yes
  /-- The checker did not find a common term. -/
  | unknown
  deriving DecidableEq, Repr

namespace DeclaredComputation

variable (C : DeclaredComputation.{u})

/-- A strategy proposes the next rule and position for a term, or stops. Nothing about it is trusted. -/
abbrev Strategy : Type u :=
  C.T → Option (C.Rule × C.Pos)

/-- Follow a strategy for at most `fuel` proposals, firing only what `fire` accepts; a proposal that does not fire
stops the run. -/
def reduce (strategy : C.Strategy) : ℕ → C.T → C.T
  | 0, a => a
  | fuel + 1, a =>
      match strategy a with
      | none => a
      | some (rule, pos) =>
          match C.fire rule pos a with
          | none => a
          | some b => reduce strategy fuel b

/-- **The conversion checker**: `yes` when the two sides reach the same term within `fuel` proposals each, `unknown`
otherwise. -/
def convCheck [DecidableEq C.T] (strategy : C.Strategy) (fuel : ℕ) (a b : C.T) : Answer :=
  if C.reduce strategy fuel a = C.reduce strategy fuel b then .yes else .unknown

variable {C}

/-- The checker answers `yes` exactly when the two runs end at the same term. -/
theorem convCheck_eq_yes [DecidableEq C.T] {strategy : C.Strategy} {fuel : ℕ} {a b : C.T} :
    C.convCheck strategy fuel a b = .yes ↔ C.reduce strategy fuel a = C.reduce strategy fuel b := by
  unfold convCheck
  split <;> simp_all

/-- A term at which the strategy's proposal does not fire stays where it is. -/
theorem reduce_stuck {strategy : C.Strategy} {a : C.T}
    (stuck : ∀ rule pos, strategy a = some (rule, pos) → C.fire rule pos a = none) (fuel : ℕ) :
    C.reduce strategy fuel a = a := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      cases proposed : strategy a with
      | none => simp [reduce, proposed]
      | some proposal =>
          obtain ⟨rule, pos⟩ := proposal
          simp [reduce, proposed, stuck rule pos proposed]

/-- A normal term stays where it is. -/
theorem reduce_of_isNormal {strategy : C.Strategy} {a : C.T} (normal : IsNormal C.Step a) (fuel : ℕ) :
    C.reduce strategy fuel a = a :=
  reduce_stuck (fun rule pos _ => isNormal_iff.mp normal rule pos) fuel

/-- Fuel adds up: the run with `first + second` proposals continues the run with `first`. -/
theorem reduce_add (strategy : C.Strategy) (first second : ℕ) (a : C.T) :
    C.reduce strategy (first + second) a = C.reduce strategy second (C.reduce strategy first a) := by
  induction first generalizing a with
  | zero => simp [reduce]
  | succ first ih =>
      rw [Nat.add_right_comm]
      cases proposed : strategy a with
      | none =>
          simp only [reduce, proposed]
          exact (reduce_stuck (by simp [proposed]) second).symm
      | some proposal =>
          obtain ⟨rule, pos⟩ := proposal
          cases fired : C.fire rule pos a with
          | none =>
              simp only [reduce, proposed, fired]
              exact (reduce_stuck (by simp [proposed, fired]) second).symm
          | some b =>
              simp only [reduce, proposed, fired]
              exact ih b

/-- The run of a strategy is a run of at most `fuel` firings. -/
theorem reaches_reduce (strategy : C.Strategy) :
    ∀ (fuel : ℕ) (a : C.T), ∃ m ≤ fuel, C.Reaches m a (C.reduce strategy fuel a)
  | 0, a => ⟨0, le_refl _, .refl a⟩
  | fuel + 1, a => by
      cases proposed : strategy a with
      | none => exact ⟨0, Nat.zero_le _, by simpa [reduce, proposed] using Reaches.refl a⟩
      | some proposal =>
          obtain ⟨rule, pos⟩ := proposal
          cases fired : C.fire rule pos a with
          | none => exact ⟨0, Nat.zero_le _, by simpa [reduce, proposed, fired] using Reaches.refl a⟩
          | some b =>
              obtain ⟨m, hm, reach⟩ := reaches_reduce strategy fuel b
              refine ⟨m + 1, by omega, ?_⟩
              simp only [reduce, proposed, fired]
              exact .head rule pos fired reach

/-- **A `yes` comes with a short proof**, whatever the strategy: an accepted tier-0 proof of `a ≡ b` with at most
`4 * fuel + 4` nodes. -/
theorem convCheck_proof [DecidableEq C.T] (strategy : C.Strategy) {fuel : ℕ} {a b : C.T}
    (yes : C.convCheck strategy fuel a b = .yes) :
    ∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root (a, b) = true ∧ proof.length ≤ 4 * fuel + 4 := by
  obtain ⟨m, hm, left⟩ := reaches_reduce strategy fuel a
  obtain ⟨n, hn, right⟩ := reaches_reduce strategy fuel b
  rw [convCheck_eq_yes.mp yes] at left
  obtain ⟨proof, root, accepted, size⟩ := (derivation_of_common_reduct left right).2
  exact ⟨proof, root, accepted, by omega⟩

/-- **Soundness for every strategy**: a `yes` is a derivation. A wrong strategy can only fail to answer. -/
theorem convCheck_sound [DecidableEq C.T] (strategy : C.Strategy) {fuel : ℕ} {a b : C.T}
    (yes : C.convCheck strategy fuel a b = .yes) : Derivable (conversion C) [] (a, b) := by
  obtain ⟨_, _, accepted, _⟩ := convCheck_proof strategy yes
  exact check_sound accepted

/-- **Monotone in fuel**: more fuel keeps a `yes`. -/
theorem convCheck_mono [DecidableEq C.T] (strategy : C.Strategy) {fuel more : ℕ} (le : fuel ≤ more) {a b : C.T}
    (yes : C.convCheck strategy fuel a b = .yes) : C.convCheck strategy more a b = .yes := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [convCheck_eq_yes] at yes ⊢
  rw [reduce_add, reduce_add, yes]

/-- **Completeness under confluence**: when the steps are confluent and the strategy reaches a normal form of each
side within the fuel, every conversion is answered `yes`. -/
theorem convCheck_complete [DecidableEq C.T] (confluent : Confluent C.Step) (strategy : C.Strategy) {fuel : ℕ}
    {a b : C.T} (normalLeft : IsNormal C.Step (C.reduce strategy fuel a))
    (normalRight : IsNormal C.Step (C.reduce strategy fuel b)) (convertible : EqvGen C.Step a b) :
    C.convCheck strategy fuel a b = .yes := by
  obtain ⟨_, _, left⟩ := reaches_reduce strategy fuel a
  obtain ⟨_, _, right⟩ := reaches_reduce strategy fuel b
  exact convCheck_eq_yes.mpr ((conv_iff_normalForm_eq_of_confluent confluent
    ⟨left.reflTransGen, normalLeft⟩ ⟨right.reflTransGen, normalRight⟩).mp convertible)

/-- **Where a `no` is licensed**: when the steps are confluent and the two sides have reached distinct normal forms,
they are not convertible. -/
theorem not_eqvGen_of_normal_ne (confluent : Confluent C.Step) (strategy : C.Strategy) {fuel : ℕ} {a b : C.T}
    (normalLeft : IsNormal C.Step (C.reduce strategy fuel a))
    (normalRight : IsNormal C.Step (C.reduce strategy fuel b))
    (distinct : C.reduce strategy fuel a ≠ C.reduce strategy fuel b) : ¬ EqvGen C.Step a b := by
  obtain ⟨_, _, left⟩ := reaches_reduce strategy fuel a
  obtain ⟨_, _, right⟩ := reaches_reduce strategy fuel b
  exact fun convertible => distinct ((conv_iff_normalForm_eq_of_confluent confluent
    ⟨left.reflTransGen, normalLeft⟩ ⟨right.reflTransGen, normalRight⟩).mp convertible)

end DeclaredComputation

/-! ## Conversion that depends on typing -/

namespace ProofIrrelevance

/-- The kind of a variable: a proof of a proposition, or data. -/
inductive Kind where
  /-- A proof of a proposition. -/
  | prop
  /-- Data. -/
  | data
  deriving DecidableEq, Repr

/-- A context gives each variable its kind. Variables are numbered. -/
abbrev Context : Type :=
  ℕ → Kind

/-- **Conversion with proof irrelevance**: two variables are convertible in a context when they are the same variable
or both are proofs. This is the typed shape of the rule: Lean4Lean's proof irrelevance (rule `irrel` of
`Logic/TierZero/ScopedLeanEquality.lean`) has the premises `p : Sort 0`, `h : p` and `h' : p`. -/
def Conv (Γ : Context) (x y : ℕ) : Prop :=
  x = y ∨ (Γ x = .prop ∧ Γ y = .prop)

/-- **Conversion that depends on typing is not a relation on raw terms**: no relation on variables agrees with `Conv`
in every context. The variables `0` and `1` are convertible when both are proofs and not when both are data. -/
theorem not_relation_on_terms : ¬ ∃ R : ℕ → ℕ → Prop, ∀ Γ x y, Conv Γ x y ↔ R x y := by
  rintro ⟨R, same⟩
  have related : R 0 1 := (same (fun _ => .prop) 0 1).mp (Or.inr ⟨rfl, rfl⟩)
  rcases (same (fun _ => .data) 0 1).mpr related with equal | ⟨proof, _⟩
  · exact absurd equal (by decide)
  · exact absurd proof (by decide)

/-- **No declared computation computes it**: under any reading of variables as terms, the equivalence closure of the
steps is a relation on terms, so it is not conversion with proof irrelevance. -/
theorem not_computed (C : DeclaredComputation.{u}) (embed : ℕ → C.T) :
    ¬ ∀ Γ x y, Conv Γ x y ↔ EqvGen C.Step (embed x) (embed y) :=
  fun same => not_relation_on_terms ⟨_, same⟩

end ProofIrrelevance

#print axioms DeclaredComputation.reflTransGen_iff_reaches
#print axioms derivable_iff_eqvGen
#print axioms check_iff_eqvGen
#print axioms run_closed
#print axioms conclusions_connected
#print axioms derivation_of_common_reduct
#print axioms DeclaredComputation.convCheck_proof
#print axioms DeclaredComputation.convCheck_sound
#print axioms DeclaredComputation.convCheck_mono
#print axioms DeclaredComputation.convCheck_complete
#print axioms DeclaredComputation.not_eqvGen_of_normal_ne
#print axioms ProofIrrelevance.not_relation_on_terms
#print axioms ProofIrrelevance.not_computed

end Mettapedia.Logic.TierZero.ComputedConversion
