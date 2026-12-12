module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.TestedRewriting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SchematicRows.Shared
import Mathlib.Data.List.GetD

/-!
# Schematic facts and the rule variants that read them

A program may read **facts**: rows abstracted over their own unknowns, opened apart at each read
(`SchematicRows`). This module states the syntax of reading them by the core step instead: every read of a
rule either reads a shared row or is chosen as a fact, and a chosen read is replaced by a tell that equates
the read pattern with the fact renamed apart. The step's own solver then does the unification; no unifier is
computed in the syntax.

## Facts and the state with facts

* `fact t`: the pattern `t` as a schematic row with no knowledge and no parameters: its unknowns are its own.
* `withFacts facts s`: the core state `s`, its rows shared at `inl`, and fact `k` at `inr k`.
* `LeavesFacts facts r`: no take, check or collect pattern of `r` has an instance in common with an instance of
  a fact (`Apart`). Facts are only read; they are never taken, counted or collected.

## The layout of unknowns

A variant renames the rule's own unknowns and the unknowns of each fact it reads into one frame. With `M`
slots, the rule's unknown `x` is `M * x` (`own`), and the unknowns of the `l`-th fact read are `M * x + l + 1`
(`slot`). These ranges partition the unknowns, so one instantiation of the variant is exactly one
instantiation of the rule and one of each fact read (`combine`, `combine_comp_own`, `combine_comp_slot`,
`combine_eta`).

## Variants

* A **choice** for a rule is one entry per read: `none` reads a shared row, `some k` reads fact `k`.
* `variant facts r c`: the rule renamed by `own`, the reads chosen as shared rows kept (`kept`), and for the
  `l`-th read chosen as fact `k` the tell `(own q, slot l (facts k))` (`factTells`).
* `variants facts rules`: every variant of every rule. A rule with `m` reads has `(n + 1) ^ m` choices
  (`choices`, `mem_choices`, `length_choices`).

## Reads of a schematic firing as a choice

* `merge c S`: the read list of a schematic firing whose choice is `c` and whose shared reads are `S`.
  `merge_choiceOf` and `choiceOf_merge`, `left_merge` make reads and (choice, shared reads) one datum.
* `rankAt R i`: the number of facts read before position `i`; `walk` computes lists indexed by it, and
  `ofFn_eq_walk` turns the step's position-indexed lists into it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts

open Mettapedia.Logic.LP
open Presentation.Schematic
open SchematicRows (Row Closure RowUse)

universe uO

/-! ## The layout of unknowns -/

/-- The rule's own unknown `x`, with `M` slots, is `M * x`. -/
def own (M : ℕ) : Subst rowSig := fun (x : ℕ) => .var (M * x)

/-- The unknown `x` of the fact read in slot `l`, with `M` slots, is `M * x + (l + 1)`. -/
def slot (M l : ℕ) : Subst rowSig := fun (x : ℕ) => .var (M * x + (l + 1))

/-- **One instantiation from several**: the rule's own unknowns by `main`, those of slot `l` by `slots[l]`. -/
def combine (M : ℕ) (main : Subst rowSig) (slots : List (Subst rowSig)) : Subst rowSig :=
  fun (x : ℕ) => if x % M = 0 then main (x / M) else (slots.getD (x % M - 1) (Subst.id rowSig)) (x / M)

theorem comp_own (g : Subst rowSig) (M x : ℕ) : (g ∘ₛ own M) x = g (M * x) := rfl

theorem comp_slot (g : Subst rowSig) (M l x : ℕ) : (g ∘ₛ slot M l) x = g (M * x + (l + 1)) := rfl

theorem combine_comp_own {M : ℕ} (positive : 0 < M) (main : Subst rowSig) (slots : List (Subst rowSig)) :
    combine M main slots ∘ₛ own M = main := by
  funext x
  rw [comp_own]
  simp only [combine, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left x positive]

theorem combine_comp_slot {M l : ℕ} (main : Subst rowSig) (slots : List (Subst rowSig))
    (inRange : l < slots.length) (width : slots.length + 1 ≤ M) :
    combine M main slots ∘ₛ slot M l = slots[l] := by
  funext x
  rw [comp_slot]
  have small : l + 1 < M := by omega
  have positive : 0 < M := by omega
  have remainder : (M * x + (l + 1)) % M = l + 1 := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt small
  have quotient : (M * x + (l + 1)) / M = x := by
    rw [Nat.mul_add_div positive, Nat.div_eq_of_lt small, Nat.add_zero]
  simp only [combine, remainder, quotient, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false,
    List.getD_eq_getElem _ _ inRange]

/-- **An instantiation is recovered from its parts**. -/
theorem combine_eta (g : Subst rowSig) (j : ℕ) :
    combine (j + 1) (g ∘ₛ own (j + 1)) ((List.range j).map fun l => g ∘ₛ slot (j + 1) l) = g := by
  funext (x : ℕ)
  have positive : 0 < j + 1 := Nat.succ_pos j
  have bounded : x % (j + 1) < j + 1 := Nat.mod_lt x positive
  have split := Nat.div_add_mod x (j + 1)
  unfold combine
  split_ifs with zero
  · show g ((j + 1) * (x / (j + 1))) = g x
    rw [zero, Nat.add_zero] at split
    exact congrArg g split
  · have below : x % (j + 1) - 1 < j := by
      generalize x % (j + 1) = r at zero bounded
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using below)]
    simp only [List.getElem_map, List.getElem_range]
    show g ((j + 1) * (x / (j + 1)) + (x % (j + 1) - 1 + 1)) = g x
    apply congrArg g
    have key : ∀ A r : ℕ, A + r = x → r ≠ 0 → A + (r - 1 + 1) = x := by omega
    exact key _ _ split zero

/-! ## Facts and the state with facts -/

variable {n : ℕ}

/-- **A fact**: a pattern whose unknowns are its own, as a schematic row without knowledge or parameters. -/
def fact {a : PUnit.{1}} (t : Tm) : Closure (OneFrame.Terms Tm) a := ⟨⟨PUnit.unit, [], [], t⟩, []⟩

/-- **The state with facts**: the rows of `s`, shared, at `inl`, and fact `k` at `inr k`. -/
def withFacts (facts : Fin n → Tm) {O : Type uO} (s : SState O) :
    SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n) where
  frame := s.frame
  knowledge := s.knowledge
  present := s.present.disjSum Finset.univ
  label := Sum.elim (fun o => .shared (s.label o)) (fun k => .schematic (fact (facts k)))

/-- **Two patterns are apart**: no instance of one, by an instantiation of its own, is an instance of the
other. -/
def Apart (p t : Tm) : Prop := ∀ σ τ : Subst rowSig, σ.applyTerm p ≠ τ.applyTerm t

/-- The patterns of a check that observe the store. -/
def observed : Check Tm → List Tm
  | .equal _ _ => []
  | .predicate _ p => [p]
  | .count p _ => [p]

/-- **A rule leaves the facts alone**: none of its take, check or collect patterns is ever an instance in
common with a fact. Facts are only read. -/
def LeavesFacts (facts : Fin n → Tm) (r : SRule) : Prop :=
  ∀ k, (∀ p ∈ r.body.take, Apart p (facts k)) ∧ (∀ c ∈ r.body.checks, ∀ p ∈ observed c, Apart p (facts k)) ∧
    ∀ p ∈ r.collect, Apart p (facts k)

/-- Patterns with different head constants are apart: the usual way to discharge `LeavesFacts`. -/
theorem apart_of_head {f₁ f₂ : RowConstant} (different : f₁ ≠ f₂) (a b : Tm) :
    Apart (.app .app (args2 (.const f₁) a)) (.app .app (args2 (.const f₂) b)) := by
  intro σ τ same
  have heads := congrFun (app_inj same) head
  simp only [args2] at heads
  exact different (Term.const.inj heads)

/-- A pattern is not apart from itself: the hypothesis `LeavesFacts` has content. -/
theorem not_apart_self (t : Tm) : ¬ Apart t t := fun apart => apart (Subst.id rowSig) (Subst.id rowSig) rfl

/-! ## Choices -/

/-- The facts a choice reads, in order. -/
def chosen (c : List (Option (Fin n))) : List (Fin n) := c.filterMap id

@[simp] theorem chosen_nil : chosen ([] : List (Option (Fin n))) = [] := rfl
@[simp] theorem chosen_none (c : List (Option (Fin n))) : chosen (none :: c) = chosen c := rfl
@[simp] theorem chosen_some (k : Fin n) (c : List (Option (Fin n))) : chosen (some k :: c) = k :: chosen c := rfl

/-- The number of slots of a choice: one per fact read, and the rule's own. -/
def width (c : List (Option (Fin n))) : ℕ := (chosen c).length + 1

/-- The number of reads a choice gives to shared rows. -/
def holes (c : List (Option (Fin n))) : ℕ := c.countP Option.isNone

/-- The entries of a list at the positions a choice gives to shared rows. -/
def kept {α : Type*} : List α → List (Option (Fin n)) → List α
  | q :: qs, none :: c => q :: kept qs c
  | _ :: qs, some _ :: c => kept qs c
  | _, _ => []

/-- **The tells that replace the reads chosen as facts**: the `l`-th read chosen as fact `k` is told equal to
the fact in slot `l`. -/
def factTells (facts : Fin n → Tm) (M : ℕ) : List Tm → List (Option (Fin n)) → ℕ → List (Tm × Tm)
  | _ :: qs, none :: c, l => factTells facts M qs c l
  | q :: qs, some k :: c, l => (q, (slot M l).applyTerm (facts k)) :: factTells facts M qs c (l + 1)
  | _, _, _ => []

@[simp] theorem holes_nil : holes ([] : List (Option (Fin n))) = 0 := rfl
@[simp] theorem holes_none (c : List (Option (Fin n))) : holes (none :: c) = holes c + 1 := by
  simp [holes]
@[simp] theorem holes_some (k : Fin n) (c : List (Option (Fin n))) : holes (some k :: c) = holes c := by
  simp [holes]

theorem length_kept {α : Type*} : ∀ (qs : List α) (c : List (Option (Fin n))), qs.length = c.length →
    (kept qs c).length = holes c
  | [], [], _ => rfl
  | [], _ :: _, lengths => by simp at lengths
  | _ :: _, [], lengths => by simp at lengths
  | _ :: qs, none :: c, lengths => by
      rw [holes_none, ← length_kept qs c (by simpa using lengths)]
      rfl
  | _ :: qs, some _ :: c, lengths => by
      rw [holes_some, ← length_kept qs c (by simpa using lengths)]
      rfl

theorem kept_map {α β : Type*} (f : α → β) : ∀ (qs : List α) (c : List (Option (Fin n))),
    kept (qs.map f) c = (kept qs c).map f
  | [], _ => by simp [kept]
  | _ :: _, [] => by simp [kept]
  | q :: qs, none :: c => by simp [kept, kept_map f qs c]
  | _ :: qs, some _ :: c => by simp [kept, kept_map f qs c]

theorem mem_of_mem_kept {α : Type*} : ∀ {qs : List α} {c : List (Option (Fin n))} {q : α}, q ∈ kept qs c → q ∈ qs
  | [], _, _, inside => by simp [kept] at inside
  | _ :: _, [], _, inside => by simp [kept] at inside
  | q' :: qs, none :: c, q, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_kept later)
  | _ :: qs, some _ :: c, _, inside => List.mem_cons_of_mem _ (mem_of_mem_kept inside)

theorem mem_factTells {facts : Fin n → Tm} {M : ℕ} : ∀ {qs : List Tm} {c : List (Option (Fin n))} {l : ℕ}
    {e : Tm × Tm}, e ∈ factTells facts M qs c l →
      e.1 ∈ qs ∧ ∃ kl ∈ (chosen c).zipIdx l, e.2 = (slot M kl.2).applyTerm (facts kl.1)
  | [], _, _, _, inside => by simp [factTells] at inside
  | _ :: _, [], _, _, inside => by simp [factTells] at inside
  | _ :: qs, none :: c, l, e, inside => by
      obtain ⟨first, kl, member, second⟩ := mem_factTells (qs := qs) (c := c) (l := l) inside
      exact ⟨List.mem_cons_of_mem _ first, kl, by simpa using member, second⟩
  | q :: qs, some k :: c, l, e, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨List.mem_cons_self, (k, l), by simp [List.zipIdx_cons], rfl⟩
      · obtain ⟨first, kl, member, second⟩ := mem_factTells later
        refine ⟨List.mem_cons_of_mem _ first, kl, ?_, second⟩
        rw [chosen_some, List.zipIdx_cons]
        exact List.mem_cons_of_mem _ member

/-- Every fact a choice reads has its tell. -/
theorem factTells_complete {facts : Fin n → Tm} {M : ℕ} : ∀ {qs : List Tm} {c : List (Option (Fin n))} {l : ℕ},
    qs.length = c.length → ∀ kl ∈ (chosen c).zipIdx l,
      ∃ q, (q, (slot M kl.2).applyTerm (facts kl.1)) ∈ factTells facts M qs c l
  | [], [], _, _, kl, inside => by simp at inside
  | [], _ :: _, _, lengths, _, _ => by simp at lengths
  | _ :: _, [], _, lengths, _, _ => by simp at lengths
  | _ :: qs, none :: c, l, lengths, kl, inside => by
      obtain ⟨q, member⟩ := factTells_complete (qs := qs) (c := c) (l := l) (by simpa using lengths) kl
        (by simpa using inside)
      exact ⟨q, member⟩
  | q :: qs, some k :: c, l, lengths, kl, inside => by
      rw [chosen_some, List.zipIdx_cons] at inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨q, List.mem_cons_self⟩
      · obtain ⟨q', member⟩ := factTells_complete (qs := qs) (c := c) (l := l + 1) (by simpa using lengths) kl later
        exact ⟨q', List.mem_cons_of_mem _ member⟩

/-! ## Variants -/

/-- **The variant of a rule for a choice**: every term renamed by `own`, the reads chosen as shared rows kept,
and each read chosen as a fact replaced by its tell with the fact in its slot. -/
def variant (facts : Fin n → Tm) (r : SRule) (c : List (Option (Fin n))) : SRule :=
  ⟨PUnit.unit,
    { take := r.body.take.map (own (width c)).applyTerm
      read := kept (r.body.read.map (own (width c)).applyTerm) c
      tell := r.body.tell.map (fun e => ((own (width c)).applyTerm e.1, (own (width c)).applyTerm e.2)) ++
        factTells facts (width c) (r.body.read.map (own (width c)).applyTerm) c 0
      checks := r.body.checks.map (Check.map (own (width c)).applyTerm)
      produce := r.body.produce.map (own (width c)).applyTerm },
    r.collect.map (own (width c)).applyTerm⟩

/-- All choices for `m` reads. -/
def choices (n : ℕ) : ℕ → List (List (Option (Fin n)))
  | 0 => [[]]
  | m + 1 => (choices n m).flatMap fun c => (none :: (List.finRange n).map some).map (· :: c)

theorem mem_choices : ∀ {m : ℕ} {c : List (Option (Fin n))}, c ∈ choices n m ↔ c.length = m
  | 0, c => by
      simp only [choices, List.mem_singleton, List.length_eq_zero_iff]
  | m + 1, c => by
      simp only [choices, List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_finRange, true_and]
      constructor
      · rintro ⟨c', inside, entry, -, rfl⟩
        simp [mem_choices.mp inside]
      · intro lengths
        cases c with
        | nil => simp at lengths
        | cons entry rest =>
            refine ⟨rest, mem_choices.mpr (by simpa using lengths), entry, ?_, rfl⟩
            cases entry with
            | none => exact Or.inl rfl
            | some k => exact Or.inr ⟨k, rfl⟩

theorem length_choices : ∀ m : ℕ, (choices n m).length = (n + 1) ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [choices, List.length_flatMap, List.length_map, List.length_cons, List.length_finRange]
      rw [List.map_const', List.sum_replicate, smul_eq_mul, length_choices m, pow_succ]

/-- **Every variant of every rule.** -/
def variants (facts : Fin n → Tm) (rules : List SRule) : List SRule :=
  rules.flatMap fun r => (choices n r.body.read.length).map (variant facts r)

theorem mem_variants {facts : Fin n → Tm} {rules : List SRule} {v : SRule} :
    v ∈ variants facts rules ↔ ∃ r ∈ rules, ∃ c, c.length = r.body.read.length ∧ variant facts r c = v := by
  simp only [variants, List.mem_flatMap, List.mem_map, mem_choices]

/-- **Where a variant comes from**: a rule of the program and a choice for its reads. -/
structure Origin (rules : List SRule) (n : ℕ) where
  rule : SRule
  member : rule ∈ rules
  choice : List (Option (Fin n))
  length : choice.length = rule.body.read.length

theorem Origin.variant_mem {rules : List SRule} (facts : Fin n → Tm) (o : Origin rules n) :
    variant facts o.rule o.choice ∈ variants facts rules :=
  mem_variants.mpr ⟨o.rule, o.member, o.choice, o.length, rfl⟩

theorem Origin.ext' {rules : List SRule} {o o' : Origin rules n} (rule : o.rule = o'.rule)
    (choice : o.choice = o'.choice) : o = o' := by
  cases o
  cases o'
  cases rule
  cases choice
  rfl

/-- A rule leaves the facts alone exactly when its variants do, read through the layout. Variants of a rule
whose patterns are apart from the facts have patterns apart from them: renaming preserves apartness. -/
theorem apart_own {p t : Tm} (apart : Apart p t) (M : ℕ) : Apart ((own M).applyTerm p) t := by
  intro σ τ same
  rw [← Subst.applyTerm_comp] at same
  exact apart _ τ same

/-! ## Reads of a schematic firing as a choice -/

section Merge

variable {O : Type uO}

/-- **The reads of a schematic firing** whose choice is `c` and whose shared reads are `S`. Shared reads left
over are kept at the end, so that the read list determines both. -/
def merge : List (Option (Fin n)) → List O → List (O ⊕ Fin n)
  | [], S => S.map Sum.inl
  | some k :: c, S => .inr k :: merge c S
  | none :: c, o :: S => .inl o :: merge c S
  | none :: c, [] => merge c []

theorem left_map_inl : ∀ S : List O, (S.map (Sum.inl (β := Fin n))).filterMap Sum.getLeft? = S
  | [] => rfl
  | o :: S => congrArg (List.cons o) (left_map_inl S)

theorem left_merge : ∀ (c : List (Option (Fin n))) (S : List O), (merge c S).filterMap Sum.getLeft? = S
  | [], S => left_map_inl S
  | some _ :: c, S => left_merge c S
  | none :: c, o :: S => congrArg (List.cons o) (left_merge c S)
  | none :: c, [] => left_merge c []

theorem merge_choiceOf : ∀ R : List (O ⊕ Fin n), merge (R.map Sum.getRight?) (R.filterMap Sum.getLeft?) = R
  | [] => rfl
  | .inl o :: R => congrArg (List.cons (Sum.inl o)) (merge_choiceOf R)
  | .inr k :: R => congrArg (List.cons (Sum.inr k)) (merge_choiceOf R)

theorem length_merge : ∀ (c : List (Option (Fin n))) (S : List O),
    (merge c S).length = (chosen c).length + S.length
  | [], S => by simp [merge]
  | some k :: c, S => by
      show (merge c S).length + 1 = (chosen c).length + 1 + S.length
      rw [length_merge c S]
      omega
  | none :: c, o :: S => by
      show (merge c S).length + 1 = (chosen c).length + (S.length + 1)
      rw [length_merge c S]
      omega
  | none :: c, [] => length_merge c []

theorem length_eq_chosen_add_holes : ∀ c : List (Option (Fin n)), c.length = (chosen c).length + holes c
  | [] => rfl
  | some k :: c => by
      rw [chosen_some, holes_some, List.length_cons, List.length_cons, length_eq_chosen_add_holes c]
      omega
  | none :: c => by
      rw [chosen_none, holes_none, List.length_cons, length_eq_chosen_add_holes c]
      omega

theorem length_merge_iff (c : List (Option (Fin n))) (S : List O) :
    (merge c S).length = c.length ↔ S.length = holes c := by
  rw [length_merge, length_eq_chosen_add_holes c]
  omega

theorem choiceOf_merge : ∀ (c : List (Option (Fin n))) (S : List O), S.length = holes c →
    (merge c S).map Sum.getRight? = c
  | [], S, lengths => by
      have empty : S = [] := List.length_eq_zero_iff.mp lengths
      subst empty
      rfl
  | some k :: c, S, lengths => congrArg (List.cons (some k)) (choiceOf_merge c S (by simpa using lengths))
  | none :: c, o :: S, lengths => congrArg (List.cons none) (choiceOf_merge c S (by simpa using lengths))
  | none :: c, [], lengths => by simp at lengths

theorem mem_merge_inl (c : List (Option (Fin n))) (S : List O) (o : O) : .inl o ∈ merge c S ↔ o ∈ S := by
  constructor
  · intro inside
    rw [← left_merge c S]
    exact List.mem_filterMap.mpr ⟨.inl o, inside, rfl⟩
  · intro inside
    rw [← left_merge c S] at inside
    obtain ⟨x, member, value⟩ := List.mem_filterMap.mp inside
    cases x with
    | inl o' => cases value; exact member
    | inr _ => cases value

theorem countP_map_inl : ∀ S : List O, (S.map (Sum.inl (β := Fin n))).countP Sum.isRight = 0
  | [] => rfl
  | o :: S => by rw [List.map_cons, List.countP_cons, countP_map_inl S]; rfl

theorem countP_merge : ∀ (c : List (Option (Fin n))) (S : List O),
    (merge c S).countP Sum.isRight = (chosen c).length
  | [], S => countP_map_inl S
  | some k :: c, S => by
      show (Sum.inr k :: merge c S).countP Sum.isRight = (chosen c).length + 1
      rw [List.countP_cons, countP_merge c S]
      rfl
  | none :: c, o :: S => by
      show (Sum.inl o :: merge c S).countP Sum.isRight = (chosen c).length
      rw [List.countP_cons, countP_merge c S]
      rfl
  | none :: c, [] => countP_merge c []

theorem right_map_inl : ∀ S : List O, (S.map (Sum.inl (β := Fin n))).filterMap Sum.getRight? = []
  | [] => rfl
  | _ :: S => right_map_inl S

theorem right_merge : ∀ (c : List (Option (Fin n))) (S : List O), (merge c S).filterMap Sum.getRight? = chosen c
  | [], S => right_map_inl S
  | some k :: c, S => congrArg (List.cons k) (right_merge c S)
  | none :: c, _ :: S => right_merge c S
  | none :: c, [] => right_merge c []

end Merge

/-! ## Lists indexed by the rank among facts -/

section Rank

variable {O : Type uO}

/-- The number of facts read before position `i`. -/
def rankAt (R : List (O ⊕ Fin n)) (i : ℕ) : ℕ := (R.take i).countP Sum.isRight

/-- A list along `R`, each entry given the rank of its position among the facts, from `l`. -/
def walk {β : Type*} (F : O ⊕ Fin n → ℕ → β) : List (O ⊕ Fin n) → ℕ → List β
  | [], _ => []
  | x :: R, l => F x l :: walk F R (if x.isRight then l + 1 else l)

theorem ofFn_eq_walk {β : Type*} (F : O ⊕ Fin n → ℕ → β) :
    ∀ (R : List (O ⊕ Fin n)) (base : ℕ),
      List.ofFn (fun i : Fin R.length => F (R.get i) (base + rankAt R i)) = walk F R base
  | [], _ => rfl
  | x :: R, base => by
      rw [List.ofFn_succ]
      refine congrArg₂ List.cons ?_ ?_
      · simp [rankAt]
      · rw [← ofFn_eq_walk F R]
        congr 1
        funext i
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
        congr 1
        simp only [rankAt, List.take_succ_cons, List.countP_cons]
        cases x <;> simp; omega

theorem walk_map_inl {β : Type*} (F : O ⊕ Fin n → ℕ → β) (G : O → β) (same : ∀ o l, F (.inl o) l = G o) :
    ∀ (S : List O) (l : ℕ), walk F (S.map Sum.inl) l = S.map G
  | [], _ => rfl
  | o :: S, l => by
      show F (.inl o) l :: walk F (S.map Sum.inl) l = G o :: S.map G
      rw [same, walk_map_inl F G same S]

/-- The values of a walk that are present at the facts, in order, are the slots from `l`. -/
theorem filterMap_walk {β : Type*} (φ : ℕ → β) :
    ∀ (R : List (O ⊕ Fin n)) (l : ℕ),
      (walk (fun x l => if x.isRight then some (φ l) else none) R l).filterMap id =
        (List.range' l (R.countP Sum.isRight)).map φ
  | [], _ => rfl
  | .inl o :: R, l => by
      change (walk (fun x l => if x.isRight then some (φ l) else none) R l).filterMap id = _
      rw [filterMap_walk φ R l, List.countP_cons]
      rfl
  | .inr k :: R, l => by
      change φ l :: (walk (fun x l => if x.isRight then some (φ l) else none) R (l + 1)).filterMap id = _
      rw [filterMap_walk φ R (l + 1), List.countP_cons]
      simp only [Sum.isRight_inr, ite_true, List.range'_succ, List.map_cons]

/-- **The entry of a filtered list at the rank of a position** is the entry at the position. -/
theorem getElem_filterMap_rank {β : Type*} :
    ∀ (L : List (Option β)) (i : ℕ) (inside : i < L.length) (h : β), L[i] = some h →
      ∃ bound : (L.take i).countP Option.isSome < (L.filterMap id).length,
        (L.filterMap id)[(L.take i).countP Option.isSome] = h
  | [], _, inside, _, _ => absurd inside (Nat.not_lt_zero _)
  | x :: L, 0, _, h, entry => by
      simp only [List.getElem_cons_zero] at entry
      subst entry
      simp
  | x :: L, i + 1, inside, h, entry => by
      simp only [List.getElem_cons_succ] at entry
      obtain ⟨bound, value⟩ := getElem_filterMap_rank L i (by simpa using inside) h entry
      cases x with
      | none =>
          refine ⟨by simpa using bound, ?_⟩
          simpa using value
      | some v =>
          refine ⟨by simpa using bound, ?_⟩
          simpa using value

end Rank

#print axioms combine_comp_own
#print axioms combine_comp_slot
#print axioms combine_eta
#print axioms apart_of_head
#print axioms mem_factTells
#print axioms factTells_complete
#print axioms mem_choices
#print axioms length_choices
#print axioms mem_variants
#print axioms merge_choiceOf
#print axioms choiceOf_merge
#print axioms length_merge_iff
#print axioms ofFn_eq_walk
#print axioms filterMap_walk
#print axioms getElem_filterMap_rank

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts
