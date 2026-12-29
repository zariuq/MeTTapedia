module

public import Mettapedia.OSLF.Syntax.DefinedOperations

/-!
# Steps up to definitions

An equation such as `Twice $x = Pair $x $x` makes one operation a word for something else.  A program may use the word in
its rules and in its terms, and steps are taken up to the equation: a term can be written in any way that means the
same before a rule is applied, and afterwards.  Instead, one can write the word out everywhere, once, in the
rules and in the term, and then apply the rules as they stand.

**Both are the same** (`step_up_to_definitions_iff`), under two conditions.

* No definition uses a defined operation (`Definitions.Settled`).  If definitions use each other, but not in a circle, one
  writes them out in each other first.
* No step goes on below a defined operation.  If `Twice` lets steps through to its argument, a step there changes both
  copies of `Pair $x $x` at once, which no step of `Pair` does (`Examples.both_at_once`).

The conditions of rules may ask anything that does not depend on how a term is written (`Scheme.Fair`).  A judgment is such a
condition (`fair_of_judgment`): what can be derived up to the definitions is what can be derived from its rules written out
(`derivable_iff`).

To mean the same is to be equal by the least congruence that contains the definitions (`equal_iff`,
`step_up_to_equality_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily.StepsUpToDefinitions

open DerivedSigMor (emptySub emptySub_unique)
open OpenAssignment (act)

variable {S : Signature} {W : Type} {e : W → MetaArity S}

/-! ## Rules and steps -/

/-- A rule: two schemes with the same unknowns, and a condition on what the unknowns stand for. -/
structure Scheme (S : Signature) where
  V : Type
  unknowns : V → MetaArity S
  sort : S.Srt
  left : Term (signature S unknowns) [] sort
  right : Term (signature S unknowns) [] sort
  holds : ∀ {W : Type} {e : W → MetaArity S} {Γ : Ctx S}, OpenAssignment unknowns e Γ → Prop

/-- A scheme with values for its unknowns. -/
abbrev instanceOf {V : Type} {d : V → MetaArity S} {Γ : Ctx S} {s : S.Srt} (a : OpenAssignment d e Γ) (t : Term (signature S d) [] s) :
    Term (signature S e) Γ s :=
  act a (fun _ v => .var v) emptySub t

/-- The rule turns `t` into `u`. -/
def Scheme.Fires (r : Scheme S) {Γ : Ctx S} (t u : Term (signature S e) Γ r.sort) : Prop :=
  ∃ a : OpenAssignment r.unknowns e Γ, r.holds a ∧ t = instanceOf a r.left ∧ u = instanceOf a r.right

/-- The argument at a place. -/
def part {T : Signature} : {as : List (MetaArity T)} → {Γ : Ctx T} → Args T as Γ → (i : Fin as.length) → Term T ((as.get i).1 ++ Γ) (as.get i).2
  | _ :: _, _, .cons t _, ⟨0, _⟩ => t
  | _ :: _, _, .cons _ rest, ⟨i + 1, h⟩ => part rest ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Another argument at this place. -/
def exchange {T : Signature} : {as : List (MetaArity T)} → {Γ : Ctx T} → Args T as Γ → (i : Fin as.length) → Term T ((as.get i).1 ++ Γ) (as.get i).2 → Args T as Γ
  | _ :: _, _, .cons _ rest, ⟨0, _⟩, v => .cons v rest
  | _ :: _, _, .cons t rest, ⟨i + 1, h⟩, v => .cons t (exchange rest ⟨i, Nat.lt_of_succ_lt_succ h⟩ v)

/-- One step of a program, at the root or below an operation that lets steps through there. -/
inductive Step (R : Scheme S → Prop) (through : {s : S.Srt} → S.Op s → ℕ → Prop) :
    {Γ : Ctx S} → {s : S.Srt} → Term (signature S e) Γ s → Term (signature S e) Γ s → Prop
  | here {Γ : Ctx S} {r : Scheme S} {t u : Term (signature S e) Γ r.sort} : R r → r.Fires t u → Step R through t u
  | inside {Γ : Ctx S} {s : S.Srt} {o : S.Op s} {args : Args (signature S e) (S.arity o) Γ} {i : Fin (S.arity o).length}
      {v : Term (signature S e) (((S.arity o).get i).1 ++ Γ) ((S.arity o).get i).2} :
      through o i → Step R through (part args i) v → Step R through (.op (.inl o) args) (.op (.inl o) (exchange args i v))

/-- A step of an operation starts at it, or goes on below it. -/
theorem Step.cases_op {R : Scheme S → Prop} {through : {s : S.Srt} → S.Op s → ℕ → Prop} {Γ : Ctx S} {s : S.Srt} {o : S.Op s}
    {args : Args (signature S e) (S.arity o) Γ} {u : Term (signature S e) Γ s} (step : Step R through (.op (.inl o) args) u) :
    (∃ (r : Scheme S) (same : s = r.sort), R r ∧ r.Fires (same ▸ (.op (.inl o) args : Term (signature S e) Γ s)) (same ▸ u)) ∨
      ∃ (i : Fin (S.arity o).length), through o i := by
  generalize same : (.op (.inl o) args : Term (signature S e) Γ s) = t at step
  cases step with
  | @here _ r _ _ rule fires => exact .inl ⟨r, rfl, rule, fires⟩
  | @inside _ _ o' _ i _ lets _ =>
    injection same with _ _ head _
    obtain rfl := Sum.inl.inj head
    exact .inr ⟨i, lets⟩

section Parts

variable {T : Signature}

theorem part_exchange : {as : List (MetaArity T)} → {Γ : Ctx T} → (args : Args T as Γ) → (i : Fin as.length) → (v : Term T ((as.get i).1 ++ Γ) (as.get i).2) →
    part (exchange args i v) i = v
  | _ :: _, _, .cons _ _, ⟨0, _⟩, _ => rfl
  | _ :: _, _, .cons _ rest, ⟨i + 1, h⟩, v => part_exchange rest ⟨i, Nat.lt_of_succ_lt_succ h⟩ v

theorem exchange_part : {as : List (MetaArity T)} → {Γ : Ctx T} → (args : Args T as Γ) → (i : Fin as.length) → exchange args i (part args i) = args
  | _ :: _, _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, _, .cons t rest, ⟨i + 1, h⟩ => congrArg (Args.cons t) (exchange_part rest ⟨i, Nat.lt_of_succ_lt_succ h⟩)

theorem exchange_exchange : {as : List (MetaArity T)} → {Γ : Ctx T} → (args : Args T as Γ) → (i : Fin as.length) →
    (v w : Term T ((as.get i).1 ++ Γ) (as.get i).2) → exchange (exchange args i v) i w = exchange args i w
  | _ :: _, _, .cons _ _, ⟨0, _⟩, _, _ => rfl
  | _ :: _, _, .cons t rest, ⟨i + 1, h⟩, v, w => congrArg (Args.cons t) (exchange_exchange rest ⟨i, Nat.lt_of_succ_lt_succ h⟩ v w)

end Parts

/-! ## Writing definitions out -/

section Writing

variable (T : Definitions S)

/-- No definition uses a defined operation. -/
def Settled : Prop := ∀ ⦃s : S.Srt⦄ (o : S.Op s) (t : Term (signature S (S.arity o).get) [] s), T o = some t → unfold T t = t

variable {T}

theorem unfold_inl_none {s : S.Srt} {o : S.Op s} (none : T o = none) {Γ : Ctx S} (args : Args (signature S e) (S.arity o) Γ) :
    unfold T (.op (.inl o) args : Term (signature S e) Γ s) = .op (.inl o) (unfoldArgs T args) := by
  rw [unfold, unfoldAt, none]

mutual
/-- Then writing out once is enough. -/
theorem unfold_unfold (settled : Settled T) : {Γ : Ctx S} → {s : S.Srt} → (t : Term (signature S e) Γ s) → unfold T (unfold T t) = unfold T t
  | _, _, .var _ => rfl
  | _, _, .op (.inl o) xs => by
      rw [unfold, unfoldAt]
      split
      · next t own => rw [unfold_withArguments, settled o t own, unfoldArgs_unfoldArgs settled xs]
      · next none => rw [unfold_inl_none none, unfoldArgs_unfoldArgs settled xs]
  | _, _, .op (.inr i) xs => by rw [unfold, unfold, unfoldArgs_unfoldArgs settled xs]

theorem unfoldArgs_unfoldArgs (settled : Settled T) : {as : List (MetaArity S)} → {Γ : Ctx S} → (xs : Args (signature S e) as Γ) →
    unfoldArgs T (unfoldArgs T xs) = unfoldArgs T xs
  | _, _, .nil => rfl
  | _, _, .cons x xs => by rw [unfoldArgs, unfoldArgs, unfold_unfold settled x, unfoldArgs_unfoldArgs settled xs]
end

theorem part_unfoldArgs : {as : List (MetaArity S)} → {Γ : Ctx S} → (args : Args (signature S e) as Γ) → (i : Fin as.length) →
    part (unfoldArgs T args) i = unfold T (part args i)
  | _ :: _, _, .cons _ _, ⟨0, _⟩ => rfl
  | _ :: _, _, .cons _ rest, ⟨i + 1, h⟩ => part_unfoldArgs rest ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem unfoldArgs_exchange : {as : List (MetaArity S)} → {Γ : Ctx S} → (args : Args (signature S e) as Γ) → (i : Fin as.length) →
    (v : Term (signature S e) ((as.get i).1 ++ Γ) (as.get i).2) → unfoldArgs T (exchange args i v) = exchange (unfoldArgs T args) i (unfold T v)
  | _ :: _, _, .cons _ _, ⟨0, _⟩, _ => rfl
  | _ :: _, _, .cons t rest, ⟨i + 1, h⟩, v => congrArg (Args.cons (unfold T t)) (unfoldArgs_exchange rest ⟨i, Nat.lt_of_succ_lt_succ h⟩ v)

/-- An instance, written out, is an instance of the scheme written out. -/
theorem unfold_instanceOf {V : Type} {d : V → MetaArity S} {Γ : Ctx S} {s : S.Srt} (a : OpenAssignment d e Γ) (t : Term (signature S d) [] s) :
    unfold T (instanceOf a t) = instanceOf (fun i => unfold T (a i)) (unfold T t) := by
  rw [unfold_act]
  exact congrArg (fun sigma => act _ _ sigma _) (emptySub_unique (U := signature S e) _)

theorem unfold_instanceOf_unfold (settled : Settled T) {V : Type} {d : V → MetaArity S} {Γ : Ctx S} {s : S.Srt} (a : OpenAssignment d e Γ)
    (t : Term (signature S d) [] s) : unfold T (instanceOf a (unfold T t)) = unfold T (instanceOf a t) := by
  rw [unfold_instanceOf, unfold_instanceOf, unfold_unfold settled]

variable (T) in
/-- The rule with all definitions written out. -/
def Scheme.written (r : Scheme S) : Scheme S := { r with left := unfold T r.left, right := unfold T r.right }

variable (T) in
/-- The condition says the same about terms that differ only in how they are written. -/
def Scheme.Fair (r : Scheme S) : Prop :=
  ∀ {W : Type} {e : W → MetaArity S} {Γ : Ctx S} (a : OpenAssignment r.unknowns e Γ), r.holds a → r.holds fun i => unfold T (a i)

variable {R : Scheme S → Prop} {through : {s : S.Srt} → S.Op s → ℕ → Prop}

variable (T R) in
/-- The program with all definitions written out. -/
def Written (r : Scheme S) : Prop := ∃ r₀, R r₀ ∧ r = r₀.written T

/-- A step can be written out. -/
theorem step_written (fair : ∀ r, R r → r.Fair T) (shut : ∀ {s : S.Srt} (o : S.Op s) (i : ℕ), through o i → T o = none)
    {Γ : Ctx S} {s : S.Srt} {t u : Term (signature S e) Γ s} (step : Step R through t u) :
    Step (Written T R) through (unfold T t) (unfold T u) := by
  induction step with
  | @here Γ r t u rule fires =>
    obtain ⟨a, holds, rfl, rfl⟩ := fires
    exact .here (r := r.written T) ⟨r, rule, rfl⟩ ⟨fun i => unfold T (a i), fair r rule a holds, unfold_instanceOf a _, unfold_instanceOf a _⟩
  | @inside Γ s o args i v lets _ ih =>
    rw [unfold_inl_none (shut o i lets), unfold_inl_none (shut o i lets), unfoldArgs_exchange]
    exact .inside lets (by rw [part_unfoldArgs]; exact ih)

/-- A step of the program written out is a step of the program for terms that are written in some other way. -/
theorem step_of_written (settled : Settled T) (shut : ∀ {s : S.Srt} (o : S.Op s) (i : ℕ), through o i → T o = none)
    {Γ : Ctx S} {s : S.Srt} {x v : Term (signature S e) Γ s} (step : Step (Written T R) through x v) (out : unfold T x = x) :
    ∃ t u, Step R through t u ∧ unfold T t = x ∧ unfold T u = unfold T v := by
  induction step with
  | here rule fires =>
    obtain ⟨r, own, rfl⟩ := rule
    obtain ⟨a, holds, rfl, rfl⟩ := fires
    refine ⟨instanceOf a r.left, instanceOf a r.right, .here (r := r) own ⟨a, holds, rfl, rfl⟩, ?_, ?_⟩
    · exact (unfold_instanceOf_unfold settled a r.left).symm.trans out
    · exact (unfold_instanceOf_unfold settled a r.right).symm
  | @inside Γ s o args i v lets _ ih =>
    rw [unfold_inl_none (shut o i lets)] at out
    injection out with _ _ _ out
    obtain ⟨t, u, step, before, after⟩ := ih (by rw [← part_unfoldArgs, out])
    refine ⟨.op (.inl o) (exchange args i t), .op (.inl o) (exchange args i u), ?_, ?_, ?_⟩
    · have := Step.inside (R := R) (through := through) (o := o) (args := exchange args i t) (i := i) (v := u) lets (by rw [part_exchange]; exact step)
      rwa [exchange_exchange] at this
    · rw [unfold_inl_none (shut o i lets), unfoldArgs_exchange, out, before, exchange_part]
    · rw [unfold_inl_none (shut o i lets), unfold_inl_none (shut o i lets), unfoldArgs_exchange, unfoldArgs_exchange, after]

/-- **Steps up to definitions are steps of the program with the definitions written out.**  On the left a term is first
written in another way, then a rule is applied, and then the result is written in another way. -/
theorem step_up_to_definitions_iff (settled : Settled T) (fair : ∀ r, R r → r.Fair T)
    (shut : ∀ {s : S.Srt} (o : S.Op s) (i : ℕ), through o i → T o = none) {Γ : Ctx S} {s : S.Srt} {t u : Term (signature S e) Γ s} :
    (∃ t₁ u₁, unfold T t₁ = unfold T t ∧ Step R through t₁ u₁ ∧ unfold T u₁ = unfold T u) ↔
      ∃ v, Step (Written T R) through (unfold T t) v ∧ unfold T v = unfold T u := by
  constructor
  · rintro ⟨t₁, u₁, before, step, after⟩
    exact ⟨_, before ▸ step_written fair shut step, by rw [unfold_unfold settled, after]⟩
  · rintro ⟨v, step, after⟩
    obtain ⟨t₁, u₁, step, before, rest⟩ := step_of_written settled shut step (unfold_unfold settled t)
    exact ⟨t₁, u₁, before, step, rest.trans after⟩

end Writing

/-! ## Equal by definition -/

section Equality

variable (T : Definitions S)

/-- Equal by the definitions: the least congruence that contains them. -/
inductive Equal : {Γ : Ctx S} → {s : S.Srt} → Term (signature S e) Γ s → Term (signature S e) Γ s → Prop
  | definition {Γ : Ctx S} {s : S.Srt} {o : S.Op s} {t : Term (signature S (S.arity o).get) [] s} (own : T o = some t)
      (xs : Args (signature S e) (S.arity o) Γ) : Equal (.op (.inl o) xs) (withArguments xs t)
  | parts {Γ : Ctx S} {s : S.Srt} {o : (signature S e).Op s} {xs ys : Args (signature S e) ((signature S e).arity o) Γ} :
      (∀ i, Equal (part xs i) (part ys i)) → Equal (.op o xs) (.op o ys)
  | refl {Γ : Ctx S} {s : S.Srt} (t : Term (signature S e) Γ s) : Equal t t
  | symm {Γ : Ctx S} {s : S.Srt} {t u : Term (signature S e) Γ s} : Equal t u → Equal u t
  | trans {Γ : Ctx S} {s : S.Srt} {t u v : Term (signature S e) Γ s} : Equal t u → Equal u v → Equal t v

theorem args_ext {T : Signature} : {as : List (MetaArity T)} → {Γ : Ctx T} → (xs ys : Args T as Γ) → (∀ i, part xs i = part ys i) → xs = ys
  | _, _, .nil, .nil, _ => rfl
  | _ :: as, _, .cons x xs, .cons y ys, same => by
      obtain rfl : x = y := same ⟨0, Nat.succ_pos _⟩
      rw [args_ext xs ys fun i => same i.succ]

variable {T}

theorem Equal.unfold_eq (settled : Settled T) {Γ : Ctx S} {s : S.Srt} {t u : Term (signature S e) Γ s} (equal : Equal T t u) :
    unfold T t = unfold T u := by
  induction equal with
  | definition own xs => rw [unfold_withArguments, settled _ _ own, unfold, unfoldAt, own]
  | @parts _ _ o xs ys _ ih =>
    have same : unfoldArgs T xs = unfoldArgs T ys := args_ext _ _ fun i =>
      (part_unfoldArgs (T := T) xs i).trans ((ih i).trans (part_unfoldArgs (T := T) ys i).symm)
    rcases o with o | o <;> rw [unfold, unfold, same]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ one two => exact one.trans two

mutual
theorem equal_unfold : {Γ : Ctx S} → {s : S.Srt} → (t : Term (signature S e) Γ s) → Equal T t (unfold T t)
  | _, _, .var _ => .refl _
  | _, _, .op (.inl o) xs => by
      have below : Equal T (.op (.inl o) xs : Term (signature S e) _ _) (.op (.inl o) (unfoldArgs T xs)) := .parts fun i => equal_unfoldArgs xs i
      rw [unfold, unfoldAt]
      split
      · next t own => exact below.trans (.definition own _)
      · exact below
  | _, _, .op (.inr i) xs => by
      rw [unfold]
      exact .parts fun i => equal_unfoldArgs xs i

theorem equal_unfoldArgs : {as : List (MetaArity S)} → {Γ : Ctx S} → (xs : Args (signature S e) as Γ) → (i : Fin as.length) →
    Equal T (part xs i) (part (unfoldArgs T xs) i)
  | _ :: _, _, .cons x _, ⟨0, _⟩ => equal_unfold x
  | _ :: _, _, .cons _ xs, ⟨i + 1, h⟩ => equal_unfoldArgs xs ⟨i, Nat.lt_of_succ_lt_succ h⟩
end

/-- **Terms are equal by definition exactly if they are the same when they are written out.** -/
theorem equal_iff (settled : Settled T) {Γ : Ctx S} {s : S.Srt} {t u : Term (signature S e) Γ s} : Equal T t u ↔ unfold T t = unfold T u :=
  ⟨fun equal => equal.unfold_eq settled, fun same => (equal_unfold t).trans (same ▸ (equal_unfold u).symm)⟩

/-- **Steps up to equality by definition are steps of the program written out.** -/
theorem step_up_to_equality_iff {R : Scheme S → Prop} {through : {s : S.Srt} → S.Op s → ℕ → Prop} (settled : Settled T) (fair : ∀ r, R r → r.Fair T)
    (shut : ∀ {s : S.Srt} (o : S.Op s) (i : ℕ), through o i → T o = none) {Γ : Ctx S} {s : S.Srt} {t u : Term (signature S e) Γ s} :
    (∃ t₁ u₁, Equal T t t₁ ∧ Step R through t₁ u₁ ∧ Equal T u₁ u) ↔
      ∃ v, Step (Written T R) through (unfold T t) v ∧ unfold T v = unfold T u := by
  rw [← step_up_to_definitions_iff settled fair shut]
  exact exists₂_congr fun t₁ u₁ => and_congr ((equal_iff settled).trans eq_comm) (and_congr Iff.rfl (equal_iff settled))

end Equality

/-! ## Conditions that ask a judgment -/

section Judgments

/-- A rule of inference: from what the premises say, for some values of the unknowns, follows what the conclusion says.  What a
judgment says is a term as well, with the judgment as its operation. -/
structure Inference (S : Signature) where
  V : Type
  unknowns : V → MetaArity S
  premises : List (Σ s : S.Srt, Term (signature S unknowns) [] s)
  sort : S.Srt
  conclusion : Term (signature S unknowns) [] sort

/-- What can be derived.  `same` says when two ways to write a judgment count as one. -/
inductive Derivable (I : Inference S → Prop) (same : ∀ {Γ : Ctx S} {s : S.Srt}, Term (signature S e) Γ s → Term (signature S e) Γ s → Prop) :
    {Γ : Ctx S} → {s : S.Srt} → Term (signature S e) Γ s → Prop
  | infer {Γ : Ctx S} {r : Inference S} {t : Term (signature S e) Γ r.sort} (a : OpenAssignment r.unknowns e Γ) : I r →
      same t (instanceOf a r.conclusion) → (∀ p ∈ r.premises, Derivable I same (instanceOf a p.2)) → Derivable I same t

variable (T : Definitions S)

/-- A rule of inference with all definitions written out. -/
def Inference.written (r : Inference S) : Inference S :=
  { r with premises := r.premises.map fun p => ⟨p.1, unfold T p.2⟩, conclusion := unfold T r.conclusion }

variable {T}

/-- **What can be derived up to the definitions is what can be derived from the rules written out**, for terms written out. -/
theorem derivable_iff (settled : Settled T) {I : Inference S → Prop} {Γ : Ctx S} {s : S.Srt} {t : Term (signature S e) Γ s} :
    Derivable I (Equal T) t ↔ Derivable (fun r => ∃ r₀, I r₀ ∧ r = r₀.written T) Eq (unfold T t) := by
  constructor
  · intro derivation
    induction derivation with
    | @infer r t a rule same _ ih =>
      refine .infer (r := r.written T) (fun i => unfold T (a i)) ⟨r, rule, rfl⟩ ?_ fun p inside => ?_
      · rw [same.unfold_eq settled]
        exact unfold_instanceOf a _
      · obtain ⟨q, own, rfl⟩ := List.mem_map.mp inside
        exact unfold_instanceOf (T := T) a q.2 ▸ ih q own
  · -- whatever is derived from the rules written out holds of every way to write it
    suffices ∀ {Γ : Ctx S} {s : S.Srt} {x : Term (signature S e) Γ s}, Derivable (fun r => ∃ r₀, I r₀ ∧ r = r₀.written T) Eq x →
        ∀ t, unfold T t = unfold T x → Derivable I (Equal T) t from
      fun derivation => this derivation t (unfold_unfold settled t).symm
    intro Γ s x derivation
    induction derivation with
    | @infer r x a rule same _ ih =>
      obtain ⟨r, own, rfl⟩ := rule
      intro t equal
      refine .infer (r := r) a own ((equal_iff settled).mpr ?_) fun p inside => ?_
      · exact equal.trans ((congrArg _ same).trans (unfold_instanceOf_unfold settled a r.conclusion))
      · exact ih ⟨p.1, unfold T p.2⟩ (List.mem_map.mpr ⟨p, inside, rfl⟩) _ (unfold_instanceOf_unfold settled a p.2).symm

/-- So a condition that asks such a judgment does not depend on how a term is written. -/
theorem fair_of_judgment (settled : Settled T) {I : Inference S → Prop} (r : Scheme S) (p : Σ s : S.Srt, Term (signature S r.unknowns) [] s)
    (asks : ∀ {W : Type} {e : W → MetaArity S} {Γ : Ctx S} (a : OpenAssignment r.unknowns e Γ), r.holds a ↔ Derivable I (Equal T) (instanceOf a p.2)) :
    r.Fair T := by
  intro W e Γ a holds
  have same : unfold T (instanceOf (fun i => unfold T (a i)) p.2) = unfold T (instanceOf a p.2) := by
    rw [unfold_instanceOf, unfold_instanceOf]
    simp only [unfold_unfold settled]
  rw [asks, derivable_iff settled] at holds ⊢
  rw [same]
  exact holds

end Judgments

/-! ## A word that steps would go into -/

namespace Examples

/-- Two jobs, one open and one done, a pair, and a word for something twice. -/
inductive Op : Unit → Type
  | job : Op ()
  | done : Op ()
  | pair : Op ()
  | twice : Op ()

@[reducible] def syn : Signature where
  Srt := Unit
  Op := Op
  arity
    | .job | .done => []
    | .pair => [([], ()), ([], ())]
    | .twice => [([], ())]

/-- The unknown of `twice`, as an argument. -/
abbrev it : Term (signature syn (syn.arity Op.twice).get) ([] ++ []) () := .op (.inr (.mk (0 : Fin 1))) .nil

/-- `Twice $x = Pair $x $x`. -/
def twice : Definitions syn := fun _ o => match o with
  | .twice => some (.op (.inl Op.pair) (.cons (bs := []) it (.cons (bs := []) it .nil)))
  | _ => none

/-- `job ~> done`. -/
def work : Scheme syn where
  V := Empty
  unknowns := Empty.elim
  sort := ()
  left := .op (.inl Op.job) .nil
  right := .op (.inl Op.done) .nil
  holds _ := True

/-- Terms without unknowns. -/
abbrev Thing := Term (signature syn (Empty.elim : Empty → MetaArity syn)) [] ()

abbrev both (a b : Thing) : Thing := .op (.inl Op.pair) (.cons (bs := []) a (.cons (bs := []) b .nil))
abbrev job : Thing := .op (.inl Op.job) .nil
abbrev done : Thing := .op (.inl Op.done) .nil

theorem twice_settled : Settled twice := by
  rintro _ (_ | _ | _ | _) t own <;> cases own
  rfl

theorem unfold_twice_job : unfold twice (.op (.inl Op.twice) (.cons (bs := []) job .nil) : Thing) = both job job := rfl

/-- `Twice job` lets steps go to its argument, `pair` does not. -/
def into (word : Bool) : {s : syn.Srt} → syn.Op s → ℕ → Prop := fun o _ => o = .twice ∧ word = true

theorem no_step_of_pair (a b u : Thing) (R : Scheme syn → Prop) (only : ∀ r, R r → r = work) (word : Bool) :
    ¬ Step (S := syn) R (into word) (both a b) u := by
  intro step
  rcases Step.cases_op (S := syn) step with ⟨r, same, rule, fires⟩ | ⟨_, lets, -⟩
  · obtain rfl := only _ rule
    obtain ⟨_, -, before, -⟩ := fires
    have before : both a b = job := before
    injection before with _ _ head _
    exact absurd (Sum.inl.inj head) (by simp)
  · exact absurd lets (by simp)

/-- **If the word lets steps through, writing it out changes what can happen.**  `Twice job` takes a step to `Twice done`,
which changes both copies at once.  Written out it is `Pair job job`, and that takes no step at all. -/
theorem both_at_once :
    Step (S := syn) (fun r => r = work) (into true) (.op (.inl Op.twice) (.cons (bs := []) job .nil) : Thing) (.op (.inl Op.twice) (.cons (bs := []) done .nil)) ∧
      ∀ u, ¬ Step (S := syn) (Written twice fun r => r = work) (into true) (unfold twice (.op (.inl Op.twice) (.cons (bs := []) job .nil) : Thing)) u := by
  constructor
  · have own : Step (S := syn) (fun r => r = work) (into true) (job : Thing) done := .here (r := work) rfl ⟨fun i => i.elim, trivial, rfl, rfl⟩
    exact Step.inside (S := syn) (o := Op.twice) (args := .cons (bs := []) job .nil) (i := (0 : Fin 1)) ⟨rfl, rfl⟩ own
  · rw [unfold_twice_job]
    refine fun u => no_step_of_pair job job u _ (fun r ⟨r₀, own, same⟩ => ?_) true
    rw [same, own]
    rfl

end Examples

end Mettapedia.OSLF.Binding.ContextualFamily.StepsUpToDefinitions
