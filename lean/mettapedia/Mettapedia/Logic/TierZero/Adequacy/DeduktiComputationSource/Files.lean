module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.WrittenTerms
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Definitions
public import Mettapedia.GSLT.Dedukti.TypingSubstitution
public import Mettapedia.GSLT.Dedukti.TypePreservation
import all Init.Data.Repr

/-!
# What Dedukti's kernel accepts of a file

The kernel answers a question with a term that has all its parts: `checks(t, A)` with `u`, which is `t` where every
function has the type of its variable (`completes_of_checks`). The theorems are about `u`.

* `typed_of_file`: if the kernel answers `checks(t, A)` with `u` from what a file may tell it of a signature `Θ`, then
  `u` has the type `A` modulo `Θ`. `computed_of_file`, `sorted_of_file` and `convertible_of_file` say the same for its
  other answers.
* `definition_adds_nothing`: if the kernel has checked `A` and `t : A`, then the declaration `c : A := t` adds nothing
  to what can be typed without `c`.
* `Accepts` is a whole file: constants, definitions, theorems and rewrite rules in any order, each accepted in the
  signature that the entries before it declare. `checked_of_accepts` says what holds of an accepted file, and `Checked`
  lists it: the entries are those of the file, where every function has got the type of its variable. Every entry is
  right in the signature that the file declares, and every theorem has a proof in the signature that has only the
  constants and the rewrite rules of the file.

What Dedukti asks of the rewrite rules is not claimed. That they keep types, and that computing is confluent, are
hypotheses of the one part of `Checked` that needs them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule Interpretation Avoids Reduces WellFormedCtx
  typePreservation_reduces)
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts)
open CodedDerivations (AnswersWith Concerns)
open FamilyFormation (Instances)
open FamilyFormation.WrittenOut (T)
open DeduktiLogicSource (InScope declare New unfold unfold_avoiding scoped_of_typed declare_closed declare_extends
  typed_declare_iff)

variable {V : Type}

/-! ## Answers -/

/-- Close `Concerns formers claimed q`: the judgment of `q` has a claim. -/
local macro "concerned" : tactic => `(tactic| (show claimed _ = true; kernel_rfl))

section
variable {Θ : Theory} [DecidableEq V] (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
  {C : GuardedPremises.Interpretation (names (V := V))} {told : Instances Judged (names (V := V))}
  (from_file : ∀ ps q, told ps q → Tells Θ ps q)
include bodies types from_file

set_option smartUnfolding false in
/-- **What the kernel answers from a file follows from the signature of the file**, for all judgments with a claim. -/
theorem follows_of_file {q : Query Judged (names (V := V))} (here : Concerns formers claimed q)
    (answered : AnswersWith kernel C told q) : Follows Θ q :=
  follows_of_answer (fun ps q it => tells_asked (from_file ps q it))
    (fun ps q it => follows_told bodies types (from_file ps q it)) here answered

variable {Δ : Ctx} {hs : Facts Judged (names (V := V)) (scopeIn Δ)} (declared : HasContext Δ hs) (context : InScope Δ)
include declared context

section
variable {u A : LF.Term} (term : LF.WellScoped Δ.length u) (type : LF.WellScoped Δ.length A)
include term type

set_option smartUnfolding false in
/-- **What the kernel checks has its type.** The kernel is told only what a file may tell of the signature `Θ`, and the
variables are declared with the types of the context `Δ`. If it answers `checks(t, A)` with `u`, then `u` has the type
`A` in `Δ` modulo `Θ`. -/
theorem typed_of_file {t : T names (scopeIn Δ) expr}
    (checked : AnswersWith kernel C told ⟨scopeIn Δ, hs, checks t (expression Δ A) (expression Δ u)⟩) :
    LambdaPiModulo Θ Δ u A :=
  typed_of_follows bodies types declared context term type
    ((checks_iff (follows_holds Θ)).mp (follows_of_file bodies types from_file (by concerned) checked))

set_option smartUnfolding false in
/-- **What it computes is a type of the term.** -/
theorem computed_of_file {t : T names (scopeIn Δ) expr}
    (computed : AnswersWith kernel C told ⟨scopeIn Δ, hs, typeOf t (expression Δ u) (expression Δ A)⟩) :
    LambdaPiModulo Θ Δ u A :=
  typed_of_follows bodies types declared context term type
    ((typeOf_iff (follows_holds Θ)).mp (follows_of_file bodies types from_file (by concerned) computed))

set_option smartUnfolding false in
/-- **What it compares is convertible.** -/
theorem convertible_of_file
    (compared : AnswersWith kernel C told ⟨scopeIn Δ, hs, same (expression Δ u) (expression Δ A)⟩) : Conv Θ u A :=
  convertible_of_follows bodies types declared context term type
    ((same_iff (follows_holds Θ)).mp (follows_of_file bodies types from_file (by concerned) compared))
end

set_option smartUnfolding false in
/-- **What it accepts as a type is one.** -/
theorem sorted_of_file {A : LF.Term} (type : LF.WellScoped Δ.length A) {B : T names (scopeIn Δ) expr} {s : LF.Srt}
    (accepted : AnswersWith kernel C told ⟨scopeIn Δ, hs, sorted B (expression Δ A) (universeOf s)⟩) :
    LambdaPiModulo Θ Δ A (.srt s) := by
  refine typed_of_follows bodies types declared context type .srt ?_
  refine cast (congrArg (fun S => Follows Θ ⟨scopeIn Δ, hs, typed (expression Δ A) S⟩) (expression_eq Δ (.srt s)).symm)
    ((sorted_iff (follows_holds Θ)).mp (follows_of_file bodies types from_file (by concerned) accepted))
end

/-! ## Definitions and theorems -/

section
variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V))) (Θ : Theory)

set_option smartUnfolding false in
/-- An answer of the kernel, from what a file may tell it of the signature `Θ`. -/
abbrev Answered (q : Query Judged (names (V := V))) : Prop := AnswersWith kernel C (Tells Θ) q

/-- **The kernel has accepted `A` as a type**: it is what the kernel answers for the type `w` that the file writes. -/
structure AcceptedType (w : Written) (A : LF.Term) : Prop where
  inScope : w.WellScoped 0
  closed : LF.WellScoped 0 A
  sorted : ∃ s, Answered C Θ ⟨[], [], sorted (w.expression []) (expression [] A) (universeOf s)⟩

/-- **The kernel has accepted `t` as a term of the type `A`**: it is what the kernel answers for the term `v` that the
file writes, when it checks `v` against `A` or computes the type of `v`. -/
structure AcceptedTerm (A : LF.Term) (v : Written) (t : LF.Term) : Prop where
  inScope : v.WellScoped 0
  closed : LF.WellScoped 0 t
  checked : Answered C Θ ⟨[], [], checks (v.expression []) (expression [] A) (expression [] t)⟩ ∨
    Answered C Θ ⟨[], [], typeOf (v.expression []) (expression [] t) (expression [] A)⟩
end

section
variable {Θ : Theory} [DecidableEq V] (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
  {C : GuardedPremises.Interpretation (names (V := V))} {c : String} {w v : Written} {A t : LF.Term}

/-- **An accepted type is the one in the file.** -/
theorem AcceptedType.completes (type : AcceptedType C Θ w A) : Completes w A := by
  obtain ⟨s, accepted⟩ := type.sorted
  exact completes_of_sorted (C := C) (told := Tells Θ) (Δ := []) (hs := []) (s := universeOf s) (fun _ _ => id)
    hasContext_nil type.inScope type.closed (kernel! accepted)

/-- **An accepted term is the one in the file.** -/
theorem AcceptedTerm.completes (term : AcceptedTerm C Θ A v t) : Completes v t := by
  rcases term.checked with checked | computed
  · exact completes_of_checks (C := C) (told := Tells Θ) (Δ := []) (hs := []) (A := expression [] A) (fun _ _ => id)
      hasContext_nil term.inScope term.closed (kernel! checked)
  · exact completes_of_type (C := C) (told := Tells Θ) (Δ := []) (hs := []) (A := expression [] A) (fun _ _ => id)
      hasContext_nil term.inScope term.closed (kernel! computed)

include bodies types

theorem AcceptedType.typed (type : AcceptedType C Θ w A) : ∃ s, LambdaPiModulo Θ [] A (.srt s) := by
  obtain ⟨s, accepted⟩ := type.sorted
  exact ⟨s, sorted_of_file (C := C) (told := Tells Θ) (Δ := []) (hs := []) (B := w.expression []) bodies types
    (fun _ _ => id) hasContext_nil trivial type.closed (kernel! accepted)⟩

theorem AcceptedTerm.typed (term : AcceptedTerm C Θ A v t) (type : AcceptedType C Θ w A) :
    LambdaPiModulo Θ [] t A := by
  rcases term.checked with checked | computed
  · exact typed_of_file (C := C) (told := Tells Θ) (Δ := []) (hs := []) (t := v.expression []) bodies types
      (fun _ _ => id) hasContext_nil trivial term.closed type.closed (kernel! checked)
  · exact computed_of_file (C := C) (told := Tells Θ) (Δ := []) (hs := []) (t := v.expression []) bodies types
      (fun _ _ => id) hasContext_nil trivial term.closed type.closed (kernel! computed)

/-- **A declaration that the kernel has checked adds nothing**: what does not mention `c` has the same types with it and
without it. The declaration may keep its body or not. -/
theorem definition_adds_nothing (new : New Θ c) (type : AcceptedType C Θ w A) (term : AcceptedTerm C Θ A v t)
    {b : Option LF.Term} (given : b = some t ∨ b = none) {Δ : Ctx} (context : InScope Δ) {s B : LF.Term}
    (inside : LF.WellScoped Δ.length B) (avoids : ∀ X ∈ s :: B :: Δ, Avoids c X) :
    LambdaPiModulo (declare Θ c A b) Δ s B ↔ LambdaPiModulo Θ Δ s B := by
  obtain ⟨_, formed⟩ := type.typed bodies types
  exact typed_declare_iff bodies types formed (term.typed bodies types type) given new context inside avoids

/-- `c`, read as `t`, keeps what the signature says and all types. -/
theorem unfold_respects (new : New Θ c) (closed : LF.WellScoped 0 t) {s : LF.Srt}
    (formed : LambdaPiModulo Θ [] A (.srt s)) (typing : LambdaPiModulo Θ [] t A) {b : Option LF.Term}
    (given : b = some t ∨ b = none) : (unfold c closed).Respects (declare Θ c A b) Θ ∧
      (unfold c closed).Typed LFProfile.standardLF (declare Θ c A b) Θ := by
  have itself : (unfold c closed).meaning c = t := ite_eq_left rfl
  have others {n : String} (other : n ≠ c) : (unfold c closed).meaning n = .con n := ite_eq_right other
  have avoidsA := (scoped_of_typed formed).2 c new.undeclared
  have avoidst := (scoped_of_typed typing).2 c new.undeclared
  refine ⟨⟨fun n s found => ?_, fun r member assignment => ?_⟩, .of_closed_constants
    (declare_closed bodies types formed typing given).2 bodies types fun n B found => ?_⟩
  · dsimp only [declare] at found
    split at found
    · next same =>
      subst same
      obtain rfl : t = s := by
        rcases given with rfl | rfl
        · exact Option.some.inj found
        · cases found
      rw [itself, unfold_avoiding _ avoidst]
      exact .refl _
    · next other =>
      rw [others other, unfold_avoiding _ (new.body n s found).2]
      exact .rel _ _ (.root (.delta found))
  · have avoids := new.rule r member
    rw [Dedukti.inst, Dedukti.inst, Interpretation.apply_instantiate, Interpretation.apply_instantiate,
      unfold_avoiding _ avoids.1, unfold_avoiding _ avoids.2]
    exact Conv.rule (theory := Θ) member _
  · dsimp only [declare] at found
    split at found
    · next same =>
      subst same
      obtain rfl := Option.some.inj found
      rw [itself, unfold_avoiding _ avoidsA]
      exact typing
    · next other =>
      rw [others other, unfold_avoiding _ (new.constType n B found).2]
      exact .con found
end

/-! ## Whole files -/

/-- **An entry of a file as the file writes it.** A definition can leave out its type. The rewrite rules are taken as
they are, with all their parts. -/
inductive WrittenEntry
  /-- `c : A`. -/
  | constant (c : String) (A : Written)
  /-- `c : A := t` or `c := t`. -/
  | definition (c : String) (A : Option Written) (t : Written)
  /-- A theorem `c : A` with its proof `t`. -/
  | statement (c : String) (A t : Written)
  /-- Rewrite rules that are declared together. -/
  | rules (rs : List RewriteRule)

/-- **An entry of a file**, with the terms that the kernel has answered. A symbol that is associative and commutative is
a constant with the rules `commutes` and `associates`, and with `absorbs` if it has a unit. -/
inductive Entry
  /-- `c : A`. -/
  | constant (c : String) (A : LF.Term)
  /-- `c : A := t`. -/
  | definition (c : String) (A t : LF.Term)
  /-- A theorem `c : A` with its proof `t`. Later entries see only its statement. -/
  | statement (c : String) (A t : LF.Term)
  /-- Rewrite rules that are declared together. -/
  | rules (rs : List RewriteRule)

/-- An entry in which nothing is left out. -/
def Entry.written : Entry → WrittenEntry
  | .constant c A => .constant c (.full A)
  | .definition c A t => .definition c (some (.full A)) (.full t)
  | .statement c A t => .statement c (.full A) (.full t)
  | .rules rs => .rules rs

/-- **An entry with the terms that the kernel has answered is the entry of the file**: the name is the same, and the
terms are those of the file, where every function has got the type of its variable. If a definition leaves out its type,
nothing is said about it here. -/
inductive Entry.Completes : WrittenEntry → Entry → Prop
  | constant {c : String} {w : Written} {A : LF.Term} (type : DeduktiComputationSource.Completes w A) :
      Completes (.constant c w) (.constant c A)
  | definition {c : String} {w : Option Written} {v : Written} {A t : LF.Term}
      (type : ∀ B, w = some B → DeduktiComputationSource.Completes B A)
      (term : DeduktiComputationSource.Completes v t) : Completes (.definition c w v) (.definition c A t)
  | statement {c : String} {w v : Written} {A t : LF.Term} (type : DeduktiComputationSource.Completes w A)
      (term : DeduktiComputationSource.Completes v t) : Completes (.statement c w v) (.statement c A t)
  | rules (rs : List RewriteRule) : Completes (.rules rs) (.rules rs)

/-- **An entry in which nothing is left out stays as it is.** -/
theorem Entry.completes_written {e e' : Entry} : Completes e.written e' ↔ e' = e := by
  constructor
  · intro completes
    cases e with
    | constant c A => cases completes with | constant type => rw [completes_full.mp type]
    | definition c A t =>
      cases completes with | definition type term => rw [completes_full.mp (type _ rfl), completes_full.mp term]
    | statement c A t =>
      cases completes with | statement type term => rw [completes_full.mp type, completes_full.mp term]
    | rules rs => cases completes; rfl
  · rintro rfl
    cases e' with
    | constant c A => exact .constant (completes_itself A)
    | definition c A t =>
      exact .definition (fun B same => Option.some.inj same ▸ completes_itself A) (completes_itself t)
    | statement c A t => exact .statement (completes_itself A) (completes_itself t)
    | rules rs => exact .rules rs

/-- A signature with further rewrite rules. -/
def addRules (Θ : Theory) (rs : List RewriteRule) : Theory where
  constType := Θ.constType
  body := Θ.body
  rule r := Θ.rule r ∨ r ∈ rs

section
variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V)))

/-- **The kernel accepts a file**, one entry after the other, each from what the entries before it have told. The last
entry stands first. The first list has the entries as the file writes them, and the second one has them with the terms
that the kernel has answered. If a definition leaves out its type, it is the one that the kernel has computed. The file
declares the signature `Θ`.

`Θ₀` is the signature that has only the constants and the rewrite rules of the file. `I` reads the name of a definition
as the term that it stands for and the name of a theorem as its proof, and every other constant as itself. What the
constants and rules of `Θ₀` say of defined names is written without these names.

Nothing is asked of the rewrite rules. -/
inductive Accepts : List WrittenEntry → List Entry → Theory → Theory → Interpretation → Prop
  | start : Accepts [] [] .empty .empty .id
  | constant {ws : List WrittenEntry} {es : List Entry} {Θ Θ₀ : Theory} {I : Interpretation} {c : String} {w : Written}
      {A : LF.Term} (before : Accepts ws es Θ Θ₀ I) (new : New Θ c) (type : AcceptedType C Θ w A) :
      Accepts (.constant c w :: ws) (.constant c A :: es) (declare Θ c A none) (declare Θ₀ c (I.apply A) none) I
  | definition {ws : List WrittenEntry} {es : List Entry} {Θ Θ₀ : Theory} {I : Interpretation} {c : String}
      {w : Option Written} {v : Written} {A t : LF.Term} (before : Accepts ws es Θ Θ₀ I) (new : New Θ c)
      (type : AcceptedType C Θ (w.getD (.full A)) A) (term : AcceptedTerm C Θ A v t) :
      Accepts (.definition c w v :: ws) (.definition c A t :: es) (declare Θ c A (some t)) Θ₀
        (I.comp (unfold c term.closed))
  | statement {ws : List WrittenEntry} {es : List Entry} {Θ Θ₀ : Theory} {I : Interpretation} {c : String}
      {w v : Written} {A t : LF.Term} (before : Accepts ws es Θ Θ₀ I) (new : New Θ c) (type : AcceptedType C Θ w A)
      (term : AcceptedTerm C Θ A v t) :
      Accepts (.statement c w v :: ws) (.statement c A t :: es) (declare Θ c A none) Θ₀ (I.comp (unfold c term.closed))
  | rules {ws : List WrittenEntry} {es : List Entry} {Θ Θ₀ : Theory} {I : Interpretation} (rs : List RewriteRule)
      (before : Accepts ws es Θ Θ₀ I) :
      Accepts (.rules rs :: ws) (.rules rs :: es) (addRules Θ rs)
        (addRules Θ₀ (rs.map fun r => ⟨I.apply r.lhs, I.apply r.rhs⟩)) I
end

/-- **The entries of an accepted file are those that the file writes**, one after the other. -/
theorem Accepts.completes [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))}
    {ws : List WrittenEntry} {es : List Entry} {Θ Θ₀ : Theory} {I : Interpretation} (accepts : Accepts C ws es Θ Θ₀ I) :
    List.Forall₂ Entry.Completes ws es := by
  induction accepts with
  | start => exact .nil
  | constant _ _ type others => exact .cons (.constant type.completes) others
  | definition _ _ type term others =>
    exact .cons (.definition (fun _ same => by subst same; exact type.completes) term.completes) others
  | statement _ _ type term others => exact .cons (.statement type.completes term.completes) others
  | rules rs _ others => exact .cons (.rules rs) others

/-- **An entry is right in the signature `Θ`**: it is declared there, the type of a constant is a type, and a definition
or a proof has the type that is stated. -/
def Entry.Right (Θ : Theory) : Entry → Prop
  | .constant c A => Θ.constType c = some A ∧ ∃ s, LambdaPiModulo Θ [] A (.srt s)
  | .definition c A t => Θ.constType c = some A ∧ Θ.body c = some t ∧ (∃ s, LambdaPiModulo Θ [] A (.srt s)) ∧
      LambdaPiModulo Θ [] t A
  | .statement c A t => Θ.constType c = some A ∧ (∃ s, LambdaPiModulo Θ [] A (.srt s)) ∧ LambdaPiModulo Θ [] t A
  | .rules rs => ∀ r ∈ rs, Θ.rule r

/-- It stays right in a larger signature. -/
theorem Entry.Right.mono {Θ Θ' : Theory} (larger : Θ.Extends Θ') : ∀ {e : Entry}, e.Right Θ → e.Right Θ'
  | .constant _ _, ⟨found, s, type⟩ => ⟨larger.constType _ _ found, s, type.mono (LFProfile.Subsumed.refl _) larger⟩
  | .definition _ _ _, ⟨found, body, ⟨s, type⟩, term⟩ => ⟨larger.constType _ _ found, larger.body _ _ body,
      ⟨s, type.mono (LFProfile.Subsumed.refl _) larger⟩, term.mono (LFProfile.Subsumed.refl _) larger⟩
  | .statement _ _ _, ⟨found, ⟨s, type⟩, term⟩ => ⟨larger.constType _ _ found,
      ⟨s, type.mono (LFProfile.Subsumed.refl _) larger⟩, term.mono (LFProfile.Subsumed.refl _) larger⟩
  | .rules _, all => fun r mem => larger.rule r (all r mem)

theorem addRules_extends (Θ : Theory) (rs : List RewriteRule) : Θ.Extends (addRules Θ rs) :=
  ⟨fun _ _ => id, fun _ _ => id, fun _ => .inl⟩

/-! ### New names -/

/-- Whether a constant occurs in a term. -/
def decideAvoids (c : String) : (t : LF.Term) → Decidable (Avoids c t)
  | .con other => inferInstanceAs (Decidable (other ≠ c))
  | .srt _ => .isTrue trivial
  | .var _ => .isTrue trivial
  | .pi A B => @instDecidableAnd _ _ (decideAvoids c A) (decideAvoids c B)
  | .lam A t => @instDecidableAnd _ _ (decideAvoids c A) (decideAvoids c t)
  | .app f a => @instDecidableAnd _ _ (decideAvoids c f) (decideAvoids c a)

instance (c : String) : DecidablePred (Avoids c) := decideAvoids c

/-- An entry does not mention the name `c`. -/
def Entry.Avoids (c : String) : Entry → Prop
  | .constant n A => n ≠ c ∧ Dedukti.Avoids c A
  | .definition n A t => n ≠ c ∧ Dedukti.Avoids c A ∧ Dedukti.Avoids c t
  | .statement n A t => n ≠ c ∧ Dedukti.Avoids c A ∧ Dedukti.Avoids c t
  | .rules rs => ∀ r ∈ rs, Dedukti.Avoids c r.lhs ∧ Dedukti.Avoids c r.rhs

instance (c : String) : DecidablePred (Entry.Avoids c)
  | .constant n A => inferInstanceAs (Decidable (n ≠ c ∧ Dedukti.Avoids c A))
  | .definition n A t => inferInstanceAs (Decidable (n ≠ c ∧ Dedukti.Avoids c A ∧ Dedukti.Avoids c t))
  | .statement n A t => inferInstanceAs (Decidable (n ≠ c ∧ Dedukti.Avoids c A ∧ Dedukti.Avoids c t))
  | .rules rs => inferInstanceAs (Decidable (∀ r ∈ rs, Dedukti.Avoids c r.lhs ∧ Dedukti.Avoids c r.rhs))

theorem new_declare {Θ : Theory} {c n : String} {A : LF.Term} {b : Option LF.Term} (new : New Θ c) (other : n ≠ c)
    (type : Avoids c A) (term : ∀ t, b = some t → Avoids c t) : New (declare Θ n A b) c := by
  refine ⟨fun m B found => ?_, fun m t found => ?_, new.rule⟩ <;> dsimp only [declare] at found <;> split at found
  · next same => exact ⟨same ▸ other, Option.some.inj found ▸ type⟩
  · exact new.constType m B found
  · next same => exact ⟨same ▸ other, term t found⟩
  · exact new.body m t found

/-- **A name that no entry of a file mentions is new.** -/
theorem Accepts.new [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))}
    {ws : List WrittenEntry} {es : List Entry} {Θ Θ₀ : Theory} {I : Interpretation} (accepts : Accepts C ws es Θ Θ₀ I)
    {c : String} (absent : ∀ e ∈ es, e.Avoids c) : New Θ c := by
  induction accepts with
  | start => exact ⟨fun _ _ found => (by cases found), fun _ _ found => (by cases found), fun _ => False.elim⟩
  | constant _ _ _ new =>
    obtain ⟨⟨other, type⟩, rest⟩ := List.forall_mem_cons.mp absent
    exact new_declare (new rest) other type fun _ none => nomatch none
  | definition _ _ _ _ new =>
    obtain ⟨⟨other, type, term⟩, rest⟩ := List.forall_mem_cons.mp absent
    exact new_declare (new rest) other type fun _ same => Option.some.inj same ▸ term
  | statement _ _ _ _ new =>
    obtain ⟨⟨other, type, _⟩, rest⟩ := List.forall_mem_cons.mp absent
    exact new_declare (new rest) other type fun _ none => nomatch none
  | rules rs _ new =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp absent
    exact ⟨(new rest).constType, (new rest).body, fun r member => member.elim ((new rest).rule r) (here r)⟩

/-! ### The theorem -/

/-- What holds between the signature of a file, the signature of its constants and rules, and the reading of its
definitions and theorems. -/
structure Rests (Θ Θ₀ : Theory) (I : Interpretation) : Prop where
  bodies : Θ.ClosedBodies
  types : Θ.ClosedTypes
  respects : I.Respects Θ Θ₀
  typed : I.Typed LFProfile.standardLF Θ Θ₀
  undeclared : ∀ c, Θ.constType c = none → Θ₀.constType c = none ∧ I.meaning c = .con c
  unfolded : ∀ c, Θ₀.body c = none
  formed : Θ.FormedSignature LFProfile.standardLF
  defined : Θ.TypedBodies LFProfile.standardLF

/-- A signature with one more declaration has types and typed definitions, if the declaration has. -/
theorem formed_declare {Θ : Theory} {c : String} {A : LF.Term} {b : Option LF.Term} {s : LF.Srt} (new : New Θ c)
    (formed : Θ.FormedSignature LFProfile.standardLF) (defined : Θ.TypedBodies LFProfile.standardLF)
    (type : LambdaPiModulo Θ [] A (.srt s)) (term : ∀ t, b = some t → LambdaPiModulo Θ [] t A) :
    (declare Θ c A b).FormedSignature LFProfile.standardLF ∧ (declare Θ c A b).TypedBodies LFProfile.standardLF := by
  have larger := declare_extends new (A := A) (b := b)
  refine ⟨fun n B found => ?_, fun n t B body found => ?_⟩
  · dsimp only [declare] at found
    split at found
    · obtain rfl := Option.some.inj found
      exact ⟨s, type.mono (LFProfile.Subsumed.refl _) larger⟩
    · obtain ⟨s', type'⟩ := formed n B found
      exact ⟨s', type'.mono (LFProfile.Subsumed.refl _) larger⟩
  · dsimp only [declare] at body found
    split at found
    · next same =>
      rw [ite_eq_left same] at body
      obtain rfl := Option.some.inj found
      exact (term t body).mono (LFProfile.Subsumed.refl _) larger
    · next other =>
      rw [ite_eq_right other] at body
      exact (defined n t B body found).mono (LFProfile.Subsumed.refl _) larger

section
variable {Θ Θ₀ : Theory} {I : Interpretation} (rests : Rests Θ Θ₀ I)
include rests

theorem Rests.constant {c : String} {A : LF.Term} (new : New Θ c) (closed : LF.WellScoped 0 A) {s : LF.Srt}
    (type : LambdaPiModulo Θ [] A (.srt s)) :
    Rests (declare Θ c A none) (declare Θ₀ c (I.apply A) none) I := by
  obtain ⟨absent, itself⟩ := rests.undeclared c new.undeclared
  obtain ⟨formed, defined⟩ := formed_declare new rests.formed rests.defined type (b := none) fun _ none => nomatch none
  have larger : Θ₀.Extends (declare Θ₀ c (I.apply A) none) := by
    refine ⟨fun n B found => ?_, fun n t found => ?_, fun _ => id⟩
    · refine (ite_eq_right fun same => ?_).trans found
      rw [same, absent] at found
      cases found
    · rw [rests.unfolded n] at found
      cases found
  refine ⟨fun n t found => ?_, fun n B found => ?_, ⟨fun n t found => ?_, fun r member κ => ?_⟩,
    ⟨fun n B found Γ => ?_⟩, fun n found => ?_, fun n => ?_, formed, defined⟩
  · dsimp only [declare] at found
    split at found
    · cases found
    · exact rests.bodies n t found
  · dsimp only [declare] at found
    split at found
    · exact Option.some.inj found ▸ closed
    · exact rests.types n B found
  · dsimp only [declare] at found
    split at found
    · cases found
    · exact (rests.respects.body n t found).mono larger
  · exact (rests.respects.rule r member κ).mono larger
  · dsimp only [declare] at found
    split at found
    · next same =>
      subst same
      obtain rfl := Option.some.inj found
      rw [itself]
      exact .con (ite_eq_left rfl)
    · exact (rests.typed.constType n B found Γ).mono (LFProfile.Subsumed.refl _) larger
  · dsimp only [declare] at found ⊢
    split at found
    · cases found
    · next other =>
      obtain ⟨absent, itself⟩ := rests.undeclared n found
      exact ⟨(ite_eq_right other).trans absent, itself⟩
  · dsimp only [declare]
    split
    · rfl
    · exact rests.unfolded n

theorem Rests.unfold {c : String} {A t : LF.Term} (new : New Θ c) (closed : LF.WellScoped 0 t) {s : LF.Srt}
    (formed : LambdaPiModulo Θ [] A (.srt s)) (typing : LambdaPiModulo Θ [] t A) {b : Option LF.Term}
    (given : b = some t ∨ b = none) :
    Rests (declare Θ c A b) Θ₀ (I.comp (DeduktiLogicSource.unfold c closed)) := by
  obtain ⟨own, ownTyped⟩ := unfold_respects rests.bodies rests.types new closed formed typing given
  obtain ⟨bodies, types⟩ := declare_closed rests.bodies rests.types formed typing given (c := c)
  obtain ⟨formed', defined⟩ := formed_declare new rests.formed rests.defined formed (b := b) fun u same => by
    rcases given with rfl | rfl
    · exact Option.some.inj same ▸ typing
    · cases same
  refine ⟨bodies, types, rests.respects.comp own, .comp rests.respects rests.typed ownTyped, fun n found => ?_,
    rests.unfolded, formed', defined⟩
  dsimp only [declare] at found
  split at found
  · cases found
  · next other =>
    obtain ⟨absent, itself⟩ := rests.undeclared n found
    refine ⟨absent, ?_⟩
    show I.apply ((DeduktiLogicSource.unfold c closed).meaning n) = .con n
    rw [show (DeduktiLogicSource.unfold c closed).meaning n = .con n from ite_eq_right other]
    exact itself

theorem Rests.rules (rs : List RewriteRule) :
    Rests (addRules Θ rs) (addRules Θ₀ (rs.map fun r => ⟨I.apply r.lhs, I.apply r.rhs⟩)) I := by
  have larger := addRules_extends Θ₀ (rs.map fun r => ⟨I.apply r.lhs, I.apply r.rhs⟩)
  refine ⟨rests.bodies, rests.types, ⟨fun n t found => (rests.respects.body n t found).mono larger, ?_⟩,
    ⟨(rests.typed.target_mono larger).constType⟩, rests.undeclared, rests.unfolded, fun n A found => ?_,
    fun n t A body found =>
      (rests.defined n t A body found).mono (LFProfile.Subsumed.refl _) (addRules_extends Θ rs)⟩
  rotate_left
  · obtain ⟨s, type⟩ := rests.formed n A found
    exact ⟨s, type.mono (LFProfile.Subsumed.refl _) (addRules_extends Θ rs)⟩
  rintro r (member | member) κ
  · exact (rests.respects.rule r member κ).mono larger
  · rw [Dedukti.inst, Dedukti.inst, Interpretation.apply_instantiate, Interpretation.apply_instantiate]
    exact Conv.rule (theory := addRules Θ₀ (rs.map fun r => ⟨I.apply r.lhs, I.apply r.rhs⟩))
      (rule := ⟨I.apply r.lhs, I.apply r.rhs⟩) (Or.inr (List.mem_map.mpr ⟨r, member, rfl⟩)) _
end

section
variable [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))} {ws : List WrittenEntry}
  {es : List Entry} {Θ Θ₀ : Theory} {I : Interpretation}

/-- The signature of an accepted file rests on the one of its constants and rewrite rules. -/
theorem Accepts.rests (accepts : Accepts C ws es Θ Θ₀ I) : Rests Θ Θ₀ I := by
  induction accepts with
  | start =>
    refine ⟨fun _ _ found => ?_, fun _ _ found => ?_, .id _, ⟨fun _ _ found => ?_⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ => rfl, fun _ _ found => ?_, fun _ _ _ found => ?_⟩ <;> cases found
  | constant _ new type rests =>
    obtain ⟨_, formed⟩ := type.typed rests.bodies rests.types
    exact rests.constant new type.closed formed
  | definition _ new type term rests =>
    obtain ⟨_, formed⟩ := type.typed rests.bodies rests.types
    exact rests.unfold new term.closed formed (term.typed rests.bodies rests.types type) (.inl rfl)
  | statement _ new type term rests =>
    obtain ⟨_, formed⟩ := type.typed rests.bodies rests.types
    exact rests.unfold new term.closed formed (term.typed rests.bodies rests.types type) (.inr rfl)
  | rules rs _ rests => exact rests.rules rs

/-- Every entry of an accepted file is right in the signature that the file declares. -/
theorem Accepts.right (accepts : Accepts C ws es Θ Θ₀ I) : ∀ e ∈ es, e.Right Θ := by
  induction accepts with
  | start => exact fun _ mem => (List.not_mem_nil mem).elim
  | @constant _ _ Θ _ _ c _ A before new type right =>
    have larger := declare_extends new (A := A) (b := none)
    obtain ⟨s, formed⟩ := type.typed before.rests.bodies before.rests.types
    refine List.forall_mem_cons.mpr ⟨⟨ite_eq_left rfl, s, ?_⟩, fun e mem => (right e mem).mono larger⟩
    exact formed.mono (LFProfile.Subsumed.refl _) larger
  | @definition _ _ Θ _ _ c _ _ A t before new type term right =>
    have larger := declare_extends new (A := A) (b := some t)
    have typing := term.typed before.rests.bodies before.rests.types type
    obtain ⟨s, formed⟩ := type.typed before.rests.bodies before.rests.types
    refine List.forall_mem_cons.mpr ⟨⟨ite_eq_left rfl, ite_eq_left rfl, ⟨s, ?_⟩, ?_⟩,
      fun e mem => (right e mem).mono larger⟩
    · exact formed.mono (LFProfile.Subsumed.refl _) larger
    · exact typing.mono (LFProfile.Subsumed.refl _) larger
  | @statement _ _ Θ _ _ c _ _ A t before new type term right =>
    have larger := declare_extends new (A := A) (b := none)
    have typing := term.typed before.rests.bodies before.rests.types type
    obtain ⟨s, formed⟩ := type.typed before.rests.bodies before.rests.types
    refine List.forall_mem_cons.mpr ⟨⟨ite_eq_left rfl, ⟨s, ?_⟩, ?_⟩, fun e mem => (right e mem).mono larger⟩
    · exact formed.mono (LFProfile.Subsumed.refl _) larger
    · exact typing.mono (LFProfile.Subsumed.refl _) larger
  | rules rs _ right =>
    exact List.forall_mem_cons.mpr ⟨fun _ => .inr, fun e mem => (right e mem).mono (addRules_extends _ rs)⟩

/-- **What holds of a file that Dedukti's kernel accepts.** `ws` are the entries as the file writes them, and `es` the
same with the terms that the kernel has answered. `Θ` is the signature that the file declares. `Θ₀` has only the
constants and the rewrite rules of the file, and `I` replaces the names of definitions and theorems by the terms that
they stand for. -/
structure Checked (ws : List WrittenEntry) (es : List Entry) (Θ Θ₀ : Theory) (I : Interpretation) : Prop where
  /-- The entries are those of the file, one after the other: only the types of the functions' variables have been
  filled in, where the file leaves them out. -/
  written : List.Forall₂ Entry.Completes ws es
  /-- Every entry is right in the signature of the file: the type of a constant is a type, and a definition or a proof
  has the type that is stated for it. -/
  right : ∀ e ∈ es, e.Right Θ
  /-- What is typed in the signature of the file is typed from its constants and rewrite rules alone, when definitions
  and theorems are replaced by the terms that they stand for. -/
  unfolded : ∀ {Δ : Ctx} {t A : LF.Term}, LambdaPiModulo Θ Δ t A →
    LambdaPiModulo Θ₀ (Δ.map I.apply) (I.apply t) (I.apply A)
  /-- So every theorem of the file has a proof from its constants and rewrite rules alone. -/
  proved : ∀ c A t, .statement c A t ∈ es → LambdaPiModulo Θ₀ [] (I.apply t) (I.apply A)
  /-- A term keeps its type when it is computed, **if** the rewrite rules of the file satisfy what Dedukti asks of them:
  every rule has a constant at its head and keeps types, and computing is confluent. The kernel's answers do not show
  this, and it is not claimed. -/
  computed : Θ.Headed → Confluent (Dedukti.Step Θ) → Θ.RulesPreserveTypes LFProfile.standardLF →
    ∀ {Δ : Ctx} {t u A : LF.Term}, WellFormedCtx LFProfile.standardLF Θ Δ → LambdaPiModulo Θ Δ t A →
      Reduces Θ t u → LambdaPiModulo Θ Δ u A

/-- **What Dedukti's kernel accepts is right.** If the kernel's page accepts the entries of a file one after the other,
each from what the file has told it before, then the file is `Checked`.

93 of the 149 inferences of the page are theorems of the logic (`kernel_sound`, `counted`). The 56 of the theory `Rules`
decide whether a rewrite rule may be taken, and the logic has no judgment for that. No other inference asks for one of
their judgments (`own_part`). So the theorem has no hypothesis about them, and it says of the rewrite rules only what
stands in `Checked`: they are the rules of the file, and whether they keep types is not claimed. -/
theorem checked_of_accepts (accepts : Accepts C ws es Θ Θ₀ I) : Checked ws es Θ Θ₀ I := by
  have rests := accepts.rests
  exact ⟨accepts.completes, accepts.right, rests.respects.hasType rests.typed,
    fun c A t mem => rests.respects.hasType rests.typed (accepts.right _ mem).2.2,
    fun headed confluent rules _ _ _ _ wellFormed typed reduces => typePreservation_reduces confluent headed
      rests.bodies rests.types rests.formed rests.defined rules wellFormed typed reduces⟩

/-- Every entry of the file has an answered entry. -/
theorem exists_completed {e : WrittenEntry} (completes : List.Forall₂ Entry.Completes ws es) (mem : e ∈ ws) :
    ∃ a ∈ es, a.Completes e := by
  induction completes with
  | nil => cases mem
  | cons first _ others =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, List.mem_cons_self, first⟩
    · obtain ⟨a, there, completes⟩ := others mem
      exact ⟨a, List.mem_cons_of_mem _ there, completes⟩

/-- **Every theorem that the file writes has a proof from its constants and rewrite rules alone.** Its statement is the
one in the file, and the proof stands for the one in the file, where only the types of the functions' variables have
been filled in and the names of definitions and theorems have been replaced. -/
theorem Checked.theorem_proved (checked : Checked ws es Θ Θ₀ I) {c : String} {w v : Written}
    (mem : .statement c w v ∈ ws) :
    ∃ A t, Completes w A ∧ Completes v t ∧ LambdaPiModulo Θ₀ [] (I.apply t) (I.apply A) := by
  obtain ⟨_, there, completes⟩ := exists_completed checked.written mem
  cases completes with
  | statement type term => exact ⟨_, _, type, term, checked.proved _ _ _ there⟩

/-- **Where a file leaves nothing out, the kernel's entries are exactly those of the file.** -/
theorem Accepts.written {file : List Entry} (accepts : Accepts C (file.map Entry.written) es Θ Θ₀ I) : es = file := by
  have same := List.forall₂_map_left_iff.mp accepts.completes
  exact (List.forall₂_eq_eq_eq ▸ same.imp fun _ _ completes => (Entry.completes_written.mp completes).symm).symm
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
