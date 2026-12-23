module

public import Mettapedia.Languages.MeTTa.SubstitutionAlgebra
public import Mettapedia.Logic.Relation.StoreDependencies

/-!
# The occurs check: its exact condition, fresh frames and summaries

A triangular substitution — a binding's value may mention bound variables —
must stay acyclic: no binding's value may reach its own variable.  Binding a
variable therefore normally carries an occurs check.

An activation frame minted for one equation attempt has variables that no
existing binding mentions.  `FrameFresh` states the invariant: no binding's
value, inside or outside the frame, mentions a frame variable.  Under it a
value that avoids the frame reaches no frame variable (`no_reach_of_avoids`),
so the occurs check at a frame slot has nothing to find, and binding the slot
keeps both acyclicity and the invariant (`bind_frame_preserves`) — across any
sequence of such writes (`bindAll_frame_preserves`), which is how a frame's
slots are published.

The premise is necessary.  A write to an outer variable whose value mentions
the frame lets a frame-avoiding value reach a frame variable, and binding that
variable then closes a cycle (`outer_write_breaks_elision`).  An outer write
whose value avoids the frame keeps the invariant (`bind_preserves_frameFresh`).

CeTTa realizes this in `src/match.c`: `bindings_exclusive_frame_begin_fresh`
marks a frame whose identity was minted for the activation, and the exclusive
store elides the reachability walk exactly under the premises of
`bind_frame_preserves` — a local slot, a value that avoids the frame, and no
earlier stored value that mentions it.  The first value that mentions the
frame, at a local or an outer variable, ends the elision, and publication
passes the same verdict as evidence.  Relating the C store to `Subst`, and the
frame's identity allocator to `FrameFresh`, remains a realization obligation.

A second absence proof comes from a summary of the variables bound values
mention: when the summary covers every bound value and misses `x`, a value
that does not mention `x` cannot reach it (`bind_acyclic_of_covered`).  The
proof needs coverage of every bound value (`uncovered_summary_admits_cycle`).
CeTTa's summary is `rhs_variable_bloom`, consulted by `bindings_bind_evidence`,
so every write of a bound value, to a row or to a frame slot, adds that
value's variables (`bind_preserves_covers`).

**The occurs check, exactly.**  A path to `x` can stop at its first occurrence
of `x`, so it survives rebinding `x` (`reaches_bind_of_reaches`).  Hence binding
`x` to `t` keeps an acyclic substitution acyclic if and only if `t` does not
reach `x` (`bind_acyclic_iff`); the "if" needs the substitution acyclic
(`Controls.occurs_check_needs_acyclic_store`).

**Certificates.**  A set of variables is out-closed when following a binding
from inside it stays inside it.  The variables a term reaches are the least
out-closed set holding the term's variables, so a term does not reach `x`
exactly when an out-closed set holds the term's variables and not `x`
(`not_reaches_iff_outClosed`).  Every check below that skips the walk names
such a set, or a superset of what the term reaches
(`bind_acyclic_of_overapprox`).  The variables outside a fresh frame are one,
and what the frame law needs is exactly that the bindings of variables outside
the frame avoid it (`frame_law_iff`); bindings inside the frame may mention it
(`Controls.intra_frame_binding_control`).

**Summaries.**  A set holding every variable a term reaches licenses binding
any other variable to the term without a walk (`bind_acyclic_of_overapprox`);
the term's own variables are not such a set
(`Controls.shallow_check_admits_cycle`).  A summary scoped to a set of
variables, such as a frame, holds the scope variables that bound values
mention (`ScopedCovers`), the values of variables outside the scope included.
It answers the occurs check for scope variables (`ScopedCovers.not_reaches`).
After a binding it must hold the scope variables of the value, and need hold
nothing more (`scopedCovers_bind_iff`).  It stays sound when it grows
(`ScopedCovers.mono`) and when bindings are removed (`ScopedCovers.of_sub`).
On an acyclic store it is exactly what every negative answer for the scope
needs (`scopedCovers_iff`, `Controls.scopedCovers_iff_needs_acyclic`).
`FrameFresh` and `Covers` are its instances with nothing summarized and with
every variable in scope, and their laws are its laws (`no_reach_of_avoids`,
`bind_preserves_frameFresh`, `not_reaches_of_covered`, `bind_preserves_covers`).  A
summary of the scope's own bindings suffices when no outer binding mentions
the scope (`scopedCovers_of_local`, `Controls.local_summary_control`), but
not in general (`Controls.local_summary_admits_cycle`); an outer mention that
it already holds does no harm
(`Controls.local_summary_suffices_despite_outer_mention`).  A Bloom filter
(Bloom 1970) read through its hash is a scoped summary
(`ScopedCovers.bloomAdd_bind`); a shared bit keeps it sound but makes a check
walk needlessly (`Controls.bloom_false_positive_control`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.FreshFrameOccursCheck

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var Subst vars)

/-- Resolving `t` through `σ` can expose the variable `y`. -/
inductive Reaches (σ : Subst) : Atom → Var → Prop
  | here {t : Atom} {y : Var} : y ∈ vars t → Reaches σ t y
  | through {t u : Atom} {x y : Var} :
      x ∈ vars t → σ x = some u → Reaches σ u y → Reaches σ t y

/-- No binding's value reaches its own variable. -/
def Acyclic (σ : Subst) : Prop :=
  ∀ x u, σ x = some u → ¬ Reaches σ u x

/-- The term mentions no variable of the frame. -/
def Avoids (frame : Var → Prop) (t : Atom) : Prop :=
  ∀ v ∈ vars t, ¬ frame v

/-- Bind one variable, leaving every other binding as it was. -/
def bind (σ : Subst) (x : Var) (t : Atom) : Subst :=
  fun y => if y = x then some t else σ y

theorem bind_self (σ : Subst) (x : Var) (t : Atom) : bind σ x t x = some t := by
  simp [bind]

theorem bind_other (σ : Subst) {x y : Var} (t : Atom) (distinct : y ≠ x) :
    bind σ x t y = σ y := by
  simp [bind, distinct]

/-! ## Out-closed sets and scoped summaries

A set of variables is out-closed when following a binding from inside it stays inside it,
and a path from a term whose variables lie in it stays in it (`reaches_mem_of_outClosed`).
A summary scoped to a set of variables holds the scope variables that bound values mention
(`ScopedCovers`).  The variables other than a scope variable it misses are then out-closed,
so no term that does not mention that variable reaches it (`ScopedCovers.not_reaches`).  A
fresh frame is the instance with nothing summarized (`FrameFresh`), and a summary of all
bound values the instance whose scope is every variable (`Covers`).

Out-closure is a notion of any store (`Logic.Relation.StoreDependencies`, with
`StoreDependencies.OutClosed.of_sub`); here the store binds atoms and the support of a value is
its variables. -/

/-- Following a binding from a variable of `L` never leaves `L`. -/
abbrev OutClosed (σ : Subst) (L : Var → Prop) : Prop :=
  Mettapedia.Logic.Relation.StoreDependencies.OutClosed (Image := fun _ => Atom) vars σ L

/-- A path from a term whose variables lie in an out-closed set stays in it. -/
theorem reaches_mem_of_outClosed {σ : Subst} {L : Var → Prop} (closed : OutClosed σ L)
    {t : Atom} (inside : ∀ v ∈ vars t, L v) {y : Var} (reach : Reaches σ t y) : L y := by
  induction reach with
  | here member => exact inside _ member
  | through member bound _ ih => exact ih (closed _ _ bound (inside _ member))

/-- The summary holds every variable of `scope` that a bound value mentions, whether the
bound variable is inside the scope or outside it. -/
def ScopedCovers (scope summary : Var → Prop) (σ : Subst) : Prop :=
  ∀ z u, σ z = some u → ∀ v ∈ vars u, scope v → summary v

namespace ScopedCovers

variable {scope summary : Var → Prop} {σ : Subst}

theorem outClosed (cover : ScopedCovers scope summary σ) {x : Var} (inScope : scope x)
    (unsummarized : ¬ summary x) : OutClosed σ (· ≠ x) := by
  intro z u bound _ y member same
  rw [same] at member
  exact unsummarized (cover z u bound x member inScope)

/-- **A scoped summary answers the occurs check for its scope.** -/
theorem not_reaches (cover : ScopedCovers scope summary σ) {x : Var} (inScope : scope x)
    (unsummarized : ¬ summary x) {t : Atom} (absent : x ∉ vars t) : ¬ Reaches σ t x :=
  fun reach => reaches_mem_of_outClosed (cover.outClosed inScope unsummarized)
    (fun _ member same => absent (same ▸ member)) reach rfl

/-- A summary may hold more than it must. -/
theorem mono (cover : ScopedCovers scope summary σ) {summary' : Var → Prop}
    (more : ∀ v, summary v → summary' v) : ScopedCovers scope summary' σ :=
  fun z u bound v member inScope => more v (cover z u bound v member inScope)

/-- Removing bindings keeps a summary sound.  A rollback that restores only the bindings may
therefore keep the newer summary when the restored bindings are among the newer ones, as
when every write since the mark bound a variable unbound at the mark.  After an overwrite,
`mono` still keeps a summary that was sound at the mark and has only grown since. -/
theorem of_sub {τ : Subst} (cover : ScopedCovers scope summary τ)
    (sub : ∀ z u, σ z = some u → τ z = some u) : ScopedCovers scope summary σ :=
  fun z u bound => cover z u (sub z u bound)

end ScopedCovers

/-- **How a scoped summary must change.**  After binding `x` to `t` it must hold the scope
variables of `t`, and need hold nothing more. -/
theorem scopedCovers_bind_iff {scope summary : Var → Prop} {σ : Subst}
    (cover : ScopedCovers scope summary σ) (x : Var) (t : Atom) :
    ScopedCovers scope summary (bind σ x t) ↔ ∀ v ∈ vars t, scope v → summary v := by
  refine ⟨fun cover' => cover' x t (bind_self σ x t), fun added z u bound => ?_⟩
  by_cases same : z = x
  · subst same
    rw [bind_self] at bound
    cases bound
    exact added
  · rw [bind_other σ t same] at bound
    exact cover z u bound

/-- No binding's value mentions a variable of the frame: the scoped summary of the frame
that holds nothing. -/
abbrev FrameFresh (frame : Var → Prop) (σ : Subst) : Prop :=
  ScopedCovers frame (fun _ => False) σ

/-- The variables outside a fresh frame are out-closed. -/
theorem FrameFresh.outClosed {frame : Var → Prop} {σ : Subst} (fresh : FrameFresh frame σ) :
    OutClosed σ fun v => ¬ frame v :=
  fun z u bound _ y member => fresh z u bound y member

/-! ## Freshness makes the frame unreachable -/

/-- A frame-avoiding value reaches no frame variable while every binding
avoids the frame. -/
theorem no_reach_of_avoids {frame : Var → Prop} {σ : Subst}
    (fresh : FrameFresh frame σ) {t : Atom} (avoids : Avoids frame t)
    {y : Var} (reach : Reaches σ t y) : ¬ frame y :=
  reaches_mem_of_outClosed fresh.outClosed avoids reach

/-- The occurs check at a frame slot is vacuous. -/
theorem occurs_check_vacuous {frame : Var → Prop} {σ : Subst}
    (fresh : FrameFresh frame σ) {t : Atom} (avoids : Avoids frame t)
    {v : Var} (local_slot : frame v) : ¬ Reaches σ t v :=
  fun reach => no_reach_of_avoids fresh avoids reach local_slot

/-- A path starting outside the frame uses only bindings of variables outside
the frame, so it survives any change to frame bindings. -/
theorem reaches_of_agree_off_frame {frame : Var → Prop} {σ τ : Subst}
    (fresh : FrameFresh frame σ)
    (agree : ∀ x, ¬ frame x → σ x = τ x)
    {t : Atom} (avoids : Avoids frame t) {y : Var}
    (reach : Reaches σ t y) : Reaches τ t y := by
  induction reach with
  | here member => exact .here member
  | through member bound _ ih =>
      exact .through member
        ((agree _ (avoids _ member)).symm.trans bound)
        (ih (fresh _ _ bound))

theorem bind_preserves_frameFresh {frame : Var → Prop} {σ : Subst}
    (fresh : FrameFresh frame σ) (x : Var) {t : Atom}
    (avoids : Avoids frame t) : FrameFresh frame (bind σ x t) :=
  (scopedCovers_bind_iff fresh x t).mpr avoids

/-- Binding a frame slot to a frame-avoiding value keeps the substitution
acyclic and the frame fresh, with no occurs check performed. -/
theorem bind_frame_preserves {frame : Var → Prop} {σ : Subst}
    (acyclic : Acyclic σ) (fresh : FrameFresh frame σ)
    {v : Var} (local_slot : frame v) {t : Atom} (avoids : Avoids frame t) :
    Acyclic (bind σ v t) ∧ FrameFresh frame (bind σ v t) := by
  have fresh' := bind_preserves_frameFresh fresh v avoids
  refine ⟨?_, fresh'⟩
  intro y u bound reach
  by_cases same : y = v
  · subst same
    rw [bind_self] at bound
    cases bound
    exact occurs_check_vacuous fresh' avoids local_slot reach
  · rw [bind_other σ t same] at bound
    have back : Reaches σ u y :=
      reaches_of_agree_off_frame fresh'
        (fun x off => by
          have distinct : x ≠ v := fun h => off (h ▸ local_slot)
          rw [bind_other σ t distinct])
        (fresh y u bound) reach
    exact acyclic y u bound back

/-- A frame's slot writes, in the order they are published. -/
def bindAll (σ : Subst) : List (Var × Atom) → Subst
  | [] => σ
  | (v, t) :: rest => bindAll (bind σ v t) rest

theorem bindAll_frame_preserves {frame : Var → Prop} :
    ∀ (writes : List (Var × Atom)) {σ : Subst},
      Acyclic σ → FrameFresh frame σ →
      (∀ w ∈ writes, frame w.1 ∧ Avoids frame w.2) →
      Acyclic (bindAll σ writes) ∧ FrameFresh frame (bindAll σ writes)
  | [], _, acyclic, fresh, _ => ⟨acyclic, fresh⟩
  | (v, t) :: rest, _, acyclic, fresh, local_writes => by
      have head := local_writes (v, t) (List.mem_cons_self ..)
      have step := bind_frame_preserves acyclic fresh head.1 head.2
      exact bindAll_frame_preserves rest step.1 step.2
        (fun w member => local_writes w (List.mem_cons_of_mem _ member))

/-! ## The premise is necessary -/

def fixtureFrame : Var → Prop := fun y => y = "x"

def cycleValue : Atom :=
  .expression [.symbol "h", .var "x"]

/-- After the outer write `q := (h x)`, a value mentioning only `q` reaches
the frame variable `x`, and binding `x := q` closes the cycle
`x → q → (h x)`. -/
theorem outer_write_breaks_elision :
    let σ := bind (fun _ => none) "q" cycleValue
    Avoids fixtureFrame (.var "q") ∧ fixtureFrame "x" ∧
      Reaches σ (.var "q") "x" ∧ ¬ FrameFresh fixtureFrame σ ∧
      ¬ Acyclic (bind σ "x" (.var "q")) := by
  have xMember : ("x" : Var) ∈ vars cycleValue := by decide
  have qMember : ("q" : Var) ∈ vars (.var "q") := by decide
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro v member
    simp [vars] at member
    simp [fixtureFrame, member]
  · exact .through qMember (bind_self _ _ _) (.here xMember)
  · intro fresh
    exact fresh "q" cycleValue (bind_self _ _ _) "x" xMember rfl
  · intro acyclic
    refine acyclic "x" (.var "q") (bind_self _ _ _) ?_
    exact .through qMember (bind_other _ _ (by decide))
      (.here xMember)

/-- A frame-avoiding outer write keeps the invariant, so elision stays sound
after it. -/
theorem outer_avoiding_write_keeps_fresh :
    FrameFresh fixtureFrame (bind (fun _ => none) "q" (.symbol "leaf")) :=
  bind_preserves_frameFresh (fun _ _ none_bound => by cases none_bound) "q"
    (fun _ member => by simp [vars] at member)

/-! ## A summary of the variables of bound values

A store can keep a conservative summary of the variables its bound values
mention.  A path from a value to `x` ends at an occurrence of `x`, either in
the value itself or in some bound value.  So when the summary covers every
bound value and misses `x`, a value that does not mention `x` cannot reach it
(`not_reaches_of_covered`), and binding `x` to it keeps the substitution
acyclic (`bind_acyclic_of_covered`).  A write that adds its value's variables
to the summary keeps it covering (`bind_preserves_covers`).  Coverage is
necessary: a summary that misses one bound value certifies the absence of a
path that exists (`uncovered_summary_admits_cycle`). -/

/-- The summary holds every variable of every bound value: the scoped summary whose scope
is every variable. -/
abbrev Covers (summary : Var → Prop) (σ : Subst) : Prop :=
  ScopedCovers (fun _ => True) summary σ

/-- Composing a path to a bound variable with a path out of its value. -/
theorem reaches_trans {σ : Subst} {s : Atom} {y z : Var} {u : Atom}
    (first : Reaches σ s y) (bound : σ y = some u) (rest : Reaches σ u z) :
    Reaches σ s z := by
  induction first with
  | here member => exact .through member bound rest
  | through member bound' _ ih => exact .through member bound' (ih bound)

/-- A path under `bind σ x t` either is a path under `σ`, or reaches `x`
under `σ` and continues from `t`. -/
theorem reaches_bind_cases {σ : Subst} {x : Var} {t s : Atom} {z : Var}
    (reach : Reaches (bind σ x t) s z) :
    Reaches σ s z ∨ (Reaches σ s x ∧ Reaches (bind σ x t) t z) := by
  induction reach with
  | here member => exact .inl (.here member)
  | @through s u y z member bound rest ih =>
      by_cases same : y = x
      · subst same
        rw [bind_self] at bound
        cases bound
        exact .inr ⟨.here member, rest⟩
      · rw [bind_other σ t same] at bound
        rcases ih with direct | ⟨to_x, from_t⟩
        · exact .inl (.through member bound direct)
        · exact .inr ⟨.through member bound to_x, from_t⟩

/-- Binding `x` to a value that cannot reach it keeps an acyclic
substitution acyclic. -/
theorem bind_acyclic_of_not_reaches {σ : Subst} (acyclic : Acyclic σ)
    {x : Var} {t : Atom} (no_path : ¬ Reaches σ t x) :
    Acyclic (bind σ x t) := by
  intro y u bound reach
  by_cases same : y = x
  · subst same
    rw [bind_self] at bound
    cases bound
    rcases reaches_bind_cases reach with direct | ⟨to_x, _⟩
    · exact no_path direct
    · exact no_path to_x
  · rw [bind_other σ t same] at bound
    rcases reaches_bind_cases reach with direct | ⟨to_x, from_t⟩
    · exact acyclic y u bound direct
    · rcases reaches_bind_cases from_t with to_y | ⟨t_to_x, _⟩
      · exact no_path (reaches_trans to_y bound to_x)
      · exact no_path t_to_x

theorem not_reaches_of_covered {summary : Var → Prop} {σ : Subst}
    (cover : Covers summary σ) {x : Var} (unsummarized : ¬ summary x)
    {t : Atom} (absent : x ∉ vars t) : ¬ Reaches σ t x :=
  cover.not_reaches trivial unsummarized absent

/-- The absence proof a bind may take from a covering summary. -/
theorem bind_acyclic_of_covered {summary : Var → Prop} {σ : Subst}
    (acyclic : Acyclic σ) (cover : Covers summary σ) {x : Var}
    (unsummarized : ¬ summary x) {t : Atom} (absent : x ∉ vars t) :
    Acyclic (bind σ x t) :=
  bind_acyclic_of_not_reaches acyclic
    (not_reaches_of_covered cover unsummarized absent)

/-- A write whose value's variables join the summary keeps it covering. -/
theorem bind_preserves_covers {summary : Var → Prop} {σ : Subst}
    (cover : Covers summary σ) (x : Var) {t : Atom}
    (added : ∀ v ∈ vars t, summary v) : Covers summary (bind σ x t) :=
  (scopedCovers_bind_iff cover x t).mpr fun v member _ => added v member

def publishedSlot : Atom := .expression [.symbol "h", .var "c"]

/-- A slot `a := (h c)` written without adding `c` to the summary: the
summary misses `c` and the value `(w a)` does not mention it, yet `(w a)`
reaches `c`, and binding `c := (w a)` closes the cycle `c → a → c`. -/
theorem uncovered_summary_admits_cycle :
    let σ := bind (fun _ => none) "a" publishedSlot
    let value : Atom := .expression [.symbol "w", .var "a"]
    ¬ Covers (fun _ => False) σ ∧ ("c" : Var) ∉ vars value ∧
      Reaches σ value "c" ∧ ¬ Acyclic (bind σ "c" value) := by
  have cMember : ("c" : Var) ∈ vars publishedSlot := by decide
  have aMember : ("a" : Var) ∈
      vars (.expression [.symbol "w", .var "a"]) := by decide
  have path : Reaches (bind (fun _ => none) "a" publishedSlot)
      (.expression [.symbol "w", .var "a"]) "c" :=
    .through aMember (bind_self _ _ _) (.here cMember)
  refine ⟨?_, by decide, path, ?_⟩
  · intro cover
    exact cover "a" publishedSlot (bind_self _ _ _) "c" cMember trivial
  · intro acyclic
    refine acyclic "c" _ (bind_self _ _ _) ?_
    exact .through aMember (bind_other _ _ (by decide)) (.here cMember)

/-- Positive control: from the empty substitution, a frame slot bound to a
value over outer variables leaves an acyclic substitution without any check. -/
theorem fresh_slot_binding_acyclic :
    Acyclic (bind (bind (fun _ => none) "q" (.symbol "leaf")) "x" (.var "q")) :=
  (bind_frame_preserves
    (frame := fixtureFrame)
    (fun y u bound reach => by
      by_cases same : y = "q"
      · subst same
        rw [bind_self] at bound
        cases bound
        cases reach with
        | here member => simp [vars] at member
        | through member _ _ => simp [vars] at member
      · rw [bind_other _ _ same] at bound
        cases bound)
    outer_avoiding_write_keeps_fresh rfl
    (fun v member => by
      simp [vars] at member
      simp [fixtureFrame, member])).1

/-! ## The occurs check, exactly -/

/-- The empty substitution is acyclic. -/
theorem empty_acyclic : Acyclic (fun _ => none) := fun _ _ bound => by cases bound

/-- A term whose variables are unbound reaches only its own variables. -/
theorem reaches_unbound {σ : Subst} {t : Atom} (unbound : ∀ v ∈ vars t, σ v = none)
    {y : Var} (reach : Reaches σ t y) : y ∈ vars t := by
  cases reach with
  | here member => exact member
  | through member bound _ => rw [unbound _ member] at bound; cases bound

theorem not_reaches_empty {t : Atom} {x : Var} (absent : x ∉ vars t) :
    ¬ Reaches (fun _ => none) t x :=
  fun reach => absent (reaches_unbound (fun _ _ => rfl) reach)

/-- A term without variables reaches nothing. -/
theorem not_reaches_of_vars_nil {σ : Subst} {t : Atom} (ground : vars t = []) {y : Var} :
    ¬ Reaches σ t y := fun reach => by
  simpa [ground] using reaches_unbound (fun v member => by simp [ground] at member) reach

/-- A path to `x` survives rebinding `x`: it can stop at its first occurrence of `x`. -/
theorem reaches_bind_of_reaches {σ : Subst} {x : Var} (t : Atom) {s : Atom}
    (reach : Reaches σ s x) : Reaches (bind σ x t) s x := by
  induction reach with
  | here member => exact .here member
  | @through s u y z member bound _ ih =>
      by_cases same : y = z
      · subst same
        exact .here member
      · exact .through member (by rw [bind_other σ t same]; exact bound) ih

/-- Binding `x` to a value that reaches `x` closes a cycle. -/
theorem not_acyclic_bind_of_reaches {σ : Subst} {x : Var} {t : Atom}
    (reach : Reaches σ t x) : ¬ Acyclic (bind σ x t) :=
  fun acyclic => acyclic x t (bind_self σ x t) (reaches_bind_of_reaches t reach)

/-- **The occurs check, exactly.**  Binding `x` to `t` keeps an acyclic substitution
acyclic if and only if `t` does not reach `x`. -/
theorem bind_acyclic_iff {σ : Subst} (acyclic : Acyclic σ) (x : Var) (t : Atom) :
    Acyclic (bind σ x t) ↔ ¬ Reaches σ t x :=
  ⟨fun after reach => not_acyclic_bind_of_reaches reach after,
    bind_acyclic_of_not_reaches acyclic⟩

/-! ## Certificates for a negative occurs check -/

/-- The variables a term reaches are out-closed. -/
theorem outClosed_reaches (σ : Subst) (t : Atom) : OutClosed σ (Reaches σ t) :=
  fun _ _ bound reach _ member => reaches_trans reach bound (.here member)

/-- **A negative occurs check is an out-closed certificate.**  `t` does not reach `x`
exactly when an out-closed set holds the variables of `t` and not `x`. -/
theorem not_reaches_iff_outClosed {σ : Subst} {t : Atom} {x : Var} :
    ¬ Reaches σ t x ↔ ∃ L : Var → Prop, OutClosed σ L ∧ (∀ v ∈ vars t, L v) ∧ ¬ L x :=
  ⟨fun absent => ⟨Reaches σ t, outClosed_reaches σ t, fun _ member => .here member, absent⟩,
    fun ⟨_, closed, inside, outside⟩ reach =>
      outside (reaches_mem_of_outClosed closed inside reach)⟩

/-- **What the frame law needs, exactly.**  No frame-avoiding term reaches a variable of the
frame exactly when the bindings of the variables outside the frame avoid it. -/
theorem frame_law_iff {frame : Var → Prop} {σ : Subst} :
    (∀ t : Atom, Avoids frame t → ∀ x, frame x → ¬ Reaches σ t x) ↔
      OutClosed σ fun v => ¬ frame v := by
  constructor
  · intro law z u bound outside y member inFrame
    refine law (.var z) (fun v occurs => ?_) y inFrame (.through (by simp [vars]) bound
      (.here member))
    rw [show v = z by simpa [vars] using occurs]
    exact outside
  · intro closed t avoids x inFrame reach
    exact reaches_mem_of_outClosed closed avoids reach inFrame

/-! ## Over-approximating summaries -/

/-- **A summary that holds every reached variable licenses the binding.**  Binding a
variable outside it keeps an acyclic substitution acyclic, with no walk. -/
theorem bind_acyclic_of_overapprox {σ : Subst} (acyclic : Acyclic σ) {t : Atom}
    {S : Var → Prop} (over : ∀ y, Reaches σ t y → S y) {x : Var} (outside : ¬ S x) :
    Acyclic (bind σ x t) :=
  bind_acyclic_of_not_reaches acyclic fun reach => outside (over x reach)

/-! ## Scoped summaries -/

/-- **The exact condition for a scoped summary.**  On an acyclic store a summary certifies
every negative occurs check for its scope — a scope variable outside the summary is reached
by no term that does not mention it — exactly when it is a scoped summary. -/
theorem scopedCovers_iff {scope summary : Var → Prop} {σ : Subst} (acyclic : Acyclic σ) :
    ScopedCovers scope summary σ ↔
      ∀ x, scope x → ¬ summary x → ∀ t : Atom, x ∉ vars t → ¬ Reaches σ t x := by
  refine ⟨fun cover x inScope unsummarized _ absent =>
    cover.not_reaches inScope unsummarized absent, fun certified z u bound v member inScope => ?_⟩
  refine Classical.byContradiction fun unsummarized => ?_
  have distinct : v ≠ z := by
    intro same
    subst same
    exact acyclic _ u bound (.here member)
  exact certified v inScope unsummarized (.var z) (by simpa [vars] using distinct)
    (.through (by simp [vars]) bound (.here member))

/-- The summary holds every scope variable that the value of a scope variable mentions. -/
def LocallyCovers (scope summary : Var → Prop) (σ : Subst) : Prop :=
  ∀ z u, σ z = some u → scope z → ∀ v ∈ vars u, scope v → summary v

/-- A summary of the scope's own bindings is a scoped summary when the bindings outside
the scope avoid it. -/
theorem scopedCovers_of_local {scope summary : Var → Prop} {σ : Subst}
    (within : LocallyCovers scope summary σ) (outside : OutClosed σ fun v => ¬ scope v) :
    ScopedCovers scope summary σ := by
  intro z u bound v member inScope
  by_cases inside : scope z
  · exact within z u bound inside v member inScope
  · exact absurd inScope (outside z u bound inside v member)

/-! ## Bloom filters -/

/-- **A Bloom filter as a summary** (Bloom 1970): a variable is in it when the bit at its
hash is set.  Variables with the same hash share a bit. -/
def bloomSummary {ι : Type*} (hash : Var → ι) (bits : ι → Bool) : Var → Prop :=
  fun v => bits (hash v) = true

instance {ι : Type*} (hash : Var → ι) (bits : ι → Bool) :
    DecidablePred (bloomSummary hash bits) :=
  fun v => inferInstanceAs (Decidable (bits (hash v) = true))

/-- Set the bits of the scope variables of `t`. -/
def bloomAdd {ι : Type*} [DecidableEq ι] (scope : Var → Prop) [DecidablePred scope]
    (hash : Var → ι) (bits : ι → Bool) (t : Atom) : ι → Bool :=
  fun i => bits i || (vars t).any fun v => decide (scope v) && decide (hash v = i)

/-- **Maintaining a Bloom filter.**  Setting the bits of the scope variables of each bound
value keeps it a scoped summary. -/
theorem ScopedCovers.bloomAdd_bind {ι : Type*} [DecidableEq ι] {scope : Var → Prop}
    [DecidablePred scope] {hash : Var → ι} {bits : ι → Bool} {σ : Subst}
    (cover : ScopedCovers scope (bloomSummary hash bits) σ) (x : Var) (t : Atom) :
    ScopedCovers scope (bloomSummary hash (bloomAdd scope hash bits t)) (bind σ x t) := by
  refine (scopedCovers_bind_iff (cover.mono fun v set => ?_) x t).mpr
    fun v member inScope => ?_
  · have set' : bits (hash v) = true := set
    show (bits (hash v) || _) = true
    simp [set']
  · show (bits (hash v) || _) = true
    rw [Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨v, member, by simp [inScope]⟩)

/-! ## Controls -/

namespace Controls

/-- Both sides of `bind_acyclic_iff` after `q := (h x)`: `q` reaches `x`, so `x := q`
closes a cycle; `leaf` reaches nothing, so `x := leaf` keeps the substitution acyclic. -/
theorem occurs_check_controls :
    Reaches (bind (fun _ => none) "q" cycleValue) (.var "q") "x" ∧
      ¬ Acyclic (bind (bind (fun _ => none) "q" cycleValue) "x" (.var "q")) ∧
      ¬ Reaches (bind (fun _ => none) "q" cycleValue) (.symbol "leaf") "x" ∧
      Acyclic (bind (bind (fun _ => none) "q" cycleValue) "x" (.symbol "leaf")) := by
  have acyclic : Acyclic (bind (fun _ => none) "q" cycleValue) :=
    bind_acyclic_of_not_reaches empty_acyclic (not_reaches_empty (by decide))
  have path : Reaches (bind (fun _ => none) "q" cycleValue) (.var "q") "x" :=
    .through (by decide) (bind_self _ _ _) (.here (by decide))
  have noPath : ¬ Reaches (bind (fun _ => none) "q" cycleValue) (.symbol "leaf") "x" :=
    not_reaches_of_vars_nil rfl
  exact ⟨path, fun after => (bind_acyclic_iff acyclic _ _).mp after path, noPath,
    (bind_acyclic_iff acyclic _ _).mpr noPath⟩

/-- The "if" of `bind_acyclic_iff` needs an acyclic substitution: after the cyclic
`y := (h y)`, `leaf` does not reach `x`, yet binding `x := leaf` keeps the cycle. -/
theorem occurs_check_needs_acyclic_store :
    ¬ Reaches (bind (fun _ => none) "y" (.expression [.symbol "h", .var "y"]))
        (.symbol "leaf") "x" ∧
      ¬ Acyclic (bind (bind (fun _ => none) "y" (.expression [.symbol "h", .var "y"]))
        "x" (.symbol "leaf")) :=
  ⟨not_reaches_of_vars_nil rfl, fun acyclic =>
    acyclic "y" (.expression [.symbol "h", .var "y"])
      (by rw [bind_other _ (.symbol "leaf") (show ("y" : Var) ≠ "x" by decide), bind_self])
      (.here (by decide))⟩

def pairFrame : Var → Prop := fun v => v = "x1" ∨ v = "x2"

/-- **A binding inside the frame need not count as an escape.**  After `x1 := (f x2)` the
frame `{x1, x2}` is not fresh, yet no binding outside it mentions it, so the frame law
still holds. -/
theorem intra_frame_binding_control :
    ¬ FrameFresh pairFrame (bind (fun _ => none) "x1" (.expression [.symbol "f", .var "x2"])) ∧
      OutClosed (bind (fun _ => none) "x1" (.expression [.symbol "f", .var "x2"]))
        fun v => ¬ pairFrame v := by
  refine ⟨fun fresh => fresh "x1" _ (bind_self _ _ _) "x2" (by decide) (Or.inr rfl),
    fun z u bound outside => ?_⟩
  by_cases same : z = "x1"
  · exact absurd (Or.inl same) outside
  · rw [bind_other _ _ same] at bound
    cases bound

/-- With `q := leaf`, `q` reaches only itself: the summary `{q}` admits `x := q`. -/
theorem overapprox_control :
    Acyclic (bind (bind (fun _ => none) "q" (.symbol "leaf")) "x" (.var "q")) := by
  refine bind_acyclic_of_overapprox (S := fun y => y = "q")
    (bind_acyclic_of_not_reaches empty_acyclic (not_reaches_empty (by decide)))
    (fun y reach => ?_) (by decide)
  cases reach with
  | here member => simpa [vars] using member
  | @through _ u z _ member bound rest =>
      have same : z = "q" := by simpa [vars] using member
      subst same
      rw [bind_self] at bound
      cases bound
      exact absurd rest (not_reaches_of_vars_nil rfl)

/-- **The term's own variables are not a sound summary.**  `x` is not a variable of `q`,
yet after `q := (h x)` binding `x := q` closes a cycle: the check must follow bindings. -/
theorem shallow_check_admits_cycle :
    ("x" : Var) ∉ vars (.var "q") ∧
      ¬ Acyclic (bind (bind (fun _ => none) "q" cycleValue) "x" (.var "q")) :=
  ⟨by decide, not_acyclic_bind_of_reaches
    (.through (by decide) (bind_self _ _ _) (.here (by decide)))⟩

/-- The cyclic `z := (h z)`. -/
def selfLoop : Subst := bind (fun _ => none) "z" (.expression [.symbol "h", .var "z"])

/-- **`scopedCovers_iff` needs an acyclic store.**  After the cyclic `z := (h z)` the empty
summary answers every negative check for the scope `{z}`, yet it is no scoped summary. -/
theorem scopedCovers_iff_needs_acyclic :
    (∀ x, x = ("z" : Var) → ∀ t : Atom, x ∉ vars t → ¬ Reaches selfLoop t x) ∧
      ¬ ScopedCovers (fun v : Var => v = "z") (fun _ => False) selfLoop ∧
      ¬ Acyclic selfLoop := by
  refine ⟨fun x hx t absent reach => ?_, fun cover => cover "z" _ (bind_self _ _ _) "z"
    (by decide) rfl, fun acyclic => acyclic "z" _ (bind_self _ _ _) (.here (by decide))⟩
  subst hx
  cases reach with
  | here member => exact absent member
  | @through _ u w _ member bound _ =>
      by_cases same : w = "z"
      · subst same
        exact absent member
      · unfold selfLoop at bound
        rw [bind_other _ _ same] at bound
        cases bound

/-- **A summary of the frame's own bindings alone admits a cycle.**  No variable of the
frame `{x}` is bound, so the empty summary covers the frame's bindings; the outer binding
`q := (h x)` mentions `x`, so it is no scoped summary, and binding `x := q`, which it would
admit, closes a cycle. -/
theorem local_summary_admits_cycle :
    LocallyCovers fixtureFrame (fun _ => False) (bind (fun _ => none) "q" cycleValue) ∧
      ¬ ScopedCovers fixtureFrame (fun _ => False) (bind (fun _ => none) "q" cycleValue) ∧
      ("x" : Var) ∉ vars (.var "q") ∧
      ¬ Acyclic (bind (bind (fun _ => none) "q" cycleValue) "x" (.var "q")) := by
  refine ⟨fun z u bound inFrame => ?_,
    fun cover => cover "q" cycleValue (bind_self _ _ _) "x" (by decide) rfl,
    shallow_check_admits_cycle⟩
  have same : z = "x" := inFrame
  subst same
  rw [bind_other _ _ (show ("x" : Var) ≠ "q" by decide)] at bound
  cases bound

/-- **A summary of the frame's own bindings suffices when no outer binding mentions the
frame.**  After `x1 := (f x2)` the summary `{x2}` covers the bindings of the frame
`{x1, x2}`, and nothing outside mentions it, so `{x2}` is a scoped summary. -/
theorem local_summary_control :
    ScopedCovers pairFrame (· = "x2")
      (bind (fun _ => none) "x1" (.expression [.symbol "f", .var "x2"])) := by
  refine scopedCovers_of_local (fun z u bound _ v member _ => ?_) intra_frame_binding_control.2
  by_cases same : z = "x1"
  · subst same
    rw [bind_self] at bound
    cases bound
    simpa [vars, vars.varsList] using member
  · rw [bind_other _ _ same] at bound
    cases bound

/-- `x1 := (f x2)` inside the frame `{x1, x2}`, and the outer `q := (g x2)`. -/
def outerMention : Subst :=
  bind (bind (fun _ => none) "x1" (.expression [.symbol "f", .var "x2"])) "q"
    (.expression [.symbol "g", .var "x2"])

/-- **An outer mention the summary already holds does no harm.**  The outer `q := (g x2)`
mentions the frame `{x1, x2}`, yet the summary `{x2}` of the frame's own bindings holds the
one frame variable it mentions: `scopedCovers_of_local` is sufficient, not necessary. -/
theorem local_summary_suffices_despite_outer_mention :
    LocallyCovers pairFrame (· = "x2") outerMention ∧
      ¬ OutClosed outerMention (fun v => ¬ pairFrame v) ∧
      ScopedCovers pairFrame (· = "x2") outerMention := by
  have cover : ScopedCovers pairFrame (· = "x2") outerMention :=
    (scopedCovers_bind_iff local_summary_control "q" _).mpr fun v member _ => by
      simpa [vars, vars.varsList] using member
  refine ⟨fun z u bound _ v member inScope => cover z u bound v member inScope,
    fun closed => closed "q" _ (bind_self _ _ _) (by simp [pairFrame]) "x2" (by decide)
      (Or.inr rfl), cover⟩

/-- One bit for `x`, one shared by every other variable. -/
def twoBitHash (v : Var) : Bool := decide (v = "x")

/-- The filter after `q := (h y)`: the shared bit is set. -/
def bloomBits : Bool → Bool :=
  bloomAdd (fun _ => True) twoBitHash (fun _ => false) (.expression [.symbol "h", .var "y"])

theorem bloomBits_cover :
    ScopedCovers (fun _ => True) (bloomSummary twoBitHash bloomBits)
      (bind (fun _ => none) "q" (.expression [.symbol "h", .var "y"])) :=
  ScopedCovers.bloomAdd_bind (fun _ _ bound => by cases bound) "q" _

/-- **The filter admits `x := q` without a walk**: the bit of `x` is clear. -/
theorem bloom_certifies_control :
    ¬ bloomSummary twoBitHash bloomBits "x" ∧
      Acyclic (bind (bind (fun _ => none) "q" (.expression [.symbol "h", .var "y"]))
        "x" (.var "q")) := by
  have clear : ¬ bloomSummary twoBitHash bloomBits "x" := by decide
  exact ⟨clear, bind_acyclic_of_not_reaches
    (bind_acyclic_of_not_reaches empty_acyclic (not_reaches_empty (by decide)))
    (bloomBits_cover.not_reaches trivial clear (by decide))⟩

/-- **A shared bit makes a check walk needlessly.**  `z` shares its bit with `y`, which the
bound value mentions, so the filter holds `z`, yet `q` does not reach `z`.  The filter stays
sound; with every bit set it certifies nothing. -/
theorem bloom_false_positive_control :
    bloomSummary twoBitHash bloomBits "z" ∧
      ¬ Reaches (bind (fun _ => none) "q" (.expression [.symbol "h", .var "y"]))
        (.var "q") "z" := by
  refine ⟨by decide, not_reaches_iff_outClosed.mpr ⟨(· ≠ "z"),
    fun w u bound _ v member => ?_, fun v member => ?_, fun outside => outside rfl⟩⟩
  · by_cases same : w = "q"
    · subst same
      rw [bind_self] at bound
      cases bound
      rw [show v = "y" by simpa [vars, vars.varsList] using member]
      decide
    · rw [bind_other _ _ same] at bound
      cases bound
  · rw [show v = "q" by simpa [vars] using member]
    decide

end Controls

#print axioms reaches_bind_of_reaches
#print axioms bind_acyclic_iff
#print axioms not_reaches_iff_outClosed
#print axioms FrameFresh.outClosed
#print axioms frame_law_iff
#print axioms bind_acyclic_of_overapprox
#print axioms ScopedCovers.not_reaches
#print axioms ScopedCovers.mono
#print axioms ScopedCovers.of_sub
#print axioms scopedCovers_bind_iff
#print axioms scopedCovers_iff
#print axioms scopedCovers_of_local
#print axioms ScopedCovers.bloomAdd_bind

end Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
