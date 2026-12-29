module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.ConstructorFiring
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportRestriction

/-!
# Support for successive local computations

Only laws of the constructor heads that can arise are needed. A
sufficient static condition is closure under the names of retained
templates. This condition is about computation, not formation: all
methods must still be checked in the original declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorFiring

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid arity)
open InductionClient (Request)
open InductionEquations (law)
open EquationTemplate

variable {n : Nat} {q : Request} {J : Term n → Term n → Prop}
    {i : Fin q.family.constructors.length} {t u : Term n}
    {c : DeclName} {keep : DeclName → Prop}

open SupportRestriction (opening Within Restriction)

theorem arguments_free {f : Term n} {xs : List (Term n)}
    (free : FreeOf c (applyArgs f xs)) : ∀ x ∈ xs, FreeOf c x := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [applyArgs_cons] at free
    have first := FreeOf.function_of_applyArgs free
    cases first with
    | app _ arg => exact List.forall_mem_cons.mpr ⟨arg, ih free⟩

theorem operands_free {v : Term n} {xs ys : List (Term n)}
    (read : Operands v xs ys) (main : FreeOf c v)
    (tail : ∀ x ∈ xs, FreeOf c x) : ∀ x ∈ ys, FreeOf c x := by
  induction read with
  | stop => exact tail
  | more _ ih =>
    cases main with
    | app h arg => exact ih h (List.forall_mem_cons.mpr ⟨arg, tail⟩)

theorem feed_free {xs : List (Term n)} (free : FreeOf c t)
    (tail : ∀ x ∈ xs, FreeOf c x) (step : feed t xs = some u) : FreeOf c u := by
  induction xs generalizing t with
  | nil => cases step; exact free
  | cons x xs ih =>
    cases free <;> try contradiction
    rename_i body
    obtain ⟨arg, rest⟩ := List.forall_mem_cons.mp tail
    exact ih (opening arg body) rest step

/-- All generated code for retained names avoids omitted names. It
suffices to check this once on templates before any instantiation. -/
def Closed (q : Request) (keep : DeclName → Prop) :=
  ∀ (i : Fin q.family.constructors.length) w e code,
    keep q.family.constructors[i].label →
    arity q.family.kind = some w → law q i.val = some e →
    pack w q.family.constructors[i].printed.length (headerSize q) e = some code →
    ∀ c, ¬ keep c → FreeOf c code

theorem avoids (h : Fires J q i t u) (source : FreeOf c t)
    (closed : ∀ w e code, arity q.family.kind = some w → law q i.val = some e →
      pack w q.family.constructors[i].printed.length (headerSize q) e = some code →
      FreeOf c code) : FreeOf c u := by
  obtain ⟨w, eq, template, f, v, xs, ys, k, g,
    width, built, made, rfl, read, args, first, second, _⟩ := h
  cases source with
  | app left right =>
    have call := spine_sound q.key read
    rw [applyArgs_nil] at call
    rw [← call] at left
    have body := (closed w eq template width built made).substitute
      (substitution := (Fin.elim0 : Sub Nat 0 n)) (fun j => j.elim0)
    have mid := feed_free body (arguments_free left) first
    have final := feed_free mid (operands_free args right (by simp)) second
    cases final with
    | pair _ free => exact free

theorem excludes (closed : Closed q keep) (missing : ¬ keep c)
    (h : Selected J q keep t u) (source : FreeOf c t) : FreeOf c u := by
  obtain ⟨i, kept, step⟩ := h
  exact avoids step source fun w eq code width built made =>
    closed i w eq code kept width built made c missing

/-- The relation used to compare indices is stable under every
well-scoped substitution. No symmetry, termination or uniqueness
of the comparison proof is needed here. -/
structure Comparison where
  joins : {k : Nat} → Term k → Term k → Prop
  substitute : ∀ {k m : Nat} {a b : Term k}, joins a b →
    ∀ σ : Sub Nat k m, joins (subst σ a) (subst σ b)

variable {m : Nat} {R : Comparison}

theorem changed_call {k : Nat} (h : Same R.joins k t u) (σ : Sub Nat n m) :
    Same R.joins k (subst σ t) (subst σ u) := by
  induction h with
  | fixed => exact .fixed _
  | compare _ h ih => exact .compare ih (R.substitute h σ)

theorem changed_operands {xs ys} (h : Operands t xs ys) (σ : Sub Nat n m) :
    Operands (subst σ t) (xs.map (subst σ)) (ys.map (subst σ)) := by
  induction h with
  | stop => exact .stop ..
  | more _ ih => exact .more ih

theorem changed_feed {xs} (h : feed t xs = some u) (σ : Sub Nat n m) :
    feed (subst σ t) (xs.map (subst σ)) = some (subst σ u) := by
  induction xs generalizing t with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases t <;> try contradiction
    simp only [subst,List.map_cons,feed,← subst_inst0]
    exact ih h

theorem continues (h : Fires R.joins q i t u) (σ : Sub Nat n m) :
    Fires R.joins q i (subst σ t) (subst σ u) := by
  obtain ⟨w, eq, template, f, v, xs, ys, k, g,
    width, built, made, rfl, read, args, first, second, coord⟩ := h
  have name := spine_sound q.key read
  rw [applyArgs_nil] at name
  have new := changed_feed first σ
  have closed : (fun i : Fin 0 => subst σ (Fin.elim0 i)) = Fin.elim0 :=
    funext fun j => j.elim0
  rw [subst_comp, closed] at new
  refine ⟨w, eq, template, _, _, xs.map (subst σ), ys.map (subst σ), _, _, width, built,
    made, rfl, ?_, changed_operands args σ, new, changed_feed second σ, changed_call coord σ⟩
  rw [← name]
  simp [spine_apply, spine, subst]

def table (R : Comparison) (q : Request) (keep : DeclName → Prop) : RootComputation Nat where
  step := Selected R.joins q keep
  substitute := by
    rintro n m σ t u ⟨i, kept, p⟩
    exact ⟨i, kept, continues p σ⟩
  rename := by
    rintro n m ρ t u ⟨i, kept, p⟩
    exact ⟨i, kept, by simpa using continues p (renSub ρ)⟩

def source (R : Comparison) (q : Request) (ok : Valid q.family) : RootComputation Nat where
  step t u := ∃ i, Layer R.joins q i t u
  substitute := by
    rintro n m σ t u ⟨i, p⟩
    exact ⟨i, no_invention ok (continues (realizes ok p) σ)⟩
  rename := by
    rintro n m ρ t u ⟨i, p⟩
    exact ⟨i, no_invention ok (by simpa using continues (realizes ok p) (renSub ρ))⟩

theorem covers_of (h : Within keep t) : Covers keep t := by
  intro c occurs
  by_contra absent
  exact occurs (h c absent)

variable {H : Nat → Nat → Prop}

theorem projected_step (ok : Valid q.family) (initial : Within keep t) :
    StepCore (table R q keep) H t u ↔ StepCore (source R q ok) H t u := by
  constructor
  · intro step
    exact SupportRestriction.move (keep := keep)
      (fun h hx => (selected_iff ok (covers_of hx)).mp h) step initial
  intro step
  exact SupportRestriction.move (keep := keep)
    (fun h hx => (selected_iff ok (covers_of hx)).mpr h) step initial

/-- Compose this restriction with those of other induction operations
and transparent definitions at the same support. -/
theorem restrict (R : Comparison) (ok : Valid q.family) (closed : Closed q keep) :
    Restriction keep (table R q keep) (source R q ok) where
  roots hx := selected_iff ok (covers_of hx)
  avoids miss s := excludes closed miss s

open Relation (ReflTransGen)

/-- Closure is needed for subsequent calls, not for the first step. -/
theorem runs (ok : Valid q.family) (closed : Closed q keep) (initial : Within keep t) :
    ReflTransGen (StepCore (table R q keep) H) t u ↔
      ReflTransGen (StepCore (source R q ok) H) t u :=
  (restrict R ok closed).runs initial

/-- Coalescing by forward paths is insensitive to the selection on
both sides. This is not a claim about arbitrary symmetric zigzags. -/
theorem common_reduct (ok : Valid q.family) (closed : Closed q keep)
    (left : Within keep t) (right : Within keep u) :
    (∃ z, ReflTransGen (StepCore (table R q keep) H) t z ∧
          ReflTransGen (StepCore (table R q keep) H) u z) ↔
    (∃ z, ReflTransGen (StepCore (source R q ok) H) t z ∧
          ReflTransGen (StepCore (source R q ok) H) u z) :=
  exists_congr fun _ => and_congr (runs ok closed left) (runs ok closed right)

namespace Signal

open ConstructorLayer (children)

def request : Request :=
  ⟨⟨`Signal, 0, .head 0, [⟨`red, .const `Signal, []⟩, ⟨`green, .const `Signal, []⟩]⟩, 0⟩
def keepRed (c : DeclName) := c ≠ `green

theorem valid : Valid request.family :=
  (InductionArticle.verify_iff _).mp (by decide +kernel)

def literal : Comparison where
  joins := Eq
  substitute := by rintro _ _ _ _ rfl _; rfl

def header : List (Term n) := [.const `motive, .const `stop, .const `go]
def ask (v : Term n) := Tm.app (applyArgs (.const request.key) header) v

theorem outside {c} (miss : ¬ keepRed c) : c = `green := by
  by_contra neq
  exact miss neq

theorem closed : Closed request keepRed := by
  intro i w e code kept width built made c miss
  obtain rfl := outside miss
  have pos : i = ⟨0, by decide⟩ := by
    have size : i.val < 2 := i.isLt
    have diff : i.val ≠ 1 := by
      intro one
      have right : i = ⟨1, by decide⟩ := Fin.ext one
      subst i
      exact kept rfl
    exact Fin.ext (by simp; omega)
  subst i
  have noAxes : w = 0 := Option.some.inj width.symm
  subst w
  have read : ((law request 0).bind (pack 0 0 3)).map (absent `green) = some true := by
    decide +kernel
  rw [built, Option.bind_some] at read
  change pack 0 0 3 e = some code at made
  rw [made] at read
  exact (absent_iff ..).mp (Option.some.inj read)

theorem red : Layer literal.joins request ⟨0, by decide⟩
    (ask (.const `red) : Term n) (.const `stop) := by
  refine ⟨header, [], .const `Signal, .const `stop, [], [], [], rfl, rfl, rfl, rfl,
    ?_, .nil, rfl, rfl⟩
  simp [children, request, spine]

theorem red_under_binder :
    StepCore (table literal request keepRed) Eq
      (.lam (ask (.const `red)) : Term 0) (.lam (.const `stop)) :=
  .congLam (.root ⟨⟨0, by decide⟩, by change (`red : DeclName) ≠ `green; decide +kernel,
    realizes valid red⟩)

/-- The old open call mentions no green light. Specialization by a
value outside the original support can require another equation. -/
theorem new_subject :
    let call := ask (.var 0 : Term 1)
    let input := inst0 (.const `green) call
    Within keepRed call ∧
    (source literal request valid).step input (.const `go) ∧
    ¬ ∃ y, (table literal request keepRed).step input y := by
  intro call input
  have green : Layer literal.joins request ⟨1, by decide⟩ input (.const `go) := by
    refine ⟨header, [], .const `Signal, .const `go, [], [], [], rfl, rfl, rfl, rfl,
      ?_, .nil, rfl, rfl⟩
    simp [children, request, spine]
  refine ⟨?_, ⟨_, green⟩, fun h => ((necessary_and_sufficient valid keepRed green).mp h) rfl⟩
  intro c miss
  obtain rfl := outside miss
  apply (absent_iff ..).mp
  decide +kernel

open TypedEquality (deltaComputation)
open TypedEquality.Normalization (RootComputation.union)

/-- The client asks about a named light. The selected system keeps
the red law and the definition of the light, not the green law.
Its two steps unfold the name and select the red method. -/
theorem named_light :
    let light := deltaComputation `light (.const `red : Term 0)
    let selected := RootComputation.union (table literal request keepRed) light
    let full := RootComputation.union (source literal request valid) light
    let call := ask (.const `light : Term 0)
    ReflTransGen (StepCore selected Eq) call (.const `stop) ∧
    ∀ v, ReflTransGen (StepCore selected Eq) call v ↔ ReflTransGen (StepCore full Eq) call v := by
  intro light selected full call
  have inside : Within keepRed (.const `red : Term 0) := by
    intro c miss
    obtain rfl := outside miss
    exact .const (by decide +kernel)
  have visible := Restriction.expose (name := `light) inside
  have initial : Within keepRed call := by
    intro c miss
    obtain rfl := outside miss
    apply (absent_iff ..).mp
    decide +kernel
  refine ⟨?_, fun v => ((restrict literal valid closed).union visible).runs initial⟩
  have unfoldName : StepCore selected Eq call (ask (.const `red)) :=
    .congAppArg (.root (.inr ⟨rfl, rfl⟩))
  exact (ReflTransGen.single unfoldName).tail (.root (.inl
    ⟨⟨0, by decide⟩, by change (`red : DeclName) ≠ `green; decide +kernel,
      realizes valid red⟩))

end Signal

end Mettapedia.Languages.MeTTa.Relay.ConstructorFiring
