module

public import Mettapedia.Logic.SaturatedModels.RegularQuotientModel

/-!
# Observed types are exact

A set of laws `E` presents a model `TermModel E`: ground terms, equal when the
laws make them equal. The model may be infinite and its equality undecidable.
A finite table `A` (the existing `DTA`) gives every ground term a state, and a
*type* is a set of states. This file proves that the finite check decides, for
all elements of the model at once:

* whether the types respect the laws (`lawful_iff`);
* whether one type is contained in another (`meaning_subset_iff`);
* whether a recursive program maps one type into another (`typed_iff`);
* which distinctions the asked types need (`Keep.exact`, `Keep.least`).

Every negative answer comes with ground terms, that is, with values a program
can hold and run. Nothing is assumed about `E`: no saturation, confluence,
termination or decidability. `isType_iff_finite_kinds` says which sets of
model elements can be types at all: those with finitely many kinds of element.

The general facts are classical (recognizable sets of an algebra,
Mezei--Wright 1967; Myhill--Nerode for trees; typechecking tree homomorphisms
by inverse images). The point is their combination over a presented model and
the match with the Relay library `relay_observed_types.metta`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObservedTypes

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Regular

universe u v w

section Theory

variable {σ : LPSignature.{u, u, v, u}} {Q : Type w}

/-! ## 1. The states that values really reach -/

/-- Some ground term has this state. -/
def Reached (A : DTA σ Q) (q : Q) : Prop := ∃ t : GroundTerm σ, A.evalGround t = q

/-- A list of example values that no constructor leads out of. This is what the
library's search returns: one smallest example per state. -/
structure Closed (A : DTA σ Q) (rows : List (GroundTerm σ)) : Prop where
  const : ∀ c, ∃ r ∈ rows, A.evalGround r = A.constState c
  func : ∀ f (args : Fin (σ.functionArity f) → GroundTerm σ), (∀ i, args i ∈ rows) →
    ∃ r ∈ rows, A.evalGround r = A.funState f fun i => A.evalGround (args i)

/-- A closed list speaks for every value, however large. -/
theorem Closed.covers {A : DTA σ Q} {rows : List (GroundTerm σ)} (closed : Closed A rows)
    (t : GroundTerm σ) : ∃ r ∈ rows, A.evalGround r = A.evalGround t := by
  induction t with
  | const c => exact closed.const c
  | app f args ih =>
      choose r mem same using ih
      obtain ⟨s, hs, eq⟩ := closed.func f r mem
      exact ⟨s, hs, eq.trans (congrArg (A.funState f) (funext same))⟩

theorem Closed.reached_iff {A : DTA σ Q} {rows : List (GroundTerm σ)} (closed : Closed A rows)
    (q : Q) : Reached A q ↔ ∃ r ∈ rows, A.evalGround r = q := by
  constructor
  · rintro ⟨t, rfl⟩
    exact closed.covers t
  · rintro ⟨r, _, rfl⟩
    exact ⟨r, rfl⟩

/-- Closedness is a finite check on the listed states. -/
theorem closed_of_states {A : DTA σ Q} {rows : List (GroundTerm σ)}
    (const : ∀ c, A.constState c ∈ rows.map A.evalGround)
    (func : ∀ f (qs : Fin (σ.functionArity f) → Q), (∀ i, qs i ∈ rows.map A.evalGround) →
      A.funState f qs ∈ rows.map A.evalGround) : Closed A rows := by
  constructor
  · intro c
    simpa only [List.mem_map] using const c
  · intro f args mem
    simpa only [List.mem_map] using func f (fun i => A.evalGround (args i))
      fun i => List.mem_map.2 ⟨args i, mem i, rfl⟩

/-- For a finite table the search always has something to find. -/
theorem exists_closed [Finite Q] (A : DTA σ Q) : ∃ rows, Closed A rows := by
  classical
  have := Fintype.ofFinite {q // Reached A q}
  let pick : {q // Reached A q} → GroundTerm σ := fun q => q.2.choose
  have spec : ∀ q, A.evalGround (pick q) = q.1 := fun q => q.2.choose_spec
  refine ⟨(Finset.univ.image pick).toList, ?_, ?_⟩
  · intro c
    exact ⟨pick ⟨_, .const c, rfl⟩, by simp, spec _⟩
  · intro f args _
    exact ⟨pick ⟨_, .app f args, rfl⟩, by simp, spec _⟩

/-! ## 2. Laws: when is a type a set of elements of the model? -/

/-- The finite law check: each law holds at all assignments of reached states. -/
def Lawful (A : DTA σ Q) (E : Set (Equation σ)) : Prop :=
  ∀ e ∈ E, ∀ ρ : σ.vars → Q, (∀ x, Reached A (ρ x)) →
    A.evalTerm ρ e.left = A.evalTerm ρ e.right

/-- **The law check is exact.** It passes exactly when values made equal by the
laws, in any number of steps and inside any larger value, always look the same. -/
theorem lawful_iff (A : DTA σ Q) (E : Set (Equation σ)) :
    Lawful A E ↔ ∀ s t, GroundCongruent E s t → A.evalGround s = A.evalGround t := by
  constructor
  · intro ok s t same
    induction same with
    | rule e he γ =>
        rw [A.evalGround_groundTerm, A.evalGround_groundTerm]
        exact ok e he _ fun x => ⟨γ x, rfl⟩
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | app f _ ih => exact congrArg (A.funState f) (funext ih)
  · intro same e he ρ real
    obtain ⟨γ, hγ⟩ : ∃ γ : Grounding σ, ∀ x, A.evalGround (γ x) = ρ x :=
      ⟨fun x => (real x).choose, fun x => (real x).choose_spec⟩
    have inst := same _ _ (.rule e he γ)
    rwa [A.evalGround_groundTerm, A.evalGround_groundTerm, funext hγ] at inst

/-- When the check fails, two equal values are told apart by some type. -/
theorem not_lawful_iff (A : DTA σ Q) (E : Set (Equation σ)) :
    ¬ Lawful A E ↔
      ∃ s t, GroundCongruent E s t ∧ ∃ S : Set Q, A.evalGround s ∈ S ∧ A.evalGround t ∉ S := by
  rw [lawful_iff]
  push Not
  constructor
  · rintro ⟨s, t, same, ne⟩
    exact ⟨s, t, same, {A.evalGround s}, rfl, fun h => ne h.symm⟩
  · rintro ⟨s, t, same, S, hs, ht⟩
    exact ⟨s, t, same, fun eq => ht (eq ▸ hs)⟩

variable {A : DTA σ Q} {E : Set (Equation σ)}

/-- What the table sees in an element of the infinite model. -/
def view (ok : Lawful A E) : TermModel E → Q :=
  Quotient.lift A.evalGround ((lawful_iff A E).1 ok)

@[simp] theorem view_mk (ok : Lawful A E) (t : GroundTerm σ) :
    view ok (⟦t⟧ : TermModel E) = A.evalGround t := rfl

/-- The set of model elements a type stands for. -/
def meaning (ok : Lawful A E) (S : Set Q) : Set (TermModel E) := view ok ⁻¹' S

/-- Union, intersection and negation of types are those of sets. -/
theorem meaning_union (ok : Lawful A E) (S T : Set Q) :
    meaning ok (S ∪ T) = meaning ok S ∪ meaning ok T := rfl
theorem meaning_inter (ok : Lawful A E) (S T : Set Q) :
    meaning ok (S ∩ T) = meaning ok S ∩ meaning ok T := rfl
theorem meaning_compl (ok : Lawful A E) (S : Set Q) :
    meaning ok Sᶜ = (meaning ok S)ᶜ := rfl

/-! ## 3. Inclusion of types -/

/-- **Inclusion is exact.** One type contains another over the whole model
exactly when it does so on the reached states. -/
theorem meaning_subset_iff (ok : Lawful A E) (S T : Set Q) :
    meaning ok S ⊆ meaning ok T ↔ ∀ q, Reached A q → q ∈ S → q ∈ T := by
  constructor
  · rintro sub q ⟨t, rfl⟩ hq
    exact sub (show (⟦t⟧ : TermModel E) ∈ meaning ok S from hq)
  · intro sub x
    exact Quotient.inductionOn x fun t ht => sub _ ⟨t, rfl⟩ ht

/-- A failed inclusion has an exception that is a ground term. -/
theorem not_subset_iff (ok : Lawful A E) (S T : Set Q) :
    ¬ meaning ok S ⊆ meaning ok T ↔
      ∃ t : GroundTerm σ, A.evalGround t ∈ S ∧ A.evalGround t ∉ T := by
  rw [meaning_subset_iff]
  push Not
  constructor
  · rintro ⟨q, ⟨t, rfl⟩, hs, ht⟩
    exact ⟨t, hs, ht⟩
  · rintro ⟨t, hs, ht⟩
    exact ⟨_, ⟨t, rfl⟩, hs, ht⟩

/-- The library's test, on a closed list of example values. -/
def included (A : DTA σ Q) (rows : List (GroundTerm σ)) (S T : Q → Bool) : Bool :=
  rows.all fun r => !S (A.evalGround r) || T (A.evalGround r)

theorem included_iff {rows : List (GroundTerm σ)} (closed : Closed A rows)
    (ok : Lawful A E) (S T : Q → Bool) :
    included A rows S T = true ↔
      meaning ok {q | S q = true} ⊆ meaning ok {q | T q = true} := by
  rw [meaning_subset_iff]
  simp only [included, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Set.mem_ofPred_eq]
  constructor
  · intro all q hq hs
    obtain ⟨r, hr, rfl⟩ := (closed.reached_iff q).1 hq
    exact (all r hr).resolve_left (by simp [hs])
  · intro sub r _
    cases hs : S (A.evalGround r) with
    | false => exact .inl rfl
    | true => exact .inr (sub _ ⟨r, rfl⟩ hs)

/-! ## 4. Programs -/

/-- The right side of a clause for a constructor with `n` parts: constructors,
the parts, calls of programs `P` on the parts, and type tests on the parts. -/
inductive Body (σ : LPSignature.{u, u, v, u}) (Q : Type w) (P : Type*) (n : ℕ) where
  | part (i : Fin n) : Body σ Q P n
  | call (p : P) (i : Fin n) : Body σ Q P n
  | const (c : σ.constants) : Body σ Q P n
  | app (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → Body σ Q P n) : Body σ Q P n
  | test (T : Q → Bool) (i : Fin n) (yes no : Body σ Q P n) : Body σ Q P n

section Programs

variable {P : Type*} {n : ℕ}

/-- Run a clause on values. -/
def Body.run (A : DTA σ Q) (parts : Fin n → GroundTerm σ) (calls : P → Fin n → GroundTerm σ) :
    Body σ Q P n → GroundTerm σ
  | .part i => parts i
  | .call p i => calls p i
  | .const c => .const c
  | .app f args => .app f fun i => (args i).run A parts calls
  | .test T i yes no =>
      if T (A.evalGround (parts i)) then yes.run A parts calls else no.run A parts calls

/-- Run the same clause on table entries. -/
def Body.see (A : DTA σ Q) (parts : Fin n → Q) (calls : P → Fin n → Q) : Body σ Q P n → Q
  | .part i => parts i
  | .call p i => calls p i
  | .const c => A.constState c
  | .app f args => A.funState f fun i => (args i).see A parts calls
  | .test T i yes no => if T (parts i) then yes.see A parts calls else no.see A parts calls

theorem Body.see_run (A : DTA σ Q) (parts : Fin n → GroundTerm σ)
    (calls : P → Fin n → GroundTerm σ) (b : Body σ Q P n) :
    A.evalGround (b.run A parts calls) =
      b.see A (fun i => A.evalGround (parts i)) (fun p i => A.evalGround (calls p i)) := by
  induction b with
  | part | call | const => rfl
  | app f args ih => exact congrArg (A.funState f) (funext ih)
  | test T i yes no ihy ihn =>
      simp only [Body.run, Body.see]
      split
      · exact ihy
      · exact ihn

/-- Finitely or infinitely many programs, defined together: one clause for
every program and constructor. -/
structure Programs (σ : LPSignature.{u, u, v, u}) (Q : Type w) (P : Type*) where
  const : P → σ.constants → Body σ Q P 0
  func : P → (f : σ.functionSymbols) → Body σ Q P (σ.functionArity f)

/-- Ordinary recursive execution. -/
def Programs.run (A : DTA σ Q) (prog : Programs σ Q P) : GroundTerm σ → P → GroundTerm σ
  | .const c, p => (prog.const p c).run A Fin.elim0 fun _ => Fin.elim0
  | .app f args, p => (prog.func p f).run A args fun q i => prog.run A (args i) q

/-- The table of a value together with all program results on it. -/
def Programs.table (A : DTA σ Q) (prog : Programs σ Q P) : DTA σ (Q × (P → Q)) where
  constState c := (A.constState c, fun p => (prog.const p c).see A Fin.elim0 fun _ => Fin.elim0)
  funState f xs := (A.funState f fun i => (xs i).1,
    fun p => (prog.func p f).see A (fun i => (xs i).1) fun q i => (xs i).2 q)
  relState r xs := A.relState r fun i => (xs i).1

/-- One finite table records what the programs do on every value. -/
theorem Programs.table_eval (A : DTA σ Q) (prog : Programs σ Q P) (t : GroundTerm σ) :
    (prog.table A).evalGround t = (A.evalGround t, fun p => A.evalGround (prog.run A t p)) := by
  induction t with
  | const c =>
      refine Prod.ext rfl (funext fun p => ?_)
      simp only [DTA.evalGround, Programs.table, Programs.run, Body.see_run]
      congr 1 <;> funext i <;> first | exact i.elim0 | (funext j; exact j.elim0)
  | app f args ih =>
      change (prog.table A).funState f (fun i => (prog.table A).evalGround (args i)) = _
      rw [funext ih]
      simp only [Programs.table, DTA.evalGround, Programs.run, Body.see_run]

/-- Program `p` maps every value of type `S` into type `T`. -/
def Typed (A : DTA σ Q) (prog : Programs σ Q P) (p : P) (S T : Set Q) : Prop :=
  ∀ t : GroundTerm σ, A.evalGround t ∈ S → A.evalGround (prog.run A t p) ∈ T

/-- **Typing is exact.** A program has an arrow type exactly when the reached
rows of its table say so. -/
theorem typed_iff (A : DTA σ Q) (prog : Programs σ Q P) (p : P) (S T : Set Q) :
    Typed A prog p S T ↔ ∀ r, Reached (prog.table A) r → r.1 ∈ S → r.2 p ∈ T := by
  constructor
  · rintro typed r ⟨t, rfl⟩ hs
    rw [prog.table_eval] at hs ⊢
    exact typed t hs
  · intro rows t hs
    simpa only [prog.table_eval] using rows _ ⟨t, rfl⟩ (by simpa only [prog.table_eval] using hs)

/-- A type error is a value: an input of type `S` whose result is not in `T`. -/
theorem not_typed_iff (A : DTA σ Q) (prog : Programs σ Q P) (p : P) (S T : Set Q) :
    ¬ Typed A prog p S T ↔
      ∃ t, A.evalGround t ∈ S ∧ A.evalGround (prog.run A t p) ∉ T := by
  simp only [Typed]
  push Not
  rfl

/-- The library's test on a closed list of example values for the pair table. -/
def typedRows (A : DTA σ Q) (prog : Programs σ Q P) (rows : List (GroundTerm σ)) (p : P)
    (S T : Q → Bool) : Bool :=
  rows.all fun r => !S (A.evalGround r) || T (A.evalGround (prog.run A r p))

theorem typedRows_iff {prog : Programs σ Q P} {rows : List (GroundTerm σ)}
    (closed : Closed (prog.table A) rows) (p : P) (S T : Q → Bool) :
    typedRows A prog rows p S T = true ↔
      Typed A prog p {q | S q = true} {q | T q = true} := by
  rw [typed_iff]
  simp only [typedRows, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Set.mem_ofPred_eq]
  constructor
  · intro all r hr hs
    obtain ⟨t, ht, rfl⟩ := (closed.reached_iff r).1 hr
    rw [prog.table_eval] at hs ⊢
    exact (all t ht).resolve_left (by simp [hs])
  · intro rowsOk r _
    cases hs : S (A.evalGround r) with
    | false => exact .inl rfl
    | true =>
        have := rowsOk _ ⟨r, rfl⟩ (by simpa only [prog.table_eval] using hs)
        exact .inr (by simpa only [prog.table_eval] using this)

/-- The values that `p` sends into `T` form a type again, over the pair table:
the weakest input type that makes `p` safe. -/
def before (p : P) (T : Set Q) : Set (Q × (P → Q)) := {r | r.2 p ∈ T}

theorem mem_before (A : DTA σ Q) (prog : Programs σ Q P) (p : P) (T : Set Q)
    (t : GroundTerm σ) :
    (prog.table A).evalGround t ∈ before p T ↔ A.evalGround (prog.run A t p) ∈ T := by
  rw [prog.table_eval]
  rfl

/-- A program given by one clause for the whole value, which may call the
others on that value. The same pair table settles its types. -/
theorem whole_typed_iff (A : DTA σ Q) (prog : Programs σ Q P) (b : Body σ Q P 1) (S T : Set Q) :
    (∀ t, A.evalGround t ∈ S →
        A.evalGround (b.run A (fun _ => t) fun p _ => prog.run A t p) ∈ T) ↔
      ∀ r, Reached (prog.table A) r → r.1 ∈ S → b.see A (fun _ => r.1) (fun p _ => r.2 p) ∈ T := by
  constructor
  · rintro typed r ⟨t, rfl⟩ hs
    rw [prog.table_eval] at hs ⊢
    simpa only [Body.see_run] using typed t hs
  · intro rows t hs
    have := rows _ ⟨t, rfl⟩ (by simpa only [prog.table_eval] using hs)
    simpa only [prog.table_eval, Body.see_run] using this

/-- Type tests of a clause, asked of a finer table. -/
def Body.refine {Q' : Type*} (look : Q' → Q) : Body σ Q P n → Body σ Q' P n
  | .part i => .part i
  | .call p i => .call p i
  | .const c => .const c
  | .app f args => .app f fun i => (args i).refine look
  | .test T i yes no => .test (fun q => T (look q)) i (yes.refine look) (no.refine look)

def Programs.refine {Q' : Type*} (look : Q' → Q) (prog : Programs σ Q P) : Programs σ Q' P where
  const p c := (prog.const p c).refine look
  func p f := (prog.func p f).refine look

/-- A finer table does not change what a program does. So `before` can be
nested: a type over the pair table of one program is pulled back along the
next in the same way. -/
theorem Programs.run_refine {Q' : Type*} (A : DTA σ Q) (B : DTA σ Q') (look : Q' → Q)
    (finer : ∀ t, look (B.evalGround t) = A.evalGround t) (prog : Programs σ Q P)
    (t : GroundTerm σ) : (prog.refine look).run B t = prog.run A t := by
  have body : ∀ {n : ℕ} (parts : Fin n → GroundTerm σ) (calls : P → Fin n → GroundTerm σ)
      (b : Body σ Q P n), (b.refine look).run B parts calls = b.run A parts calls := by
    intro n parts calls b
    induction b with
    | part | call | const => rfl
    | app f args ih => exact congrArg (GroundTerm.app f) (funext ih)
    | test T i yes no ihy ihn => simp only [Body.refine, Body.run, finer, ihy, ihn]
  induction t with
  | const c => exact funext fun p => body _ _ _
  | app f args ih =>
      refine funext fun p => ?_
      change ((prog.func p f).refine look).run B args
        (fun q i => (prog.refine look).run B (args i) q) = _
      rw [body, show (fun q i => (prog.refine look).run B (args i) q) =
        fun q i => prog.run A (args i) q from funext fun q => funext fun i => by rw [ih i]]
      rfl

/-- **Programs on the infinite model.** The pair table passes the law check
exactly when equal inputs always give results that look the same. -/
theorem respects_iff (A : DTA σ Q) (prog : Programs σ Q P) (E : Set (Equation σ)) :
    Lawful (prog.table A) E ↔ ∀ s t, GroundCongruent E s t →
      A.evalGround s = A.evalGround t ∧
      ∀ p, A.evalGround (prog.run A s p) = A.evalGround (prog.run A t p) := by
  rw [lawful_iff]
  refine forall₃_congr fun s t _ => ?_
  rw [prog.table_eval, prog.table_eval, Prod.ext_iff, funext_iff]

end Programs

/-! ## 5. What has to be remembered -/

section Memory

variable {ι : Type*}

/-- Two values are alike for the questions `L` when no surrounding value ever
makes an answer differ. -/
def Alike (L : ι → Set (GroundTerm σ)) (s t : GroundTerm σ) : Prop :=
  ∀ (c : GroundCtx σ) (i : ι), c.fill s ∈ L i ↔ c.fill t ∈ L i

variable {L : ι → Set (GroundTerm σ)} {s t r : GroundTerm σ}

theorem Alike.refl (t : GroundTerm σ) : Alike L t t := fun _ _ => Iff.rfl
theorem Alike.symm (h : Alike L s t) : Alike L t s := fun c i => (h c i).symm
theorem Alike.trans (h : Alike L s t) (g : Alike L t r) : Alike L s r :=
  fun c i => (h c i).trans (g c i)

theorem Alike.ctx (h : Alike L s t) (c : GroundCtx σ) : Alike L (c.fill s) (c.fill t) :=
  fun d i => by simpa only [GroundCtx.fill_comp] using h (d.comp c) i

/-- Alike parts can be exchanged under any constructor. -/
theorem Alike.app {f : σ.functionSymbols} {l r : Fin (σ.functionArity f) → GroundTerm σ}
    (h : ∀ i, Alike L (l i) (r i)) : Alike L (.app f l) (.app f r) :=
  relates_of_coordinate_updates (step := Alike L)
    (related := fun l r => Alike L (.app f l) (.app f r))
    (fun _ => .refl _) (fun _ _ _ => .trans)
    (fun tuple i value h => by
      simpa only [GroundCtx.fill, Function.update_eq_self] using h.ctx (.app f tuple i .hole))
    l r h

def alikeSetoid (L : ι → Set (GroundTerm σ)) : Setoid (GroundTerm σ) :=
  ⟨Alike L, .refl, .symm, .trans⟩

/-- The kinds of value that the questions distinguish. -/
abbrev Kind (L : ι → Set (GroundTerm σ)) := Quotient (alikeSetoid L)

/-- A memory that suffices: it is computed from the memories of the parts, and
it determines the answers. `M` may be anything, finite or not. -/
structure Memory (L : ι → Set (GroundTerm σ)) (M : Type*) where
  keep : GroundTerm σ → M
  step : ∀ f (l r : Fin (σ.functionArity f) → GroundTerm σ),
    (∀ i, keep (l i) = keep (r i)) → keep (.app f l) = keep (.app f r)
  answers : ∀ i s t, keep s = keep t → (s ∈ L i ↔ t ∈ L i)

theorem Memory.ctx {M : Type*} (m : Memory L M) (h : m.keep s = m.keep t) (c : GroundCtx σ) :
    m.keep (c.fill s) = m.keep (c.fill t) := by
  induction c with
  | hole => exact h
  | app f args i c ih =>
      refine m.step f _ _ fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using ih
      · simp only [Function.update_of_ne hj]

/-- Whatever a sufficient memory forgets, the questions never notice. -/
theorem Memory.alike {M : Type*} (m : Memory L M) (h : m.keep s = m.keep t) : Alike L s t :=
  fun c i => m.answers i _ _ (m.ctx h c)

/-- Remembering just the kind suffices ... -/
def kinds (L : ι → Set (GroundTerm σ)) : Memory L (Kind L) where
  keep t := Quotient.mk _ t
  step _ _ _ h := Quotient.sound (Alike.app fun i => Quotient.exact (h i))
  answers i _ _ h := Quotient.exact h .hole i

/-- ... and no sufficient memory has fewer values than there are kinds. -/
theorem Memory.card_le {M : Type*} [Finite M] (m : Memory L M) :
    Nat.card (Kind L) ≤ Nat.card M := by
  classical
  let back : Set.range m.keep → Kind L := fun v => Quotient.mk _ v.2.choose
  have full : Function.Surjective back := by
    refine fun k => Quotient.inductionOn k fun t => ⟨⟨m.keep t, t, rfl⟩, Quotient.sound ?_⟩
    exact m.alike (Exists.choose_spec (⟨t, rfl⟩ : ∃ u, m.keep u = m.keep t))
  exact (Nat.card_le_card_of_surjective back full).trans
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

/-- The questions "is it in type `T i`?" about values. -/
def asked (A : DTA σ Q) (T : ι → Set Q) (i : ι) : Set (GroundTerm σ) :=
  {t | A.evalGround t ∈ T i}

/-- What the library's `keep` returns. States are sorted into kinds; kinds are
computed from kinds; answers depend on the kind only; and any two kinds have
example values, a surrounding value and a question that needs the difference. -/
structure Keep (A : DTA σ Q) (T : ι → Set Q) (K : Type*) where
  kind : Q → K
  step : ∀ f (l r : Fin (σ.functionArity f) → GroundTerm σ),
    (∀ i, kind (A.evalGround (l i)) = kind (A.evalGround (r i))) →
    kind (A.evalGround (.app f l)) = kind (A.evalGround (.app f r))
  answers : ∀ i s t, kind (A.evalGround s) = kind (A.evalGround t) →
    (A.evalGround s ∈ T i ↔ A.evalGround t ∈ T i)
  example_ : K → GroundTerm σ
  exemplary : ∀ t, kind (A.evalGround (example_ (kind (A.evalGround t)))) = kind (A.evalGround t)
  told : ∀ j k, j ≠ k → ∃ (c : GroundCtx σ) (i : ι),
    ¬ (A.evalGround (c.fill (example_ j)) ∈ T i ↔ A.evalGround (c.fill (example_ k)) ∈ T i)

variable {T : ι → Set Q} {K : Type*}

def Keep.memory (k : Keep A T K) : Memory (asked A T) K where
  keep t := k.kind (A.evalGround t)
  step := k.step
  answers := k.answers

/-- **Forgetting is exact.** Two values have the same kind exactly when no
question in any surrounding value tells them apart. -/
theorem Keep.exact (k : Keep A T K) (s t : GroundTerm σ) :
    k.kind (A.evalGround s) = k.kind (A.evalGround t) ↔ Alike (asked A T) s t := by
  refine ⟨k.memory.alike, fun alike => by_contra fun ne => ?_⟩
  obtain ⟨c, i, differ⟩ := k.told _ _ ne
  have hs := k.memory.alike (k.exemplary s) c i
  have ht := k.memory.alike (k.exemplary t) c i
  exact differ (hs.trans ((alike c i).trans ht.symm))

/-- **Nothing smaller works.** Every sufficient memory, however it is
computed, has at least as many values as `keep` found kinds. -/
theorem Keep.least [Finite K] (k : Keep A T K) (used : ∀ j, ∃ t, k.kind (A.evalGround t) = j)
    {M : Type*} [Finite M] (m : Memory (asked A T) M) : Nat.card K ≤ Nat.card M := by
  refine le_trans ?_ m.card_le
  have : Finite (Kind (asked A T)) := by
    refine Finite.of_surjective (fun j : K => (Quotient.mk _ (k.example_ j) : Kind (asked A T)))
      fun q => Quotient.inductionOn q fun t => ⟨k.kind (A.evalGround t), Quotient.sound ?_⟩
    exact k.memory.alike (k.exemplary t)
  refine Nat.card_le_card_of_injective
    (fun j : K => (Quotient.mk _ (k.example_ j) : Kind (asked A T))) fun j l h => ?_
  have same := (k.exact _ _).2 (Quotient.exact h)
  obtain ⟨s, rfl⟩ := used j
  obtain ⟨t, rfl⟩ := used l
  exact (k.exemplary s).symm.trans (same.trans (k.exemplary t))

end Memory

/-! ## 6. Which sets of model elements are types? -/

theorem _root_.Mettapedia.Logic.LP.FirstOrderRewriting.GroundCongruent.fill
    {E : Set (Equation σ)} {s t : GroundTerm σ} (h : GroundCongruent E s t) (c : GroundCtx σ) :
    GroundCongruent E (c.fill s) (c.fill t) := by
  induction c with
  | hole => exact h
  | app f args i c ih =>
      refine .app f fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using ih
      · simpa only [Function.update_of_ne hj] using .refl _

/-- **When does a question respect the laws?** Exactly when the two sides of
every law instance are alike for it. This is the test for a single program
whose helpers may break a law unseen: the question is then "does the result
look like this?". -/
theorem respects_iff_alike {ι : Type*} (E : Set (Equation σ)) (L : ι → Set (GroundTerm σ)) :
    (∀ s t, GroundCongruent E s t → ∀ i, s ∈ L i ↔ t ∈ L i) ↔
      ∀ e ∈ E, ∀ γ : Grounding σ, Alike L (γ.groundTerm e.left) (γ.groundTerm e.right) := by
  constructor
  · intro same e he γ c i
    exact same _ _ ((GroundCongruent.rule e he γ).fill c) i
  · intro laws s t h
    have alike : Alike L s t := by
      induction h with
      | rule e he γ => exact laws e he γ
      | refl t => exact .refl t
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | app f _ ih => exact .app ih
    exact alike .hole

/-- The values whose class lies in a set of model elements. -/
def valuesOf (E : Set (Equation σ)) (X : Set (TermModel E)) : Unit → Set (GroundTerm σ) :=
  fun _ => {t | (⟦t⟧ : TermModel E) ∈ X}

/-- The table whose states are the kinds themselves. -/
noncomputable def kindTable (L : Unit → Set (GroundTerm σ)) : DTA σ (Kind L) where
  constState c := Quotient.mk _ (.const c)
  funState f xs := Quotient.mk _ (.app f fun i => (xs i).out)
  relState _ _ := false

theorem kindTable_eval (L : Unit → Set (GroundTerm σ)) (t : GroundTerm σ) :
    (kindTable L).evalGround t = Quotient.mk _ t := by
  induction t with
  | const c => rfl
  | app f args ih =>
      change (kindTable L).funState f (fun i => (kindTable L).evalGround (args i)) = _
      rw [funext ih]
      exact Quotient.sound (Alike.app fun i =>
        Quotient.exact (Quotient.out_eq (Quotient.mk (alikeSetoid L) (args i))))

/-- **Which sets can be types.** A set of elements of the infinite model is the
meaning of a type over some finite lawful table exactly when it has finitely
many kinds of element: values that some surrounding value and the question
"is it in the set?" tell apart. No assumption is made about the laws. -/
theorem isType_iff_finite_kinds (E : Set (Equation σ)) (X : Set (TermModel E)) :
    (∃ (Q : Type u) (_ : Finite Q) (A : DTA σ Q) (ok : Lawful A E) (S : Set Q),
      meaning ok S = X) ↔ Finite (Kind (valuesOf E X)) := by
  constructor
  · rintro ⟨Q, _, A, ok, S, rfl⟩
    have alike : ∀ s t, A.evalGround s = A.evalGround t →
        Alike (valuesOf E (meaning ok S)) s t := by
      refine fun s t => Memory.alike (M := Q) ⟨A.evalGround, fun f l r h => ?_, fun _ s t h => ?_⟩
      · exact congrArg (A.funState f) (funext h)
      · change A.evalGround s ∈ S ↔ A.evalGround t ∈ S
        rw [h]
    refine Finite.of_surjective
      (fun q : {q // Reached A q} => (Quotient.mk _ q.2.choose : Kind (valuesOf E (meaning ok S))))
      fun k => Quotient.inductionOn k fun t => ⟨⟨A.evalGround t, t, rfl⟩, Quotient.sound ?_⟩
    exact alike _ _ (Exists.choose_spec (⟨t, rfl⟩ : Reached A (A.evalGround t)))
  · intro finite
    have ok : Lawful (kindTable (valuesOf E X)) E := by
      refine (lawful_iff _ _).2 fun s t same => ?_
      rw [kindTable_eval, kindTable_eval]
      refine Quotient.sound fun c _ => ?_
      change (⟦c.fill s⟧ : TermModel E) ∈ X ↔ (⟦c.fill t⟧ : TermModel E) ∈ X
      rw [show (⟦c.fill s⟧ : TermModel E) = ⟦c.fill t⟧ from Quotient.sound (same.fill c)]
    refine ⟨_, finite, kindTable _, ok, {k | ∃ t, Quotient.mk _ t = k ∧ (⟦t⟧ : TermModel E) ∈ X}, ?_⟩
    ext x
    refine Quotient.inductionOn x fun t => ?_
    change (∃ s, Quotient.mk _ s = (kindTable (valuesOf E X)).evalGround t ∧ _) ↔ _
    rw [kindTable_eval]
    refine ⟨?_, fun h => ⟨t, rfl, h⟩⟩
    rintro ⟨s, h, hs⟩
    exact (Quotient.exact h .hole ()).1 hs

/-! ## 7. Summary -/

/-- **Observed types are exact.** For any laws, any finite or infinite table
that passes the finite law check and any programs over it:
types are sets of model elements closed under union, intersection and
negation; inclusion and arrow types are settled on the reached states; and a
wrong claim always has a ground value as its exception. -/
theorem observed_types_exact {P : Type*} (ok : Lawful A E) (prog : Programs σ Q P) (p : P)
    (S T : Set Q) :
    (meaning ok S ⊆ meaning ok T ↔ ∀ q, Reached A q → q ∈ S → q ∈ T) ∧
    (¬ meaning ok S ⊆ meaning ok T ↔ ∃ t, A.evalGround t ∈ S ∧ A.evalGround t ∉ T) ∧
    (Typed A prog p S T ↔ ∀ r, Reached (prog.table A) r → r.1 ∈ S → r.2 p ∈ T) ∧
    (¬ Typed A prog p S T ↔ ∃ t, A.evalGround t ∈ S ∧ A.evalGround (prog.run A t p) ∉ T) :=
  ⟨meaning_subset_iff ok S T, not_subset_iff ok S T, typed_iff A prog p S T,
    not_typed_iff A prog p S T⟩

end Theory

#print axioms observed_types_exact
#print axioms lawful_iff
#print axioms included_iff
#print axioms typedRows_iff
#print axioms respects_iff
#print axioms whole_typed_iff
#print axioms Programs.run_refine
#print axioms exists_closed
#print axioms Keep.exact
#print axioms Keep.least
#print axioms isType_iff_finite_kinds
#print axioms respects_iff_alike

end Mettapedia.Logic.SaturatedModels.ObservedTypes
