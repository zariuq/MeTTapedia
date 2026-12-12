module

public import Mettapedia.GSLT.Compilation.DemandMonitors
public import Mettapedia.GSLT.Core.StoppingMonitor
public import Mathlib.Computability.RegularExpressions

/-! # Compositional stop declarations for observed words

Regular expressions describe alternative finite success prefixes. The
compiled observer updates a residual expression by a Brzozowski derivative.
Fuel, scheduling and the source reduction relation remain parameters.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.RegularStoppingQueries

open LanguageDef.Extension StoppingMonitor

inductive Declaration (A : Type) where
  | stopOn (expression : RegularExpression A)

def codec (A : Type) : ExactDeclarationCodec (Declaration A) (RegularExpression A) where
  encode := .stopOn
  decode := fun | .stopOn expression => expression
  encode_decode s := by cases s; rfl
  decode_encode _ := rfl

def layer (A : Type) (Base : Type*) := ExactDeclarationCodec.layer Base (codec A)

variable {A : Type}

def alternatives : List (RegularExpression A) → RegularExpression A
  | [] => 0
  | p :: ps => p + alternatives ps

theorem alternatives_spec (ps : List (RegularExpression A)) (word : List A) :
    word ∈ (alternatives ps).matches' ↔ ∃ p ∈ ps, word ∈ p.matches' := by
  induction ps with
  | nil => simp [alternatives]
  | cons p ps ih =>
    simp only [alternatives, RegularExpression.matches'_add, Language.mem_add, ih, List.mem_cons]
    constructor
    · rintro (present | ⟨q, mem, present⟩)
      · exact ⟨p,.inl rfl,present⟩
      · exact ⟨q,.inr mem,present⟩
    · rintro ⟨q, (rfl | mem), present⟩
      · exact .inl present
      · exact .inr ⟨q,mem,present⟩

variable [DecidableEq A]

def monitor (p : RegularExpression A) : DFA A (RegularExpression A) where
  start := p
  step := RegularExpression.deriv
  accept := {q | q.matchEpsilon = true}

theorem residual_accepts (p q : RegularExpression A) (word : List A) :
    ((monitor p).evalFrom q word).matchEpsilon = q.rmatch word := by
  induction word generalizing q with
  | nil => rfl
  | cons a rest ih => exact ih (q.deriv a)

theorem monitor_correct (p : RegularExpression A) (word : List A) :
    word ∈ (monitor p).accepts ↔ word ∈ p.matches' := by
  change ((monitor p).evalFrom p word).matchEpsilon = true ↔ _
  rw [residual_accepts, RegularExpression.rmatch_iff_matches']

/-- The semantic guarantee is for the query attached to this exact base
GSLT. An admissible finite execution supplies the accepted observation word. -/
theorem query_iff (q : (layer A GSLT.{0}).toExtensionLayer.Total) (r : Reading q.1 A)
    (s : q.1.Term) :
    let m := monitor (alternatives q.2)
    (∃ last, (StopAtObservation.stopped (goal r m)).MultiStep (s,m.step m.start (r.read s)) last ∧
      last.2 ∈ m.accept) ↔
      ∃ (t : q.1.Term) (path : IndexedOperational.ExecutionPath q.1 s t) (p : RegularExpression A),
        List.Mem p q.2 ∧ (r.read s :: letters r path) ∈ p.matches' := by
  dsimp only
  rw [stopped_iff]
  exact exists_congr fun t => exists_congr fun path => (monitor_correct _ _).trans (alternatives_spec _ _)

open DemandSaturation DemandExecution
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Relations)

def reply (p : RegularExpression A) : Option Unit := if p.matchEpsilon then some () else none

def seek {R : Relations} (src : AnswerSource R) (q : (layer A Rules).toExtensionLayer.Total)
    (seed : List Expr) (read : List Expr → A) (fuel : Nat) : Option Nat :=
  (DemandMonitors.run src q.1 seed read (monitor (alternatives q.2))
    reply fuel).map Prod.fst

private theorem reply_hit (p : RegularExpression A) (w : List A) :
    reply ((monitor p).eval w) = some () ↔ w ∈ p.matches' := by
  change (if ((monitor p).evalFrom p w).matchEpsilon then some () else none) = some () ↔ _
  rw [residual_accepts]
  by_cases h : w ∈ p.matches' <;> simp [h]

private theorem reply_miss (p : RegularExpression A) (w : List A) :
    reply ((monitor p).eval w) = none ↔ w ∉ p.matches' := by
  change (if ((monitor p).evalFrom p w).matchEpsilon then some () else none) = none ↔ _
  rw [residual_accepts]
  by_cases h : w ∈ p.matches' <;> simp [h]

/-- Exact first matching prefix in the compiled demand-table runner. -/
theorem seek_iff {R : Relations} (src : AnswerSource R) (q : (layer A Rules).toExtensionLayer.Total)
    (seed : List Expr) (read : List Expr → A) (fuel hit : Nat) :
    let matchesAt := fun n => ∃ p : RegularExpression A, List.Mem p q.2 ∧
      DemandMonitors.wordAt (tableAt src q.1 seed) read n ∈ p.matches'
    seek src q seed read fuel = some hit ↔ hit ≤ fuel ∧ matchesAt hit ∧ ∀ k < hit, ¬ matchesAt k := by
  dsimp only
  rw [seek, FirstObservation.time_eq_some, DemandMonitors.run_iff]
  simp only [reply_hit, reply_miss]
  have atRound (n : Nat) :
      DemandMonitors.wordAt (tableAt src q.1 seed) read n ∈ (alternatives q.2).matches' ↔
      ∃ p : RegularExpression A, List.Mem p q.2 ∧ DemandMonitors.wordAt (tableAt src q.1 seed) read n ∈ p.matches' :=
    alternatives_spec q.2 _
  exact and_congr_right fun _ => and_congr (atRound hit) (forall_congr' fun k => forall_congr' fun _ => not_congr (atRound k))

/-- The second letter matters, and reversing the observations changes the answer. -/
example : let ordered : RegularExpression Bool := .comp (.char false) (.char true)
    ordered.rmatch [false,true] = true ∧ ordered.rmatch [true,false] = false ∧
      ordered.rmatch [false] = false := by decide

/-- Already on the one-letter alphabet there are infinitely many distinct
observation languages, indexed by their first accepted length. -/
theorem length_goals_injective : Function.Injective
    (fun k : Nat => (history {w : List Unit | k ≤ w.length}).accepts) := by
  intro i j eq
  simp only [accepts_history] at eq
  have bound (a b : Nat) (same : {w : List Unit | a ≤ w.length} = {w | b ≤ w.length}) : b ≤ a := by
    have ha : List.replicate a () ∈ {w : List Unit | a ≤ w.length} := by simp
    rw [same] at ha
    simpa using ha
  exact Nat.le_antisymm (bound j i eq.symm) (bound i j eq)

end Mettapedia.GSLT.Compilation.RegularStoppingQueries
