module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Evaluator
public import Mettapedia.Machines.TIsa.Derivation.ContinuationPassing

/-!
# Rules with conditions in continuation-passing style

The second stage of the derivation, for rules with conditions. A condition is scanned as a premise
is: each listed value whose match succeeds passes its match on, with the scan of the remaining values
as its failure continuation (`askK`). Each function is proved equal to the direct-style evaluator of
`Conditions.Evaluator`: `solveK_eq` and `rulesK_eq` against the list of matches folded through the
continuations (`chain`), and `runK_eq` against `run`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)

universe uF u v w r

variable {F : Type uF} {T : Type u} {V : Type v} {B : Type w} [DecidableEq V] (M : Matcher T V B)
  (A : Answers F T V B) {R : Type r}

/-- Feed matches to a success continuation, in order, then call the failure continuation. -/
def chain (sk : PointedMatch V B → (Unit → R) → R) (fk : Unit → R) : List (PointedMatch V B) → R
  | [] => fk ()
  | m :: ms => sk m (fun _ => chain sk fk ms)

omit [DecidableEq V] in
theorem chain_append (sk : PointedMatch V B → (Unit → R) → R) (fk : Unit → R) :
    ∀ first second : List (PointedMatch V B),
      chain sk fk (first ++ second) = chain sk (fun _ => chain sk fk second) first
  | [], _ => rfl
  | m :: ms, second => by
      simp only [List.cons_append, chain]
      congr 1
      funext _
      exact chain_append sk fk ms second

/-- **A premise's scan of the store, in continuation-passing style.** -/
def scanK (role : Role) (pattern : T) (next : PointedMatch V B → (Unit → R) → R) :
    List (ℕ × V) → PointedMatch V B → (Unit → R) → R
  | [], _, fk => fk ()
  | x :: rest, m, fk =>
      match attempt M role pattern m.base x with
      | some m' => next ⟨m', m.points⟩ (fun _ => scanK role pattern next rest m fk)
      | none => scanK role pattern next rest m fk

/-- **A condition's scan of its listed values, in continuation-passing style.** -/
def askK (c : Condition F T) (next : PointedMatch V B → (Unit → R) → R) :
    List V → PointedMatch V B → (Unit → R) → R
  | [], _, fk => fk ()
  | point :: rest, m, fk =>
      match answer M A c m point with
      | some m' => next m' (fun _ => askK c next rest m fk)
      | none => askK c next rest m fk

/-- **Goals in continuation-passing style.** -/
def solveK (s : Store V) :
    List (Goal F T) → PointedMatch V B → (PointedMatch V B → (Unit → R) → R) → (Unit → R) → R
  | [], m, sk, fk => sk m fk
  | .premise role pattern :: gs, m, sk, fk =>
      scanK M role pattern (fun m' fk' => solveK s gs m' sk fk') s.occurrences m fk
  | .condition c :: gs, m, sk, fk =>
      askK M A c (fun m' fk' => solveK s gs m' sk fk') (A.list c m.base.bindings) m fk
  | .determinate d :: gs, m, sk, fk =>
      match d.apply M s m.base with
      | some m' => solveK s gs ⟨m', m.points⟩ sk fk
      | none => fk ()

omit [DecidableEq V] in
theorem scanK_eq (role : Role) (pattern : T) (next : PointedMatch V B → (Unit → R) → R)
    (gsSolve : PointedMatch V B → List (PointedMatch V B)) {sk : PointedMatch V B → (Unit → R) → R}
    (nextChain : ∀ m' fk', next m' fk' = chain sk fk' (gsSolve m')) :
    ∀ (cands : List (ℕ × V)) (m : PointedMatch V B) (fk : Unit → R),
      scanK M role pattern next cands m fk =
        chain sk fk (cands.flatMap fun x =>
          match attempt M role pattern m.base x with
          | some m' => gsSolve ⟨m', m.points⟩
          | none => [])
  | [], _, _ => rfl
  | x :: rest, m, fk => by
      simp only [scanK, List.flatMap_cons]
      cases attempt M role pattern m.base x with
      | none =>
          simp only [List.nil_append]
          exact scanK_eq role pattern next gsSolve nextChain rest m fk
      | some m' =>
          simp only
          rw [nextChain, chain_append]
          congr 1
          funext _
          exact scanK_eq role pattern next gsSolve nextChain rest m fk

omit [DecidableEq V] in
theorem askK_eq (c : Condition F T) (next : PointedMatch V B → (Unit → R) → R)
    (gsSolve : PointedMatch V B → List (PointedMatch V B)) {sk : PointedMatch V B → (Unit → R) → R}
    (nextChain : ∀ m' fk', next m' fk' = chain sk fk' (gsSolve m')) :
    ∀ (cands : List V) (m : PointedMatch V B) (fk : Unit → R),
      askK M A c next cands m fk =
        chain sk fk (cands.flatMap fun point =>
          match answer M A c m point with
          | some m' => gsSolve m'
          | none => [])
  | [], _, _ => rfl
  | point :: rest, m, fk => by
      simp only [askK, List.flatMap_cons]
      cases answer M A c m point with
      | none =>
          simp only [List.nil_append]
          exact askK_eq c next gsSolve nextChain rest m fk
      | some m' =>
          simp only
          rw [nextChain, chain_append]
          congr 1
          funext _
          exact askK_eq c next gsSolve nextChain rest m fk

/-- **The CPS goals compute the direct-style matches**, fed to the continuations in order. -/
theorem solveK_eq (s : Store V) :
    ∀ (gs : List (Goal F T)) (m : PointedMatch V B) (sk : PointedMatch V B → (Unit → R) → R)
      (fk : Unit → R), solveK M A s gs m sk fk = chain sk fk (solve M A s gs m)
  | [], m, sk, fk => rfl
  | .premise role pattern :: gs, m, sk, fk => by
      simp only [solveK, solve]
      exact scanK_eq M role pattern _ (solve M A s gs) (fun m' fk' => solveK_eq s gs m' sk fk')
        s.occurrences m fk
  | .condition c :: gs, m, sk, fk => by
      simp only [solveK, solve]
      exact askK_eq M A c _ (solve M A s gs) (fun m' fk' => solveK_eq s gs m' sk fk')
        (A.list c m.base.bindings) m fk
  | .determinate d :: gs, m, sk, fk => by
      simp only [solveK, solve]
      cases d.apply M s m.base with
      | none => rfl
      | some m' => exact solveK_eq s gs ⟨m', m.points⟩ sk fk

/-- **The rules in order, in continuation-passing style**, each started from the empty match. -/
def rulesK (s : Store V) (sk : PointedMatch V B → (Unit → R) → R) :
    List (RuleWithCondition F T) → (Unit → R) → R
  | [], fk => fk ()
  | ρ :: ρs, fk => solveK M A s (goals ρ) (PointedMatch.start M) sk (fun _ => rulesK s sk ρs fk)

theorem rulesK_eq (s : Store V) (sk : PointedMatch V B → (Unit → R) → R) :
    ∀ (P : List (RuleWithCondition F T)) (fk : Unit → R),
      rulesK M A s sk P fk = chain sk fk ((firings M A P s).map Prod.snd)
  | [], _ => rfl
  | ρ :: ρs, fk => by
      simp only [rulesK, firings, List.flatMap_cons, List.map_append, List.map_map]
      rw [solveK_eq, chain_append]
      have rest := rulesK_eq s sk ρs fk
      simp only [firings, List.map_flatMap] at rest
      simp only [Function.comp_def, List.map_id']
      congr 1
      funext _
      rw [rest]
      simp [List.map_flatMap, Function.comp_def]

/-- **The run in continuation-passing style.** The success continuation pays for the firing,
publishes and runs on; with no allowance left it ends exhausted. The failure continuation ends
quiescent. -/
def runK (P : List (RuleWithCondition F T)) : ℕ → Store V → Outcome V
  | 0, s => rulesK M A s (fun _ _ => .exhausted s) P (fun _ => .quiescent s)
  | a + 1, s =>
      rulesK M A s (fun m _ => Derivation.takeAllK s m.base.taken fun s' =>
        Derivation.makeAllK s' m.base.made fun s'' => runK P a s'') P (fun _ => .quiescent s)

omit [DecidableEq V] in
theorem chain_committed (k : PointedMatch V B → Outcome V) (fk : Unit → Outcome V)
    (ms : List (PointedMatch V B)) :
    chain (fun m _ => k m) fk ms = match ms with
      | [] => fk ()
      | m :: _ => k m := by
  cases ms <;> rfl

/-- **The CPS run is the run.** -/
theorem runK_eq (P : List (RuleWithCondition F T)) : ∀ (a : ℕ) (s : Store V), runK M A P a s = run M A P a s
  | 0, s => by
      rw [runK, rulesK_eq, chain_committed]
      cases first : firings M A P s with
      | nil => simp [run, first]
      | cons f rest => simp [run, first]
  | a + 1, s => by
      rw [runK, rulesK_eq, chain_committed]
      cases first : firings M A P s with
      | nil => simp [run, first]
      | cons f rest =>
          simp only [List.map_cons, run, first]
          rw [Derivation.takeAllK_eq, Derivation.makeAllK_eq, runK_eq P a]
          rfl

end Mettapedia.Machines.TIsa.Derivation.Conditions
