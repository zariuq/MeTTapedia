module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionNativeSearch

/-!
# Agreement at the lexical view of an inference

Two registries can have different intermediate states. Only the names
and constructor interpretations presented at this occurrence affect
the reading of the terms. The property is stable under every binder
and under dependent instantiation of the collection element type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open JudgmentTelescopes (Rule)
open DependentJudgments

namespace Native

open MovementTelescopes (Site)

variable (T : Motion.Theory)

structure Visible (e f : Entry) : Prop where
  families : types e = types f
  operations : globals e = globals f
  heads : constructor e = constructor f

namespace Visible

variable {e f : Entry}

theorem of_view (same : e.view = f.view) : Visible e f where
  families := by rw [types,types,same]
  operations := by rw [globals,globals,same]
  heads := by funext x; rw [constructor,constructor,same]

theorem params (same : Visible e f) (xs : List ContextualOperationDeclarations.Argument) :
    parameters e xs = parameters f xs := by
  rw [parameters,parameters,same.operations,same.families]

mutual
theorem value {n : Nat} (same : Visible e f) (a : Option (Term n)) (s : Names n) :
    ∀ p, expressionAt e a s p = expressionAt f a s p
  | .fvar _ | .bvar _ => by rw [expressionAt,expressionAt]
  | .apply name xs => by
    have slots (k : Nat) (Δ : Context k) :=
      telescope same s Δ (j := 0) Fin.elim0 xs
    rw [expressionAt,expressionAt,same.heads]
    simp only [many same s xs,slots]
  | .lambda hint body => by
    rw [expressionAt,expressionAt,value same none (DependentBinders.push s hint) body]
  | .multiLambda k names body => by
    rw [expressionAt,expressionAt]
    have under {m : Nat} (scope : Names m) := value same none scope body
    simp only [under]
  | .subst body v => by
    rw [expressionAt,expressionAt,value same none s v,
      value same none (DependentBinders.push s none) body]
  | .collection kind xs rest => by
    rw [expressionAt,expressionAt]
    have reads (ty : Term n) := elements same ty s xs
    simp only [reads]
    cases xs with
    | nil => rfl
    | cons h ms =>
      cases h with
      | apply head args =>
        cases args with
        | nil => rfl
        | cons body tail =>
          cases tail with
          | nil =>
            have rest (ty : Term n) := elements same ty s ms
            simp only [value same a s body,rest]
          | cons => rfl
      | _ => rfl
termination_by structural p => p

theorem many {n : Nat} (same : Visible e f) (s : Names n) :
    ∀ ps, expressionsAt e s ps = expressionsAt f s ps
  | [] => by rw [expressionsAt,expressionsAt]
  | p :: ps => by rw [expressionsAt,expressionsAt,value same none s p,many same s ps]
termination_by structural ps => ps

theorem elements {n : Nat} (same : Visible e f) (a : Term n) (s : Names n) :
    ∀ ps, collectionElements e a s ps = collectionElements f a s ps
  | [] => by rw [collectionElements,collectionElements]
  | p :: ps => by
    rw [collectionElements,collectionElements,value same (some a) s p,elements same a s ps]
termination_by structural ps => ps

theorem telescope {n k j : Nat} (same : Visible e f) (s : Names n) (Δ : Context k) (σ : Assignment j n) :
    ∀ xs, readTelescope e s Δ σ xs = readTelescope f s Δ σ xs
  | [] => by rw [readTelescope,readTelescope]
  | p :: ps => by
    rw [readTelescope,readTelescope]
    have rest (t : Term n) := telescope (j := j+1) same s Δ (Fin.cases t σ) ps
    simp only [value same _ s p,rest]
termination_by structural ps => ps
end

theorem call {n : Nat} (same : Visible e f) (ds : Signature) (s : Names n) (q : Judgments.Call) :
    readCall e ds s q = readCall f ds s q := by
  simp only [readCall,same.telescope]

end Visible

variable (e f : Entry) (ds : Signature) (g h : Motion.Suggestions)

private def Independent (p : Judgments.Premise) :=
  ∀ {n} (s : Motion.Scope n),
    Motion.premise e ds g s (JudgmentFormation.premise p) =
      Motion.premise f ds h s (JudgmentFormation.premise p)

private theorem list_independent (ps : List Judgments.Premise)
    (each : ∀ p ∈ ps, Independent e f ds g h p) {n : Nat} (s : Motion.Scope n) :
    Motion.premises e ds g s (ps.map JudgmentFormation.premise) =
      Motion.premises f ds h s (ps.map JudgmentFormation.premise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at each
    simp only [List.map_cons,Motion.premises,each.1 s,ih each.2]

private theorem independent (same : Visible e f) (p : Judgments.Premise) : Independent e f ds g h p := by
  induction p using JudgmentFormation.premise.induct with
  | case1 => intro n s; simp only [JudgmentFormation.premise,Motion.premise,same.call]
  | case2 x a body ih =>
    intro n s
    simp only [JudgmentFormation.premise,Motion.premise,list_independent e f ds g h body ih]
  | case3 _ body ih =>
    intro n s
    simp only [JudgmentFormation.premise,Motion.premise,same.call,list_independent e f ds g h body ih]
  | case4 k =>
    intro n s
    cases k with
    | holds relation =>
      cases relation <;>
        simp only [JudgmentFormation.premise,Motion.premise,List.reverse_nil,Motion.below,
          Motion.comparison,expression,same.value]
    | _ => simp only [JudgmentFormation.premise,Motion.premise,List.reverse_nil,Motion.below,
          Motion.comparison,expression,same.value]

theorem Visible.premises (same : Visible e f) (ps : List Judgments.Premise)
    {n : Nat} (scope : Motion.Scope n) :
    Motion.premises e ds g scope (ps.map JudgmentFormation.premise) =
      Motion.premises f ds h scope (ps.map JudgmentFormation.premise) :=
  list_independent e f ds g h ps (fun p _ => independent e f ds g h same p) scope

theorem lexical (s : Site) {r : Rule} (selected : located s = some r) :
    scheme e ds r = Motion.lower e ds g s := by
  obtain ⟨o,claim | movement,k⟩ := s
  · cases selected
    have same (current : Entry) {n : Nat} (scope : Motion.Scope n) :=
      Visible.premises current current ds (Motion.synthesize e (Motion.allowance e)) g
        (Visible.of_view rfl) claim.premises scope
    simp only [scheme,Motion.lower,Motion.openClause,Motion.clause,Motion.LocalReplies.ordinary,Motion.result,bind,pure,
      Option.bind_some,same]
  · contradiction

/-- Only the original inference sites contribute to this projection.
A movement never changes the ordinal of another movement in the source. -/
def projection (xs : List Site) (ys : List (Motion.Scheme ds)) :=
  (xs.zip ys).filterMap fun (s,r) => (located s).map (fun _ => r)

private theorem retained (advice : Motion.Advice) {xs : List Site} {ys : List (Motion.Scheme ds)}
    (found : List.Forall₂
      (fun s r => Motion.lower e ds (advice e s) s = some r) xs ys) :
    (xs.filterMap located).mapM (scheme e ds) = some (projection ds xs ys) := by
  induction found with
  | nil => rfl
  | @cons s r xs ys compiled _ ih =>
    cases seen : located s with
    | none => simpa [projection,seen] using ih
    | some row =>
      have chosen := (lexical e ds (advice e s) s seen).trans compiled
      simp only [List.filterMap_cons,seen,List.mapM_cons,chosen,ih,
        projection,List.zip_cons_cons,Option.map_some,bind,pure,Option.bind_some]

theorem ordered :
    (T.source.sites.filterMap located).mapM (scheme T.entry T.judgments) =
      some (projection T.judgments T.source.sites T.sites) :=
  retained T.entry T.judgments T.advice T.aligned

#print axioms lexical
#print axioms ordered
#print axioms Visible.premises
#print axioms Visible.value
#print axioms Visible.call

end Native
end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
