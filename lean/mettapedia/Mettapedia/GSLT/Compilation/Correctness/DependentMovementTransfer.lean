module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTables
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReplay
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReplayTranslation

/-!
# Replay after finite reconstruction of a dependent interpretation

Translating the proof changes its index from the original reader to
the reader reconstructed from the finite answers. The proof retains
every source choice, argument, scoped hypothesis, intermediate term
and directed use of an equation. The same translation works on failed
attempts and every prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Advice

open MovementTelescopes (Site Origin)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open ParametricDecode (Hypothesis)


open Hosting.Premises CallReturn
open ReturnReplay (Translation)

section
variable {Q X P I J K L : Type} {a : Program Q Unit P I} {b : Program Q Unit P J}
  [DecidableEq Q] [DecidableEq X] (kind : Q → Shape X)
  {first : ReturnReplay.Reader a K} {second : ReturnReplay.Reader b L}
  (t : Translation first second)

def withConversion : Translation (PathConversion.reader kind first)
    (PathConversion.reader kind second) where
  transfer
    | .inl k => .inl (t.transfer k)
    | .inr (via,k) => .inr (via,t.transfer k)
  clause := by
    intro q key
    cases key with
    | inl k =>
      simpa only [PathConversion.reader,Option.map_map,Function.comp_def] using t.clause q k
    | inr pair =>
      obtain ⟨via,k⟩ := pair
      have eq := congrArg (Option.map (fun body => PathConversion.require body via.calls))
        (t.clause via.center k)
      cases ok : PathConversion.aligned kind q via
      · simp [PathConversion.reader,ok]
      · simpa [PathConversion.reader,ok,Function.comp_def] using eq
  tests := t.tests
  questions := rfl

def withPaths : Translation (PathPremises.reader kind first)
    (PathPremises.reader kind second) where
  transfer
    | .inl k => .inl (t.transfer k)
    | .inr qs => .inr qs
  clause := by
    intro q key
    cases key with
    | inl k =>
      cases path : PathPremises.path kind q with
      | none => simpa [PathPremises.reader,path,Function.comp_def] using t.clause q k
      | some pair => simp [PathPremises.reader,path]
    | inr qs =>
      cases ok : PathPremises.checks kind q qs <;> simp [PathPremises.reader,ok]
  tests := t.tests
  questions := rfl

end

variable (T : Theory) (policy : Advice) (valid : Installed T policy)

def ticket : Ticket T → Ticket (reread T policy valid)
  | ⟨.site i Γ hs σ,h⟩ => ⟨.site i Γ hs σ,h⟩
  | ⟨.assumption Γ hs i,h⟩ => ⟨.assumption Γ hs i,h⟩
  | ⟨.structural q,h⟩ => ⟨.structural q,h⟩
  | ⟨.conversion Γ hs a x y ks,h⟩ => ⟨.conversion Γ hs a x y ks,h⟩

def translate : Translation (reader T) (reader (reread T policy valid)) where
  transfer := ticket T policy valid
  clause := by
    rintro q ⟨i,h⟩
    cases i <;> simp only [reader,ticket] <;> split <;> split <;> first
      | rfl
      | rename_i f g; exact (g f).elim
      | rename_i f g; exact (f g).elim
  tests := rfl
  questions := rfl

def lift := withPaths observe (withConversion observe (translate T policy valid))

def recordAt (log : Record T) : Record (reread T policy valid) :=
  log.map (lift T policy valid).move

theorem same_check (q : Query T) (log : Record T) :
    check (reread T policy valid) q (recordAt T policy valid log) = check T q log := by
  unfold check PathPremises.replay source recordAt
  have replayed := (lift T policy valid).run #[] (fun _ _ => 1) log ⟨.call q,[]⟩
  erw [replayed]
  generalize ReturnReplay.replay (PathPremises.reader observe (source T))
      #[] (fun _ _ => 1) log ⟨.call q,[]⟩ = result
  rcases result with _ | ⟨⟨focus,stack⟩,cost⟩
  · rfl
  · cases focus with
    | returned v => cases v; cases stack <;> rfl
    | _ => rfl

theorem same_result (q : Query T) (h : Receipts (T.declarations ++ q.requirements))
    (log : Record T) :
    accept (reread T policy valid) q h (recordAt T policy valid log) = accept T q h log := by
  exact congrArg (Bool.and (replay T.entry _ h)) (same_check T policy valid q log)

end Advice

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Advice.same_result
