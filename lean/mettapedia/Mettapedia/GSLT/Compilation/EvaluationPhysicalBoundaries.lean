module

public import Mettapedia.GSLT.Compilation.EvaluationLayoutRegisters
public import Mettapedia.GSLT.Compilation.EvaluationBindingProfile

/-! # Reading binder-preserving transfers and publication from emitted rules -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep

def binderRegisters : Pattern → Option (String × String)
  | .apply _ [.apply _ [.lambda none (.fvar x)],.fvar k] => some (x,k)
  | _ => none

def readsBinderTransfer (src dst head : String) (r : RewriteRule) :=
  (binderRegisters r.left).any fun (x,k) =>
    k != x && (operationalRow r == binderTransfer r.name src dst head x k)

def binderMoves (l : LanguageDef) (src dst head : String) :=
  ((ControlShape.first src head).select? l).any (readsBinderTransfer src dst head)

theorem binder_step_iff {l : LanguageDef} {src dst head : String} (ok : binderMoves l src dst head = true)
    (env : Engine.RelationEnv) (body k out : Pattern) :
    Step env l (.apply src [.apply head [.lambda none body],k]) out ↔ out = .apply dst [.apply head [.lambda none body],k] := by
  cases h : (ControlShape.first src head).select? l with
  | none => simp [binderMoves,h] at ok
  | some r =>
    cases get : binderRegisters r.left with
    | none => simp [binderMoves,readsBinderTransfer,h,get] at ok
    | some names =>
      obtain ⟨x,outer⟩ := names
      obtain ⟨apart,eq⟩ := (by simpa [binderMoves,readsBinderTransfer,h,get,Bool.and_eq_true] using ok :
        outer ≠ x ∧ operationalRow r = binderTransfer r.name src dst head x outer)
      change {r with typeContext := []} = _ at eq
      refine ((ControlShape.first src head).step_iff h env [.lambda none body] k out).trans ?_
      rw [←fires_ignores_context r,eq]
      exact binderTransfer_fires _ _ _ _ _ _ apart body k out

def haltRegister : Pattern → Option String
  | .apply _ [.fvar x,_] => some x
  | _ => none

def publishes (n : Layout) (l : LanguageDef) (sort : String) :=
  ((ControlShape.second (n.ret sort) (n.halt sort)).select? l).any fun r =>
    (haltRegister r.left).any fun x => operationalRow r == haltTransfer n sort r.name x []

theorem publish_step_iff {n : Layout} {l : LanguageDef} {sort : String} (ok : publishes n l sort = true)
    (env : Engine.RelationEnv) (v out : Pattern) :
    Step env l (.apply (n.ret sort) [v,.apply (n.halt sort) []]) out ↔ out = value n sort v := by
  cases h : (ControlShape.second (n.ret sort) (n.halt sort)).select? l with
  | none => simp [publishes,h] at ok
  | some r =>
    cases get : haltRegister r.left with
    | none => simp [publishes,h,get] at ok
    | some x =>
      have eq : {r with typeContext := []} = haltTransfer n sort r.name x [] := by simpa [publishes,operationalRow,h,get] using ok
      refine ((ControlShape.second (n.ret sort) (n.halt sort)).step_iff h env [] v out).trans ?_
      rw [←fires_ignores_context r,eq]
      exact halt_transfer_fires _ _ _ _ _ _ _

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
