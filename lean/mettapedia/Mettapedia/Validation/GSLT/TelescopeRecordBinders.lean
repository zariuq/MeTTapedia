module

public import Mettapedia.Validation.GSLT.TelescopeRecordTerms

/-!
# Representing an authored binder block in a movement record

The checked type uses one product per local parameter. The surface
records distinguish ordinary binders from an explicitly grouped
application. Use the actual binder widths at this endpoint, retaining
the member positions in the term. A common domain with a result
independent of the entire group is required to print a variadic arrow.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TelescopeRecord

open Lean (Json toJson)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments Motion.Binders
open FamilyRecord (array tag)
open LbnfDecode (Decode)

def block (next : {n : ℕ} → Scope → Term n → Decode Json) :
    ℕ → {n : ℕ} → Scope → Term n → Decode Json
  | 0,_,s,t => next s t
  | k+1,_,s,.lam b => return tag "lam" [← block next k (.bound :: s) b]
  | _+1,_,_,_ => throw "block is wider than its checked body"

variable (symbols : Symbols)

def valueAt : List Layer → {n : ℕ} → Scope → Term n → Decode Json
  | [],_,s,t => term symbols s t
  | .single :: ps,_,s,t => block (valueAt ps) 1 s t
  | .group k :: ps,_,s,t => do
    if k == 0 then throw "an empty group binds no names"
    return tag "bind" [toJson k,← block (valueAt ps) k s t]

def sortAt : List Layer → {n : ℕ} → Scope → Term n → Decode Json
  | [],_,s,t => sort symbols s t
  | .single :: ps,_,s,.pi a b => do
    let dependent := !Motion.absent 0 b
    let rest ← sortAt ps ((if dependent then .bound else .unused) :: s) b
    return tag (if dependent then "pi" else "arrow") [← sort symbols s a,rest]
  | .group k :: ps,_,s,.pi a b => do
    let some result := peel k a (.pi a b)
      | throw "the members need one domain and a result independent of the block"
    return tag "arrow" [tag "multiple" [← sort symbols s a],← sortAt ps s result]
  | _ :: _,_,_,_ => throw "binder at a non-product type"

def paired {n : ℕ} (s : Scope) (p : Pattern) (x : Motion.Endpoint n) : Decode (Json × Json) := do
  let ps := layers p
  return (← sortAt symbols ps s x.type,← valueAt symbols ps s x.value)

theorem block_type {n : ℕ} (k : ℕ) (ps : List Layer) (s : Scope) (a : Term n)
    (b : Term (n+1)) (v : Json)
    (ok : sortAt symbols (.group k :: ps) s (.pi a b) = .ok v) :
    ∃ c, repeatDomain k a c = .pi a b := by
  cases h : peel k a (.pi a b) with
  | some c => exact ⟨c,(peel_iff ..).mp h⟩
  | none => simp [sortAt,h] at ok

end Mettapedia.Validation.GSLT.TelescopeRecord
