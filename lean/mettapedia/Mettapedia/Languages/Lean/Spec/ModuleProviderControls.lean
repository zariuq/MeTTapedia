module

public import Mettapedia.Languages.Lean.Spec.ModuleProvider
public import Mettapedia.Languages.Lean.Spec.LevelControls

/-!
# Two checked implementations of the same interface

The declarations have the same name, type, safety and universe arity.
Both are admitted over the empty theory with no axioms. The owner
distinguishes them by computation. A reader of the statement alone
does not. A search that bypasses an earlier empty slot can change
which of these definitions the caller gets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Provider.Controls

open _root_.Lean (Name)
open Mettapedia.Machines ReadOnlyQuery PreparedQuery

def universeOne := Expr.sort (.succ .zero)
def proposition := Expr.sort .zero
def arrow := Expr.forallE proposition proposition

def provider (body : Expr) : Env :=
  Env.empty.extend (.defnInfo `Carrier 0 universeOne body .safe)

theorem first (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False)
        (provider proposition, fun _ => False) :=
  .addDef `Carrier 0 universeOne proposition .safe (.succ (.succ .zero)) rfl
    (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName])
    (fun h => nomatch h) (fun h => nomatch h) (by decide) (by decide)
    (.sortDF (by decide) (by decide) (by decide))
    (.sortDF trivial trivial rfl)

theorem second (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False)
        (provider arrow, fun _ => False) :=
  .addDef `Carrier 0 universeOne arrow .safe (.succ (.succ .zero)) rfl
    (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName])
    (fun h => nomatch h) (fun h => nomatch h) (by decide) (by decide)
    (.sortDF (by decide) (by decide) (by decide))
    (.defeqDF (.sortDF (by decide) (by decide) (level_imax_one (.succ .zero)))
      (.forallEDF (.sortDF trivial trivial rfl) (.sortDF trivial trivial rfl)))

theorem record (body : Expr) : (provider body).lookup `Carrier =
    some (.defnInfo `Carrier 0 universeOne body .safe) :=
  Env.lookup_extend_self _ _

theorem same_type (body : Expr) :
    Check.constJ (provider body) 0 .safe `Carrier [] [] = some universeOne := by
  unfold Check.constJ
  rw [record]
  rfl

theorem bodies_matter (r : Revision) :
    r.unfoldAt (provider proposition) 0 .safe `Carrier [] ≠
      r.unfoldAt (provider arrow) 0 .safe `Carrier [] := by
  cases r <;> unfold Revision.unfoldAt Revision.visible Check.deltaJ
  · rw [record, record]
    decide
  · rw [Env.lookup_hideProofs (record _), Env.lookup_hideProofs (record _)]
    decide

def installed (first second : List Env) (k : Bool) := if k then second else first

theorem earlier_miss_matters (r : Revision) :
    let before := installed [] [provider arrow]
    let after := installed [provider proposition] [provider arrow]
    let path := [false, false, true]
    observe r `Carrier .statement (select none path before) =
        observe r `Carrier .statement (select none path after) ∧
    observe r `Carrier .body (select none path before) ≠
        observe r `Carrier .body (select none path after) := by
  intro before after path
  have b : select none path before = some (provider arrow) := by
    simp [select, before, path, installed]
  have c : select none path after = some (provider proposition) := by
    simp [select, after, path, installed]
  rw [b, c]
  simp only [observe, Option.bind_some, record, read, Option.map_some]
  refine ⟨?_, ?_⟩
  · simp [header, statement, ConstInfo.isPartial, ConstInfo.isUnsafe, ConstInfo.type,
      ConstInfo.name, ConstInfo.uvars]
  · intro eq
    cases Option.some.inj eq

theorem repeated_path (r : Revision) :
    probes (installed [] [provider arrow])
      (ask r `Carrier .body none [false,false,true]) = [false,true] := by
  simp [ask, FirstObservation.scan, probes, run, installed]

theorem missing_is_final (r : Revision) :
    (run (installed [Env.empty] [provider arrow])
      (ask r `Carrier .body none [false,true])).answer = none := by
  rw [correct]
  simp [select, installed, observe, Env.empty]

theorem retained {K : Type} (r : Revision) (path : List K) (s : K → List Env)
    [DecidableEq K] :
    let e := provider proposition
    let obs := run s (ask r `Carrier .body (some e) path)
    obs.reads = [] ∧ obs.answer = some (.defnInfo `Carrier 0 universeOne proposition .safe) := by
  intro e obs
  refine ⟨?_, ?_⟩
  · simp [obs, ask, run]
  · change (run s _).answer = _
    rw [correct]
    change observe r `Carrier .body (some (provider proposition)) = _
    simp only [observe, Option.bind_some, record, read, Option.map_some, Publication.exposed]

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Provider.Controls
