module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedHeaderControls
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Bound indices under a provider header

The function field of the inner declaration must instantiate its
own argument. Resolving a written binder keeps its name and binds
the corresponding occurrences. A consistent change of hint leaves
the dependent call unchanged. A stale free name and a de Bruijn
reference past the binder both fail at the provider boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.FixedHeader

open DependentJudgments.Headers
open DependentJudgments (Term Call)
open Mettapedia.OSLF.MeTTaIL Syntax

def zero := Pattern.apply "Zero" []
def next := Pattern.apply "Succ" [zero]

def named (binder use : String) : Pattern :=
  .lambda (some binder) (.apply "Tag" [.fvar use])

def resolved (binder use : String) := CoreReduction.bindNames [] (named binder use)

def localField (hint : String) := Pattern.lambda (some hint) (.apply "Tag" [.bvar 0])
def outside := Pattern.lambda (some "j") (.apply "Tag" [.bvar 1])

def inner (x : Term 0) : Call (Rows.domain true) 0 :=
  ⟨⟨0,by decide⟩,Fin.cases (.lam (Rows.tag (.var 0))) (Fin.cases x Fin.elim0)⟩

def parse (x field : Pattern) : Option (Call (Rows.domain true) 0) := do
  guard ([x,field].all (·.isGroundAt 0))
  DependentJudgments.readCall Rows.entry (Rows.domain true) (fun _ => none)
    ⟨"mark",[x,field]⟩

theorem provider {m : Paths.Mode} (x field : Pattern) (p : Record m) (i : Nat) :
    TypedRows.parse (Rows.lang (Rows.domain true)) 0 ((⟨"mark",[x,field]⟩,p),i) = parse x field :=
  rfl

theorem under (hint : String) : resolved hint hint = localField hint := by
  simp [resolved,named,CoreReduction.bindNames,List.findIdx?_cons,localField]

theorem stale {binder use : String} (different : use ≠ binder) :
    resolved binder use = named binder use := by
  simp [resolved,named,CoreReduction.bindNames,List.findIdx?_cons,Ne.symm different]

theorem unresolved (x : Pattern) {binder use : String} (different : use ≠ binder) :
    parse x (resolved binder use) = none := by
  rw [stale different]
  simp [parse,named,Pattern.isGroundAt,Pattern.isGroundListAt,guard]

theorem escaping (x : Pattern) : parse x outside = none := by
  simp [parse,outside,Pattern.isGroundAt,Pattern.isGroundListAt,guard]

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem local_zero : parse zero (localField "i") = some (inner Rows.zero) := by
  have observed : (parse zero (localField "i")).map DependentJudgments.Call.key =
      some (DependentJudgments.Call.key (inner Rows.zero)) := by kernel_reflexivity
  obtain ⟨x,seen,eq⟩ := Option.map_eq_some_iff.mp observed
  rw [DependentJudgments.Call.key_injective eq] at seen
  exact seen

theorem local_next : parse next (localField "j") = some (inner (Rows.succ Rows.zero)) := by
  have observed : (parse next (localField "j")).map DependentJudgments.Call.key =
      some (DependentJudgments.Call.key (inner (Rows.succ Rows.zero))) := by kernel_reflexivity
  obtain ⟨x,seen,eq⟩ := Option.map_eq_some_iff.mp observed
  rw [DependentJudgments.Call.key_injective eq] at seen
  exact seen

theorem alpha (hint : String) :
    parse zero (resolved hint hint) = some (inner Rows.zero) := by
  rw [under]
  exact local_zero

theorem renamed :
    resolved "i" "i" ≠ resolved "j" "j" ∧
    parse zero (resolved "i" "i") = parse zero (resolved "j" "j") ∧
    parse zero (resolved "j" "i") = none ∧ parse zero outside = none := by
  refine ⟨by decide +kernel,(alpha "i").trans (alpha "j").symm,?_,?_⟩ <;> kernel_reflexivity

theorem checked_fields :
    TypedRows.AtHeader Rows.entry .nil Rows.innerKey (inner Rows.zero) ∧
    TypedRows.AtHeader Rows.entry .nil Rows.innerKey (inner (Rows.succ Rows.zero)) := by
  constructor <;> refine ⟨rfl,rfl,Rows.good ?_⟩ <;> kernel_reflexivity

theorem separation :
    TypedRows.mismatch Rows.innerKey [inner Rows.zero,inner (Rows.succ Rows.zero)] = none ∧
    TypedRows.mismatch (Rows.outerKey Rows.zero) [inner Rows.zero] = some 0 ∧
    empty (Rows.advance true) (inner Rows.zero).index Rows.innerKey.2 = none ∧
    DependentJudgments.Headers.key ((Rows.advance true).call (inner Rows.zero)) ≠
      DependentJudgments.Headers.key ((Rows.advance true).call (inner (Rows.succ Rows.zero))) := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  exact ⟨Rows.scope_headers.2.1,by decide +kernel⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.FixedHeader
