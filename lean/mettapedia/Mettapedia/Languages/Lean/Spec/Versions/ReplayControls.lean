module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionReplay
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionK
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls
public import Mettapedia.Languages.Lean.Spec.Versions.OpacityControls

/-!
# Checked histories and deliberately mismatched declarations

The positive sequence builds equality, quotients, the authorized
quotient axiom, a recursive Nat and a definition whose body computes
with that recursor. The negative sequences change just one dependency,
record, axiom statement, proof or safety choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.ReplayControls

open Core Layout Controls HistoryControls CheckControls OpacityControls

def test (events : List Event) : Bool :=
  replay AxiomPolicy.standard 60 Theory.empty [] events

def quotEvents : List Event :=
  [.family eqNew,.quotient,.constant (.axiomInfo quotSoundName 1 (soundType .v438) false)]

def basis : List Event :=
  quotEvents ++ [.family largeNat,.constant (.defnInfo `one 0 tNat (recApp (tS tZ)) .safe),
    .constant (.opaqueInfo `unseen 0 tNat (.const `one []) false),.constant asserted]

set_option maxHeartbeats 2500000 in
theorem accepted : test basis = true := by decide +kernel

theorem checked_history : History AxiomPolicy.standard (result Theory.empty basis) :=
  (from_empty accepted).1

theorem exact_rules : Complete (result Theory.empty basis) (rulesAfter [] basis) :=
  (from_empty accepted).2

theorem computes :
    Derives (result Theory.empty basis) 0 .safe [] (.const `one []) (tS tZ) tNat := by
  apply Core.typed exact_rules.laws (fuel := 60)
  decide +kernel

theorem hidden : Check.deltaJ (result Theory.empty basis).visible 0 .safe `propIdentity [] = none ∧
    Check.deltaJ (result Theory.empty basis).visible 0 .safe `unseen [] = none := by
  constructor <;> rfl

set_option maxHeartbeats 2500000 in
theorem refused_changes :
    test [.quotient] = false ∧ test [.family eqNew,.quotient,.quotient] = false ∧
    test [.family eqNew,.quotient,
      .constant (.axiomInfo quotSoundName 1 (soundType .v436) false)] = false ∧
    test [.family eqNew,.family eqNew] = false ∧
    test [.family accOld] = false ∧
    test [.constant (.thmInfo `propIdentity 0 statement (.sort .zero))] = false ∧
    test [.constant (.axiomInfo `injected 0 statement false)] = false ∧
    test [.constant natInductInfo] = false ∧
    test [.constant (.defnInfo `bad 0 tNat tZ .safe)] = false := by decide +kernel

/-- Two mutually dependent unsafe definitions are scoped and typed
under the explicit policy. A safe declaration cannot cite either. -/
def selfPair : Event :=
  .simultaneous 0 .unsafe [
    ⟨`first,.sort (.succ .zero),.const `second [],.succ (.succ .zero)⟩,
    ⟨`second,.sort (.succ .zero),.const `first [],.succ (.succ .zero)⟩]

def unsafePolicy := { AxiomPolicy.standard with allowUnsafe := true }

theorem unsafe_choices :
    test [selfPair] = false ∧
    replay unsafePolicy 60 Theory.empty [] [selfPair] = true ∧
    replay unsafePolicy 60 Theory.empty [] [selfPair,
      .constant (.defnInfo `bad 0 (.sort (.succ .zero)) (.const `first []) .safe)] = false := by
  decide +kernel

theorem mutual_history : History unsafePolicy (result Theory.empty [selfPair]) :=
  (from_empty unsafe_choices.2.1).1

open Lean4Lean

def eqType := Expr.sort (.succ .zero)
def eqTerm := Expr.sort .zero
def different := Expr.forallE eqTerm eqTerm
def eqUniverse : VLevel := .succ (.succ .zero)
def eqAt (e : Expr) := (Expr.const eqName [eqUniverse]).appN [eqType,eqTerm,e]
def witness := (Expr.const eqReflName [eqUniverse]).appN [eqType,eqTerm]

def possible (e : Expr) : Option Expr :=
  KRule.replace (result Theory.empty basis) [] 48 0 .safe [.cdecl (eqAt e)]
    eqName [eqUniverse] [eqType,eqTerm,e] (.bvar 0)

theorem index_check : possible eqTerm = some witness ∧ possible different = none := by
  decide +kernel

theorem k_replacement :
    Derives (result Theory.empty basis) 0 .safe [.cdecl (eqAt eqTerm)] (.bvar 0) witness
      (eqAt eqTerm) :=
  (KRule.sound (t := result Theory.empty basis) (laws := []) (fun _ m => nomatch m)
    index_check.1).2.2

def eqSmall : Request :=
  let f := { plain with k := true }
  ⟨eqDecl,false,some [f],data eqDecl false,
    [(Recursors.declared f).record eqDecl false 0]⟩

theorem no_computing_k :
    test [.family eqSmall] = true ∧
    (admitted eqSmall).allow Features.k eqName = true ∧
    KRule.offer (admitted eqSmall) eqName [eqUniverse] [eqType,eqTerm,eqTerm] = none := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.ReplayControls
