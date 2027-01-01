module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionReplay
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedVisibility

/-!
# Circular typing from the delta rule at a marked block

After a definition is present, its value can be related to its name
by delta. An equation for the value with itself can therefore be derived
without inspecting any of its subterms. This is a useful consequence of
publication and an inadequate test of the value supplied for publication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.MarkedCounterexample

open _root_.Lean (DefinitionSafety Name)
open Lean4Lean (VLevel)

variable {s : DefinitionSafety} {U : Nat} {t : Theory} {n : Name} {A v : Expr}

/-- Even an arbitrary level-scoped expression passes a reflexive
conversion test in a signature that already offers its own equation. -/
theorem circular (present : t.visible.lookup n = some (.defnInfo n U A v s))
    (ok : constAllowed s (.defnInfo n U A v s)) (a : A.LevelWF U) (b : v.LevelWF U) :
    Derives t U s [] v v A := by
  have unfold : Derives t U s [] (.const n (VLevel.params U)) (v.instL (VLevel.params U))
      (A.instL (VLevel.params U)) :=
    .delta present ok rfl a b (fun _ m => VLevel.params_wf m) VLevel.params_length
  rw [b.instL_params,a.instL_params] at unfold
  exact .trans (.symm unfold) unfold

def policy : AxiomPolicy := {allowPartial := true,allowUnsafe := true}
def owner : Name := `Marked
def missing : Name := `NotDeclared
def sortOne : Expr := .sort (.succ .zero)
def row (x : Expr) : MutualDef := ⟨owner,sortOne,x,.succ (.succ .zero)⟩
def absent := Expr.const missing []
def trial (s : DefinitionSafety) (x : Expr) := Theory.empty.append (mutualInfos 0 s [row x])

theorem lookup (s : DefinitionSafety) (x : Expr) :
    (trial s x).visible.lookup owner = some (.defnInfo owner 0 sortOne x s) := by
  have hit : (trial s x).env.lookup owner = some (.defnInfo owner 0 sortOne x s) :=
    Env.lookup_foldl_extend_of_mem (E := Env.empty) (added := mutualInfos 0 s [row x])
      (by simp [mutualInfos]) List.mem_cons_self
  exact Env.lookup_hideProofs hit

theorem permissions (s : DefinitionSafety) (x : Expr) :
    constAllowed s (.defnInfo owner 0 sortOne x s) := by
  cases s <;> simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]

theorem blocked (s : DefinitionSafety) (marked : s ≠ .safe) (x : Expr) :
    ¬ constAllowed .safe (.defnInfo owner 0 sortOne x s) := by
  cases s <;> simp_all [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]

theorem unknown (s : DefinitionSafety) (x : Expr) :
    (trial s x).visible.lookup missing = none := by
  change ((Env.empty.extend (.defnInfo owner 0 sortOne x s)).lookup missing).map
    ConstInfo.hideProof = none
  have diff : missing ≠ owner := by
    intro same
    have := nameEqB_iff.mpr same
    contradiction
  simp [Env.extend,ConstInfo.name,diff,Env.empty]

theorem unchecked (s : DefinitionSafety) (x : Expr) (levels : x.LevelWF 0) :
    Derives (trial s x) 0 s [] x x sortOne :=
  circular (lookup s x) (permissions s x) (by decide : sortOne.LevelWF 0) levels

theorem excluded {s : DefinitionSafety} {x : Expr} (hit : missing ∈ Source.Permission.names x) :
    ¬ Mutual policy Theory.empty 0 s [row x] := by
  intro group
  have written := group.bodies (row x) List.mem_cons_self
  obtain ⟨_,read,_⟩ := written.constant hit
  change (trial s x).visible.lookup missing = _ at read
  rw [unknown] at read
  cases read

theorem missing_body (s : DefinitionSafety) :
    Derives (trial s absent) 0 s [] absent absent sortOne ∧
    ¬ Mutual policy Theory.empty 0 s [row absent] :=
  ⟨unchecked s absent (by decide),excluded List.mem_cons_self⟩

def dead := Expr.app (.lam sortOne (.sort .zero)) absent

theorem discarded (s : DefinitionSafety) :
    Check.betaN (.lam sortOne (.sort .zero)) [absent] = .sort .zero ∧
    Derives (trial s dead) 0 s [] dead dead sortOne ∧
    ¬ Mutual policy Theory.empty 0 s [row dead] :=
  ⟨rfl,unchecked s dead (by decide),excluded List.mem_cons_self⟩

theorem wrong_sort (s : DefinitionSafety) :
    Derives (trial s sortOne) 0 s [] sortOne sortOne sortOne :=
  unchecked s sortOne (by decide)

theorem searches :
    Core.simultaneous policy Theory.empty [] 10 0 .partial [row absent] = false ∧
    Core.simultaneous policy Theory.empty [] 10 0 .unsafe [row sortOne] = false ∧
    Core.simultaneous policy Theory.empty [] 10 0 .partial [row (.const owner [])] = true :=
  by decide +kernel

/-- The first member supplies a type alias. The second uses it as
the domain and codomain of an identity function applied to Prop.
Converting the argument and the result both require the alias value. -/
def aliasName : Name := `Alias
def aliasTerm := Expr.const aliasName []
def aliasDef : MutualDef :=
  ⟨aliasName,.sort (.succ (.succ .zero)),sortOne,.succ (.succ (.succ .zero))⟩
def consumer := Expr.app (.lam aliasTerm (.bvar 0)) (.sort .zero)
def pair := [aliasDef,row consumer]

set_option maxHeartbeats 1500000 in
theorem peers :
    Core.simultaneous policy Theory.empty [] 24 0 .partial pair = true ∧
    Core.simultaneous policy Theory.empty [] 24 0 .unsafe pair = true ∧
    Check.check false Theory.empty.guard
      (Check.extendN Env.empty (.opaqueInfo aliasName 0 aliasDef.type sortOne false))
      [] [] 0 .partial 24 [] consumer consumer sortOne = false := by decide +kernel

theorem uses_peer :
    Mutual policy Theory.empty 0 .partial pair ∧ Mutual policy Theory.empty 0 .unsafe pair :=
  ⟨Core.simultaneous_sound (eqL := []) (fun _ m => nomatch m) peers.1,
   Core.simultaneous_sound (eqL := []) (fun _ m => nomatch m) peers.2.1⟩

end Mettapedia.Languages.Lean.Spec.Revision.MarkedCounterexample
