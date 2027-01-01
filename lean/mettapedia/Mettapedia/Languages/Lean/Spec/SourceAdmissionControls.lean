module

public import Mettapedia.Languages.Lean.Spec.SourceRevision

/-!
# Changing one field of a submitted declaration

Both members of a simultaneous block are visible to a body. The first
one uses the second. Elaboration can give the same number of universe
parameters to both members in different orders, which cannot be erased
to a single block header.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Controls

open _root_.Lean (Declaration DefinitionVal DefinitionSafety)
open Check

def policy : AxiomPolicy := {allowUnsafe := true, allowPartial := true}
def asked (fuel : Nat) (d : Declaration) :=
  submit false .semEqZero policy (envOf [] false) [] [] fuel d

def head : DefinitionVal :=
  { name := `start, levelParams := [], hints := .opaque, safety := .partial
    type := .sort (.succ .zero), value := .const `finish [], all := [`start,`finish] }
def tail : DefinitionVal :=
  { head with name := `finish, value := .sort .zero }

def block : Declaration := .mutualDefnDecl [head,tail]
def entry : Decl := .mutualDecl 0 .partial
  [(`start,.sort (.succ .zero),.const `finish []),(`finish,.sort (.succ .zero),.sort .zero)]

theorem pair_accepted : asked 24 block = .admitted entry := by rfl

theorem pair_typed :
    TypedDeclStep false .semEqZero policy (envOf [] false,fun _ => False)
      (entry.env (envOf [] false),fun _ => False) :=
  (sound (eqs := fun _ => False) (eqL := []) (ops := []) (fun _ no => nomatch no)
    (fun _ _ _ no => nomatch no) pair_accepted).2

theorem pair_pending : asked 0 block = .unresolved entry := by rfl

theorem pair_history :
    Revision.History policy (Revision.Theory.empty.append entry.infos) :=
  (revision_history (p := policy) (t := .empty) (eqL := []) (raw := block) (fuel := 24)
    Revision.History.empty (fun _ no => nomatch no) (by rfl) pair_accepted).1

theorem different_mode : asked 24 (.mutualDefnDecl [head,{ tail with safety := .unsafe }]) =
    .malformed := by rfl

theorem duplicate_member : asked 24 (.mutualDefnDecl [head,head]) = .malformed := by rfl

def named (a b : _root_.Lean.Name) : Declaration :=
  .mutualDefnDecl [{ head with levelParams := [`u,`v], value := .const `finish [.param `u,.param `v] },
    { tail with levelParams := [a,b] }]

theorem different_order : asked 24 (named `v `u) = .malformed := by rfl

theorem no_common_header (D : Decl) : ¬ Reading (named `v `u) D := by
  intro valid
  have excluded := (malformed_iff.mp different_order).2
  exact excluded ⟨_,valid⟩

theorem same_order : asked 24 (named `u `v) =
    .admitted (.mutualDecl 2 .partial
      [(`start,.sort (.succ .zero),.const `finish [.param 0,.param 1]),
       (`finish,.sort (.succ .zero),.sort .zero)]) := by
  have lt : Lean4Lean.VLevel.ofLevel [`u,`v] (.param `u) = some (.param 0) := by
    simp [Lean4Lean.VLevel.ofLevel]
  have rt : Lean4Lean.VLevel.ofLevel [`u,`v] (.param `v) = some (.param 1) := by
    simp [Lean4Lean.VLevel.ofLevel,List.idxOf_cons,beq_eq_nameEqB,
      show nameEqB `u `v = false from rfl]
  unfold asked submit named
  rw [readDeclaration,ite_eq_left (by rfl)]
  simp only [member,List.mapM_cons,read,lt,rt]
  rfl

theorem duplicate_level : asked 24 (.defnDecl { tail with levelParams := [`u,`u] }) =
    .malformed := by rfl

theorem open_local : asked 24 (.defnDecl { tail with value := .fvar ⟨`openLocal⟩ }) =
    .malformed := by rfl

theorem open_level : asked 24 (.defnDecl { tail with value := .sort (.param `u) }) =
    .malformed := by rfl

theorem recursive_unsafe :
    asked 24 (.defnDecl { tail with safety := .unsafe, value := .const `finish [] }) =
      .admitted (.defnDecl `finish 0 (.sort (.succ .zero)) (.const `finish []) .unsafe) := by rfl

theorem opaque_data :
    asked 24 (.opaqueDecl { name := `token, levelParams := [], isUnsafe := true
                            type := .sort (.succ .zero), value := .sort .zero }) =
      .admitted (.opaqueDecl `token 0 (.sort (.succ .zero)) (.sort .zero) true) := by rfl

theorem external_data :
    asked 24 (.axiomDecl { name := `externalData, levelParams := [], isUnsafe := true,
                           type := .sort (.succ .zero) }) =
      .admitted (.axiomDecl `externalData 0 (.sort (.succ .zero)) true) := by rfl

def identity : Declaration := .thmDecl {
  name := `identity
  levelParams := []
  type := .forallE `p (.sort .zero) (.forallE `a (.bvar 0) (.bvar 1) .default) .implicit
  value := .lam `A (.sort .zero) (.lam `x (.bvar 0) (.bvar 0) .default) .implicit }

theorem identity_checked :
    asked 24 identity = .admitted (.thmDecl `identity 0
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1)))
      (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))) := by rfl

theorem binder_value :
    read [] 0 (.letE `a (.sort (.succ .zero)) (.sort .zero) (.bvar 0) false) =
    some (.letE (.sort (.succ .zero)) (.sort .zero) (.bvar 0)) := by rfl

theorem binder_capture :
    read [] 0 (.letE `a (.sort (.succ .zero)) (.bvar 0) (.bvar 0) false) = none := by rfl

theorem separate_quotient : asked 24 .quotDecl = .separate := by rfl

end Mettapedia.Languages.Lean.Spec.Source.Controls
