module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresDeclOwner
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedLegacy

/-!
# A conversion claim is weaker than introduction of a marked body

The temporary signature contains a definition with an undeclared name
in a discarded argument. The conversion claim alone has a tier-0 proof
using delta. The declaration owner rejects it and still admits the
example whose type conversion needs a peer's value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.MarkedControls

open Mettapedia.Logic.TierZero.LogicalFramework (Frame)
open Mettapedia.Languages.Lean.Spec
open Revision.MarkedCounterexample (policy owner missing row dead sortOne permissions pair)
open Revision.Marked (direct)
open Revision.Marked.Legacy (installed discarded_impossible peer_alias)
open LeanExt.Owner
open _root_.Lean (DefinitionSafety Name)

variable (ext : Bool) (pg : ProjGuardPolicy) (s : DefinitionSafety) (fr : Frame)

theorem separator :
    Accepted ext pg (installed s dead) (fun _ => False) fr ⟨0,s,[],dead,dead,sortOne⟩ ∧
    ¬ BodyClaims ext pg (installed s dead) (fun _ => False) fr 0 s [row dead] ∧
    ¬ OwnerStep ext pg policy fr (Env.empty,fun _ => False)
        (installed s dead,fun _ => False) := by
  have domain : ∀ d ∈ [row dead], TypedDefEq ext pg Env.empty (fun _ => False)
      0 s [] d.type d.type (.sort d.level) :=
    List.forall_mem_singleton.mpr (.sortDF (by decide) (by decide) rfl)
  have closed := mutualEnv_closed envClosed_empty domain
    (List.forall_mem_singleton.mpr (by decide))
  refine ⟨(accepted_iff closed _).mpr ?_,?_,?_⟩
  · have read : (installed s dead).lookup owner = some (.defnInfo owner 0 sortOne dead s) :=
      Env.lookup_foldl_extend_of_mem (by simp) List.mem_cons_self
    have equation : TypedDefEq ext pg (installed s dead) (fun _ => False) 0 s []
        (.const owner []) dead sortOne :=
      .delta read (permissions s dead) rfl (by decide : sortOne.LevelWF 0)
        (by decide : dead.LevelWF 0) (by simp) rfl
    exact .trans (.symm equation) equation
  · intro introduced
    have proof := (bodyClaims_iff closed).mp introduced (row dead) List.mem_cons_self
    have available := Source.Permission.bound_iff.mp (direct proof) missing List.mem_cons_self
    obtain ⟨_,hit,_⟩ := Source.Permission.lookup_iff.mp available
    have diff : missing ≠ owner := by
      intro eq
      have := nameEqB_iff.mpr eq
      contradiction
    change (installed s dead).lookup missing = _ at hit
    simp [installed,mutualInfos,row,Env.extend,ConstInfo.name,diff,Env.empty] at hit
  · exact fun step => discarded_impossible ext pg s
      ((OwnerStep.iff_typedDeclStep envClosed_empty _).mp step)

theorem transparent_peer (marked : s ≠ .safe) :
    let ds : List (Name × Expr × Expr) := pair.map fun d => (d.name,d.type,d.value)
    OwnerStep ext pg policy fr (Env.empty,fun _ => False)
      ((Check.mutualRecords 0 s ds).foldl Env.extend Env.empty,fun _ => False) :=
  (OwnerStep.iff_typedDeclStep envClosed_empty _).mpr (peer_alias ext pg s marked)

end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.MarkedControls
