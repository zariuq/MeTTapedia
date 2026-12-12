module

public import Mettapedia.Languages.MeTTa.Experimental.TwoSortPiSigmaId.Adapters.PatternBridge

/-!
# PatternBridgeSubst (Workbench)

This module is intentionally lightweight and non-imported.
It hosts bridge-oriented aliases and local scaffolding while the main
substitution transport theorem is developed directly in `PatternBridge.lean`.
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.Experimental.TwoSortPiSigmaId.Adapters.PatternBridge

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Syntax
open Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Context
open Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Renaming
open Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Substitution
open Mettapedia.OSLF.MeTTaIL.Substitution

/-- Workbench alias of the generic renaming bridge. -/
theorem quoteTmWith_rename_workbench
    (ν : Nat → String) {n m : Nat} (k : Nat)
    (ρdst : QuoteEnv m) (ρ : Ren n m) (t : ScopedTerm n) :
    quoteTmWith ν k ρdst (rename ρ t) =
      quoteTmWith ν k (fun i => ρdst (ρ i)) t :=
  quoteTmWith_rename ν k ρdst ρ t

/-- Workbench alias for weakening through an `envCons` quote environment. -/
theorem quoteTmWith_rename_wk_envCons_workbench
    (ν : Nat → String) (k : Nat) (x : String) (ρ : QuoteEnv n) (t : ScopedTerm n) :
    quoteTmWith ν k (envCons x ρ) (rename wk t) =
      quoteTmWith ν k ρ t :=
  quoteTmWith_rename_wk_envCons ν k x ρ t

end Mettapedia.Languages.MeTTa.Experimental.TwoSortPiSigmaId.Adapters.PatternBridge
