module

public import Mettapedia.Languages.MeTTa.SuiteBase.ExecutionContractSchema
public import Mettapedia.Languages.MeTTa.SuiteBase.ExecutionContractCore
public import Mettapedia.Languages.MeTTa.SuiteBase.ExecutionContractArtifact

/-!
# MeTTa Execution Contract

Public compatibility facade for the shared MeTTa execution-contract interface.
Internal definitions live in `SuiteBase` modules; this path remains stable for
existing Lean and Rust-adjacent consumers.
-/

@[expose] public section
