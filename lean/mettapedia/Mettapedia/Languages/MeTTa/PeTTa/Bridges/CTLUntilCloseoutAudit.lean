module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedAtomicCallOperands
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedQueryControls
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedClosedEquationSource
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedEquationReturn
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedLetSource
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedAtomicPrimitive
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CountedSourceEntry
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.GuardedCountReturnFrame
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilCleanup
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilCountedCleanup
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilCountedCleanupControls
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilNamedCleanup
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilRoundSyntax
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilRoundData
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilNamedRound
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSeedSource
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSeedViews
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilNamedSeed
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopSource
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopBranch
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilNamedLoop
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilDriverControls
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilDriverNegative
public import Mettapedia.Machines.CTLUntilFiniteSupport
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopFrames
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopStore
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilAuthoredProgram
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopRound
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopDrop
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSourceIteration
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSourceRecursion
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSourceDriver
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSourceResult
public import Mettapedia.Logic.KernelFoundationManifest

/-! Joined foundation inventory for the bounded EU source close-out.

This audit includes the composed authored source-to-result theorem and its
initial-state and resource conditions. The full loop composition is proved
from actual source phases, not supplied as a law or a successful-run premise.
-/


@[expose] public section

set_option autoImplicit false

#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedAtomicCallOperands
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedQueryControls
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedClosedEquationSource
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedEquationReturn
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedLetSource
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedAtomicPrimitive
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CountedSourceEntry
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.GuardedCountReturnFrame
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilCleanup
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilCountedCleanup
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilCountedCleanupControls
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilNamedCleanup
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilRoundSyntax
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilRoundData
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilNamedRound
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSeedSource
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSeedViews
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilNamedSeed
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopSource
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopBranch
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilNamedLoop
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilDriverControls
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilDriverNegative
#foundation_manifest_module Mettapedia.Machines.CTLUntilFiniteSupport
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopFrames
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopStore
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilAuthoredProgram
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopRound
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilLoopDrop
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSourceIteration
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSourceRecursion
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSourceDriver
#foundation_manifest_module Mettapedia.Languages.MeTTa.PeTTa.Bridges.CTLUntilSourceResult

