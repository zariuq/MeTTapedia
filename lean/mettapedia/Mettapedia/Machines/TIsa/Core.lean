module

public import Mettapedia.Machines.TIsa.RuleCompiler
public import Mettapedia.Machines.TIsa.TheoryData
public import Mettapedia.Machines.TIsa.Hosted
public import Mettapedia.Machines.TIsa.Control
public import Mettapedia.Machines.TIsa.Bytes
public import Mettapedia.Machines.TIsa.Widths
public import Mettapedia.Machines.TIsa.Address
public import Mettapedia.Machines.TIsa.Registers
public import Mettapedia.Machines.TIsa.Layout
public import Mettapedia.Machines.TIsa.Memory
public import Mettapedia.Machines.TIsa.RegisterProfile
public import Mettapedia.Machines.TIsa.Typing
public import Mettapedia.Machines.TIsa.SourceSyntax
public import Mettapedia.Machines.TIsa.ScalarInstructions
public import Mettapedia.Machines.TIsa.MemoryInstructions
public import Mettapedia.Machines.TIsa.Loop
public import Mettapedia.Machines.TIsa.Outcome
public import Mettapedia.Machines.TIsa.Fuel
public import Mettapedia.Machines.TIsa.Funding
public import Mettapedia.Machines.TIsa.FundingTrace
public import Mettapedia.Machines.TIsa.RelativeBranch
public import Mettapedia.Machines.TIsa.Continuation
public import Mettapedia.Machines.TIsa.RegisterBlock
public import Mettapedia.Machines.TIsa.Admission
public import Mettapedia.Machines.TIsa.Framing

/-!
# Transform-native machine profile

Operational state and firing are the existing resource calculus. The extra
interface consists of scalar words, finite machine-cell recipes, byte ranges,
and native representation obligations. External manifest transport is separate.
-/

@[expose] public section
