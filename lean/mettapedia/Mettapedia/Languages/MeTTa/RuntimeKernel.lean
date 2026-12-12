module

public import Mettapedia.Languages.MeTTa.SuiteBase.RuntimeKernelClassified
public import Mettapedia.Languages.MeTTa.SuiteBase.RuntimeKernelPackage

/-!
# Runtime-Kernel Package: Effect-Class Bridge

Public compatibility facade for the MeTTa runtime-boundary package.
Internal definitions live in `SuiteBase` modules while this import path stays
stable for existing semantic and contract code.
-/

@[expose] public section
