module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Algorithms.Compression.ValueArguments
public import Mettapedia.Algorithms.Compression.TemplateExport
public import Mettapedia.Algorithms.Compression.LocalFrames

/-! Logical dependencies of the helper-port compiler and argument-sharing
laws. Source-reader, primitive-head admission, LC1 byte correspondence and
emitted-library execution are qualified separately through the native gate. -/

@[expose] public section

open Mettapedia.Algorithms.Compression

#audit_standard_axioms [
  Mettapedia.Algorithms.Compression.LocalFrames,
  Mettapedia.Algorithms.Compression.TemplateExport,
  Mettapedia.Algorithms.Compression.ValueArguments]
