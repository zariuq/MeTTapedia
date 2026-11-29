import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.Algorithms.Compression.ValueArguments
import Mettapedia.Algorithms.Compression.TemplateExport
import Mettapedia.Algorithms.Compression.LocalFrames

/-! Logical dependencies of the helper-port compiler and argument-sharing
laws. Source-reader, primitive-head admission, LC1 byte correspondence and
emitted-library execution are qualified separately through the native gate. -/

open Mettapedia.Algorithms.Compression

#audit_standard_axioms [
  Mettapedia.Algorithms.Compression.LocalFrames,
  Mettapedia.Algorithms.Compression.TemplateExport,
  Mettapedia.Algorithms.Compression.ValueArguments]
