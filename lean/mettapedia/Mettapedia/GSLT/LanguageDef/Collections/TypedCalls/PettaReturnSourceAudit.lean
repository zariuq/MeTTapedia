import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaReturnComponentsAudit
import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnRunControls
import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnAliasControls

/-! Kernel audit of the composed owned-source alias-return theorem.
Typed-frame embedding, native lowering and constructor recipes remain separate. -/

#audit_standard_axioms [
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnActive,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnAliasControls,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnAliasEntry,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnDispatch,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnFunction,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnInvocation,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnLocal,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnObligation,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnOwned,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnPreparation,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnPublication,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnRawEntry,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnRun,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnRunControls,
  Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedReturnScopes]
