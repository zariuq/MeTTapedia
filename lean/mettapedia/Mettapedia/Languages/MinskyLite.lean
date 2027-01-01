module

public import Mettapedia.Languages.MinskyLite.LanguageDef
public import Mettapedia.Languages.MinskyLite.LookupPlan
public import Mettapedia.Languages.MinskyLite.RewriteIR
public import Mettapedia.Languages.MinskyLite.TransitionSpec
public import Mettapedia.Languages.MinskyLite.SpecProfile

/-!
# MinskyLite

Minimal deterministic two-register machine:
- executable `LanguageDef.Source`
- transition, rewrite, lookup, and syntax-profile artifacts
- Lean-side export interface for mettail-rust consumption
-/
