module

public import Mettapedia.Languages.IMP.LanguageDef
public import Mettapedia.Languages.IMP.LookupPlan
public import Mettapedia.Languages.IMP.RewriteIR
public import Mettapedia.Languages.IMP.TransitionSpec
public import Mettapedia.Languages.IMP.SpecProfile

/-!
# IMP

Imperative core language package:
- Lean `LanguageDef.Source` with explicit continuation/state semantics
- lookup, transition, rewrite, and syntax-profile artifacts
- Lean-side export interface for mettail-rust consumption
-/
