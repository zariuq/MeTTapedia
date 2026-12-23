module

public import Std
public import Lean4Lean.Theory.Typing.Lemmas
public import Lean4Lean.Theory.Typing.Env
public import Lean4Lean.Theory.Typing.InductiveWF
public import Lean4Lean.Theory.Typing.Eta

@[expose] public section

namespace Lean4Lean
namespace VEnv

theorem addInduct_WF (henv : Ordered env) (hdecl : decl.WF env)
    (henv' : addInduct env decl = some env') : Ordered env' :=
  addInduct_WF_of_etaRules henv hdecl henv' fun hT henvT hC henvC hR henvR henvI =>
    VInductDecl.etaRules_WF hT henvT hC henvC hR henvR hdecl henvI
