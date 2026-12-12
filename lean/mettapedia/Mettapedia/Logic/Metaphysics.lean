module

public import Mettapedia.Logic.Metaphysics.SiderNihilism
public import Mettapedia.Logic.Metaphysics.MonadicSecondOrder
public import Mettapedia.Logic.Metaphysics.UltrainfinitismTwoSemantics
public import Mettapedia.Logic.Metaphysics.DedekindCategoricity
public import Mettapedia.Logic.Metaphysics.UltrainfinitismCore
public import Mettapedia.Logic.Metaphysics.UltrainfinitismLosTransfer
public import Mettapedia.Logic.Metaphysics.DialWeld

/-!
# Metaphysics: formal philosophy in Mettapedia

Formalized metaphysical arguments and their semantic infrastructure:

* `SiderNihilism` — Sider's modal argument against mereological nihilism (valid;
  premises 2–3 are theorems; premise 1 fails in the unrestricted space of mereologies).
* `MonadicSecondOrder` — monadic second-order logic over the Boolean-algebra signature
  with relativized (standard/Henkin) semantics.
* `UltrainfinitismTwoSemantics` — the ultrainfinitist core theory is satisfiable under
  standard and all-Henkin semantics by the same gunky witness; the free-ultrafilter
  axiom is Henkin-absolute and equivalent to atomlessness.
* `DedekindCategoricity` — full second-order induction pins ℕ (the contrast pole).
* `UltrainfinitismCore` — relative truth `UltraTrue`, principal collapse, the
  precise/open dial with its envelope theorems and dichotomy, free-vs-principal
  separation, and Łoś transfer (`ultraTrue_iff_uprod`, `ultrapower_elementary`).
* `DialWeld` — the dial welded across layers: the concept-state O/T predicates ARE
  `OpenFamily`/`PreciseFamily` of the gate-verdict family; finite evidence has only
  principal perspectives; Boolean worlds are mereologies (one Cantor witness for all).
-/
