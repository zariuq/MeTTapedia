module

public import Mettapedia.Languages.Megalodon.ComparisonRecordedLaws

@[expose] public section

/-! # The witnessed direction of the derived comparison

Evaluation may contract the head under its application spine. The successful
comparison joins two evaluations and descends through a value or a particular
observed eta expansion. Its proof records which of these operations was used.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.DirectedTrace
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ConversionEvidence (MegRule)

abbrev Evidence := MegRule → Atom → Atom → Prop

inductive Eval (R : Evidence) : Atom → Atom → Prop
  | same (t) : Eval R t t
  | trans {a b c} : Eval R a b → Eval R b c → Eval R a c
  | beta {x y} : R .beta x y → Eval R x y
  | typeBeta {x y} : R .tbeta x y → Eval R x y
  | unfold {x y} : R .unfold x y → Eval R x y
  | function {x y} (a) : Eval R x y → Eval R (app x a) (app y a)
  | typeFunction {x y} (a) : Eval R x y → Eval R (typeApp x a) (typeApp y a)

inductive Agreement (R : Evidence) : Atom → Atom → Prop
  | same (x) : Agreement R x x
  | meet {x y p q} : Eval R x p → Eval R y q → Agreement R p q → Agreement R x y
  | app {f g x y} : Agreement R f g → Agreement R x y → Agreement R (app f x) (app g y)
  | typeApp (d) {x y} : Agreement R x y → Agreement R (typeApp x d) (typeApp y d)
  | lam (d) {x y} : Agreement R x y → Agreement R (lam d x) (lam d y)
  | typeLam {x y} : Agreement R x y → Agreement R (typeLam x) (typeLam y)
  | imp {p q x y} : Agreement R p q → Agreement R x y → Agreement R (imp p x) (imp q y)
  | all (d) {x y} : Agreement R x y → Agreement R (all d x) (all d y)
  | typeAll {x y} : Agreement R x y → Agreement R (typeAll x) (typeAll y)
  | etaLeft {d x v t} : R .eta (lam d v) t → Agreement R x v → Agreement R (lam d x) t
  | etaRight {d x v t} : R .eta (lam d v) t → Agreement R v x → Agreement R t (lam d x)
  | typeEtaLeft {x v t} : R .teta (typeLam v) t → Agreement R x v → Agreement R (typeLam x) t
  | typeEtaRight {x v t} : R .teta (typeLam v) t → Agreement R v x → Agreement R t (typeLam x)

end Mettapedia.Languages.Megalodon.ComparisonText.DirectedTrace
