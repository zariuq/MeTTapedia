module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Admission

/-!
# The connectives and Egal's set theory as declarations of the kernel

Megalodon's preamble `PfgEAug2022Preamble.mgs` defines the connectives, equality and the existential quantifier, and
declares the primitives and axioms of the set theory of Egal. This file writes its declarations as the kernel stores
them, with types, bodies and propositions in the kernel's own terms: variables are indices, `x = y` is the constant
`eq` applied to a type, and `exists x :e X, p` is `ex set (fun x => x :e X /\ p)`. The kernel keeps terms in their
beta-eta-normal form, so `{F x|x :e X}` is written `Repl X F`.

`connectives` is the environment with the eight definitions of the connectives, `egal` the one with all declarations
from `Eps_i` to `UnivOf_Min` except `neq`, for which the page has no operation. `connectives_admitted` and
`egal_admitted` say that the kernel builds them: its checks accept one declaration after the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Preamble
open Mettapedia.Languages.Megalodon MathdataKernel
open NativeAdmission (Authority Item addTerm addKnown checkAll checkAll_iff)

/-! ## Terms -/

/-- The type of sets. -/
abbrev set : Tp := .base 0

local infixr:60 " ⟶ " => Tp.arr
local infixr:55 " ⇒ " => Tm.imp

/-- A name in front of its arguments. -/
def call (f : Name) (arguments : List Tm) : Tm := arguments.foldl .app (.named f)

/-- `x = y` at the type `τ`. -/
def equal (τ : Tp) (x y : Tm) : Tm := .app (.app (.typeApp (.named "eq") τ) x) y

/-- `exists x, p`, where `x` is a variable of the type `τ` in `p`. -/
def existing (τ : Tp) (p : Tm) : Tm := .app (.typeApp (.named "ex") τ) (.lam τ p)

/-- `x :e X`. -/
def element (x X : Tm) : Tm := call "In" [x, X]

/-! ## The connectives -/

/-- `Definition True : prop := forall p:prop, p -> p.` -/
def trueBody : Tm := .all .prop (.db 0 ⇒ .db 0)

/-- `Definition False : prop := forall p:prop, p.` -/
def falseBody : Tm := .all .prop (.db 0)

/-- `Definition not : prop -> prop := fun A:prop => A -> False.` -/
def notBody : Tm := .lam .prop (.db 0 ⇒ .named "False")

/-- `Definition and : prop -> prop -> prop := fun A B:prop => forall p:prop, (A -> B -> p) -> p.` -/
def andBody : Tm := .lam .prop (.lam .prop (.all .prop ((.db 2 ⇒ .db 1 ⇒ .db 0) ⇒ .db 0)))

/-- `Definition or : prop -> prop -> prop := fun A B:prop => forall p:prop, (A -> p) -> (B -> p) -> p.` -/
def orBody : Tm := .lam .prop (.lam .prop (.all .prop ((.db 2 ⇒ .db 0) ⇒ (.db 1 ⇒ .db 0) ⇒ .db 0)))

/-- `Definition iff : prop -> prop -> prop := fun A B:prop => and (A -> B) (B -> A).` -/
def iffBody : Tm := .lam .prop (.lam .prop (call "and" [.db 1 ⇒ .db 0, .db 0 ⇒ .db 1]))

/-- `Definition eq : A->A->prop := fun x y:A => forall Q:A->A->prop, Q x y -> Q y x.` for a type variable `A`. -/
def eqBody : Tm := .typeLam (.lam (.var 0) (.lam (.var 0) (.all (.var 0 ⟶ .var 0 ⟶ .prop)
  (.app (.app (.db 0) (.db 2)) (.db 1) ⇒ .app (.app (.db 0) (.db 1)) (.db 2)))))

/-- `Definition ex : (A->prop)->prop := fun Q:A->prop => forall P:prop, (forall x:A, Q x -> P) -> P.` for a type
variable `A`. -/
def exBody : Tm := .typeLam (.lam (.var 0 ⟶ .prop) (.all .prop
  (.all (.var 0) (.app (.db 2) (.db 0) ⇒ .db 1) ⇒ .db 0)))

/-! ## The set theory -/

/-- `Axiom Eps_i_ax : forall P:set->prop, forall x:set, P x -> P (Eps_i P).` -/
def Eps_i_ax : Tm := .all (set ⟶ .prop) (.all set
  (.app (.db 1) (.db 0) ⇒ .app (.db 1) (call "Eps_i" [.db 1])))

/-- `Axiom func_ext : forall f g : A -> B , (forall x : A , f x = g x) -> f = g.` for type variables `A` and `B`. -/
def func_ext : Tm := .typeAll (.typeAll (.all (.var 1 ⟶ .var 0) (.all (.var 1 ⟶ .var 0)
  (.all (.var 1) (equal (.var 0) (.app (.db 2) (.db 0)) (.app (.db 1) (.db 0))) ⇒
    equal (.var 1 ⟶ .var 0) (.db 1) (.db 0)))))

/-- `Axiom prop_ext : forall p q:prop, iff p q -> p = q.` -/
def prop_ext : Tm := .all .prop (.all .prop (call "iff" [.db 1, .db 0] ⇒ equal .prop (.db 1) (.db 0)))

/-- `Definition Subq : set -> set -> prop := fun A B => forall x :e A, x :e B.` -/
def SubqBody : Tm := .lam set (.lam set (.all set (element (.db 0) (.db 2) ⇒ element (.db 0) (.db 1))))

/-- `Axiom set_ext : forall X Y:set, X c= Y -> Y c= X -> X = Y.` -/
def set_ext : Tm := .all set (.all set
  (call "Subq" [.db 1, .db 0] ⇒ call "Subq" [.db 0, .db 1] ⇒ equal set (.db 1) (.db 0)))

/-- `Axiom In_ind : forall P:set->prop, (forall X:set, (forall x :e X, P x) -> P X) -> forall X:set, P X.` -/
def In_ind : Tm := .all (set ⟶ .prop)
  (.all set (.all set (element (.db 0) (.db 1) ⇒ .app (.db 2) (.db 0)) ⇒ .app (.db 1) (.db 0)) ⇒
    .all set (.app (.db 1) (.db 0)))

/-- `Axiom EmptyAx : ~exists x:set, x :e Empty.` -/
def EmptyAx : Tm := call "not" [existing set (element (.db 0) (.named "Empty"))]

/-- `Axiom UnionEq : forall X x, x :e Union X <-> exists Y, x :e Y /\ Y :e X.` -/
def UnionEq : Tm := .all set (.all set (call "iff" [element (.db 0) (call "Union" [.db 1]),
  existing set (call "and" [element (.db 1) (.db 0), element (.db 0) (.db 2)])]))

/-- `Axiom PowerEq : forall X Y:set, Y :e Power X <-> Y c= X.` -/
def PowerEq : Tm := .all set (.all set
  (call "iff" [element (.db 0) (call "Power" [.db 1]), call "Subq" [.db 0, .db 1]]))

/-- `Axiom ReplEq : forall A:set, forall F:set->set, forall y:set, y :e {F x|x :e A} <-> exists x :e A, y = F x.` -/
def ReplEq : Tm := .all set (.all (set ⟶ set) (.all set
  (call "iff" [element (.db 0) (call "Repl" [.db 2, .db 1]),
    existing set (call "and" [element (.db 0) (.db 3), equal set (.db 1) (.app (.db 2) (.db 0))])])))

/-- `Definition TransSet : set->prop := fun U:set => forall x :e U, x c= U.` -/
def TransSetBody : Tm := .lam set (.all set (element (.db 0) (.db 1) ⇒ call "Subq" [.db 0, .db 1]))

/-- `Definition Union_closed : set->prop := fun U:set => forall X:set, X :e U -> Union X :e U.` -/
def Union_closedBody : Tm :=
  .lam set (.all set (element (.db 0) (.db 1) ⇒ element (call "Union" [.db 0]) (.db 1)))

/-- `Definition Power_closed : set->prop := fun U:set => forall X:set, X :e U -> Power X :e U.` -/
def Power_closedBody : Tm :=
  .lam set (.all set (element (.db 0) (.db 1) ⇒ element (call "Power" [.db 0]) (.db 1)))

/-- `Definition Repl_closed : set->prop := fun U:set => forall X:set, X :e U -> forall F:set->set,
(forall x:set, x :e X -> F x :e U) -> {F x|x :e X} :e U.` -/
def Repl_closedBody : Tm := .lam set (.all set (element (.db 0) (.db 1) ⇒ .all (set ⟶ set)
  (.all set (element (.db 0) (.db 2) ⇒ element (.app (.db 1) (.db 0)) (.db 3)) ⇒
    element (call "Repl" [.db 1, .db 0]) (.db 2))))

/-- `Definition ZF_closed : set->prop := fun U:set => Union_closed U /\ Power_closed U /\ Repl_closed U.` -/
def ZF_closedBody : Tm := .lam set (call "and" [call "and" [call "Union_closed" [.db 0], call "Power_closed" [.db 0]],
  call "Repl_closed" [.db 0]])

/-- `Axiom UnivOf_In : forall N:set, N :e UnivOf N.` -/
def UnivOf_In : Tm := .all set (element (.db 0) (call "UnivOf" [.db 0]))

/-- `Axiom UnivOf_TransSet : forall N:set, TransSet (UnivOf N).` -/
def UnivOf_TransSet : Tm := .all set (call "TransSet" [call "UnivOf" [.db 0]])

/-- `Axiom UnivOf_ZF_closed : forall N:set, ZF_closed (UnivOf N).` -/
def UnivOf_ZF_closed : Tm := .all set (call "ZF_closed" [call "UnivOf" [.db 0]])

/-- `Axiom UnivOf_Min : forall N U:set, N :e U -> TransSet U -> ZF_closed U -> UnivOf N c= U.` -/
def UnivOf_Min : Tm := .all set (.all set (element (.db 1) (.db 0) ⇒ call "TransSet" [.db 0] ⇒
  call "ZF_closed" [.db 0] ⇒ call "Subq" [call "UnivOf" [.db 1], .db 0]))

/-! ## The declarations in the order of the preamble -/

/-- `True`, `False`, `not`, `and`, `or` and `iff`. -/
def propositional : List Item :=
  [.definition "True" .prop trueBody,
   .definition "False" .prop falseBody,
   .definition "not" (.prop ⟶ .prop) notBody,
   .definition "and" (.prop ⟶ .prop ⟶ .prop) andBody,
   .definition "or" (.prop ⟶ .prop ⟶ .prop) orBody,
   .definition "iff" (.prop ⟶ .prop ⟶ .prop) iffBody]

/-- `eq`, for all types. -/
def equality : Item := .definition "eq" (.all (.var 0 ⟶ .var 0 ⟶ .prop)) eqBody

/-- `ex`, for all types. -/
def existence : Item := .definition "ex" (.all ((.var 0 ⟶ .prop) ⟶ .prop)) exBody

/-- The declarations of the set theory, from `Eps_i` to `UnivOf_Min`. -/
def declarations : List Item :=
  [.parameter "Eps_i" ((set ⟶ .prop) ⟶ set),
   .known "Eps_i_ax" Eps_i_ax] ++
  propositional ++
  [equality,
   .known "func_ext" func_ext,
   existence,
   .known "prop_ext" prop_ext,
   .parameter "In" (set ⟶ set ⟶ .prop),
   .definition "Subq" (set ⟶ set ⟶ .prop) SubqBody,
   .known "set_ext" set_ext,
   .known "In_ind" In_ind,
   .parameter "Empty" set,
   .known "EmptyAx" EmptyAx,
   .parameter "Union" (set ⟶ set),
   .known "UnionEq" UnionEq,
   .parameter "Power" (set ⟶ set),
   .known "PowerEq" PowerEq,
   .parameter "Repl" (set ⟶ (set ⟶ set) ⟶ set),
   .known "ReplEq" ReplEq,
   .definition "TransSet" (set ⟶ .prop) TransSetBody,
   .definition "Union_closed" (set ⟶ .prop) Union_closedBody,
   .definition "Power_closed" (set ⟶ .prop) Power_closedBody,
   .definition "Repl_closed" (set ⟶ .prop) Repl_closedBody,
   .definition "ZF_closed" (set ⟶ .prop) ZF_closedBody,
   .parameter "UnivOf" (set ⟶ set),
   .known "UnivOf_In" UnivOf_In,
   .known "UnivOf_TransSet" UnivOf_TransSet,
   .known "UnivOf_ZF_closed" UnivOf_ZF_closed,
   .known "UnivOf_Min" UnivOf_Min]

/-! ## The environments that the kernel builds -/

/-- The environment after one more declaration. -/
def declare (environment : Environment) : Item → Environment
  | .parameter n τ => addTerm environment ⟨n, τ, none⟩
  | .definition n τ b => addTerm environment ⟨n, τ, some b⟩
  | .known n p | .theorem_ n p _ => addKnown environment n p
  | .conjecture _ => environment

/-- The parameters and axioms in a list of declarations, as what one has to grant. -/
def grants (items : List Item) : Authority where
  profile := .egal
  parameters := items.filterMap fun | .parameter n τ => some (n, τ) | _ => none
  known := items.filterMap fun | .known n p => some ⟨n, p⟩ | _ => none

end Preamble

open Mettapedia.Languages.Megalodon MathdataKernel
open NativeAdmission (checkAll checkAll_iff)

/-- **The connectives as the kernel stores them**: the eight definitions, and nothing else. -/
def connectives : Environment :=
  (Preamble.propositional ++ [Preamble.equality, Preamble.existence]).foldl Preamble.declare {}

/-- **Egal's set theory as the kernel stores it**: its primitives, the definitions and the axioms. -/
def egal : Environment := Preamble.declarations.foldl Preamble.declare {}

/-- **The kernel builds the environment of the connectives.** No parameter and no axiom has to be granted. -/
theorem connectives_admitted : Admitted connectives :=
  ⟨Preamble.grants [], 0, [], _, by simp, (checkAll_iff _ _ _ _ _).mp (by decide +kernel :
    checkAll (Preamble.grants []) 0 {} (Preamble.propositional ++ [Preamble.equality, Preamble.existence]) =
      some connectives)⟩

/-- **The kernel builds the environment of the set theory**, when its parameters and axioms are granted. -/
theorem egal_admitted : Admitted egal :=
  ⟨Preamble.grants Preamble.declarations, 0, [], _, by simp, (checkAll_iff _ _ _ _ _).mp (by decide +kernel :
    checkAll (Preamble.grants Preamble.declarations) 0 {} Preamble.declarations = some egal)⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
