module

public import Mettapedia.OSLF.MeTTaIL.BinderApplications

/-!
# A function as a constructor argument

An abstraction field gives the arity required at the field. Written
binders and a function parameter's own arrow type provide part or all
of it. Only the difference has to be opened implicitly.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ArgumentSlots

open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction

abbrev Context := List (String × TypeExpr)

def supplied (ctx : Context) (x : String) : Nat :=
  ((ctx.lookup x).map telescopeDepth).getD 0

variable (l : LanguageDef.Source) (ctx : Context) (expanded : List (String × Nat))

mutual

def term : Nat → Pattern → Pattern
  | _, .bvar i => .bvar i
  | depth, .fvar x => wrapBinders (depth - supplied ctx x) (.fvar x)
  | _, .apply label args =>
    if label == Pattern.evalHead then .apply label (application args)
    else .apply label (fields (paramsOf l label) args)
  | depth, .lambda name body => .lambda name (term (depth - 1) body)
  | depth, .multiLambda n names body =>
    if names.length == n && 0 < n && n ≤ depth then nestBinders names (term (depth - n) body)
    else .multiLambda n names (term 0 body)
  | _, .subst body value => .subst (term 0 body) (term 0 value)
  | _, .collection k xs tail => .collection k (fields [] xs) tail
termination_by structural _ p => p

def fields : List TermParam → List Pattern → List Pattern
  | _, [] => []
  | .simple _ (.collection k _) :: more, .collection _ xs tail :: rest =>
    .collection k (fields [] xs) tail :: fields more rest
  | param :: more, arg :: rest => term (slotDepth param) arg :: fields more rest
  | [], arg :: rest => term 0 arg :: fields [] rest
termination_by structural _ ps => ps

def application : List Pattern → List Pattern
  | [] => []
  | .fvar x :: args =>
    let k := if supplied ctx x > 0 then 0 else (expanded.lookup x).getD 0
    wrapBinders k (.fvar x) :: fields [] args
  | head :: args => term 0 head :: fields [] args
termination_by structural args => args

end

theorem whole {x : String} {t : TypeExpr} (decl : ctx.lookup x = some t)
    {n : Nat} (enough : n ≤ telescopeDepth t) :
    term l ctx expanded n (.fvar x) = .fvar x := by
  simp [term,supplied,decl,Nat.sub_eq_zero_of_le enough,wrapBinders]

theorem applied {x : String} (given : supplied ctx x > 0) (args : List Pattern) :
    application l ctx expanded (.fvar x :: args) = .fvar x :: fields l ctx expanded [] args := by
  simp [application,given,wrapBinders]

#print axioms whole
#print axioms applied

end Mettapedia.GSLT.Compilation.Correctness.ArgumentSlots
