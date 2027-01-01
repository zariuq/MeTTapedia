module

public import Mettapedia.Languages.Lean.Spec.ExpressionSupport
public import Mettapedia.Languages.Lean.Spec.Versions.CheckedHead

/-!
# The branch passed to a recursor for ordinary case analysis

A recursor gives a branch the constructor's fields, then the
answers to the recursive calls. A case handler expects only the
fields. Close a function over the whole telescope and pass exactly
the field positions to the handler. Neither the handler nor the
arguments must be closed. In a mutual block an unused branch can
instead return a constant of the target universe.

The operational statement uses the checker's telescope contraction.
The typed statement covers application in an extended caller context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.CaseElimination

open Expr

/-- A consecutive group of arguments can be read under later binders.
No index in the earlier or later group may be mistaken for a field. -/
theorem read_fields (xs inner outer : List Expr) (k : Nat) :
    (bvarsFrom inner.length xs.length).map
      (fun x => x.substAll (inner ++ (xs.reverse ++ outer)) k) = xs := by
  induction xs generalizing outer with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      bvarsFrom_succ, List.map_cons, ih]
    have hit : (inner ++ (xs.reverse ++ x :: outer))[inner.length + xs.length]? = some x := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
      rfl
    simp only [substAll, Nat.not_lt_zero, ite_false, Nat.sub_zero, hit, ite_true]

theorem outside (e : Expr) (xs : List Expr) (k : Nat) :
    (e.liftN xs.length).substAll xs k = e.liftN k := by
  simpa only [List.append_nil, substAll_nil] using e.substAll_prepend xs [] k 0

/-- The order on the spine is the order in the constructor, while
the innermost binder has de Bruijn number zero. -/
def forward (handler : Expr) (fields answers : Nat) : Expr :=
  (handler.liftN (fields + answers)).appN (bvarsFrom answers fields)

def method (handler : Expr) (fields answers : List Expr) : Expr :=
  lamTel (fields ++ answers) (forward handler fields.length answers.length)

theorem supply (handler : Expr) (xs hs : List Expr) (k : Nat) :
    (forward handler xs.length hs.length).substAll (xs ++ hs).reverse k =
    (handler.liftN k).appN xs := by
  unfold forward
  rw [appN_hom (fun x => x.substAll (xs ++ hs).reverse k) (fun _ _ => rfl)]
  have out := outside handler (xs ++ hs).reverse k
  rw [List.length_reverse, List.length_append] at out
  have fields := read_fields xs hs.reverse [] k
  rw [List.length_reverse, List.append_nil] at fields
  rw [out, List.reverse_append, fields]

theorem open_all (domains args : List Expr) (b : Expr) (arity : domains.length = args.length) :
    Check.betaN (lamTel domains b) args = b.substAll args.reverse 0 := by
  rw [HeadMachine.Checked.betaN_eq _ _ _ arity, substAll_eq_substArgs, liftN_zero]

/-- Every recursive result can be omitted from this observation. -/
theorem selected (handler : Expr) {fields answers xs hs : List Expr}
    (args : fields.length = xs.length) (calls : answers.length = hs.length) :
    Check.betaN (method handler fields answers) (xs ++ hs) = handler.appN xs := by
  rw [method, open_all _ _ _ (by simp [args, calls]), args, calls, supply, liftN_zero]

/-- This covers an auxiliary family's constant branch, including
higher-order inputs and even a return value open in the caller. -/
theorem unused (star : Expr) {domains args : List Expr} (arity : domains.length = args.length) :
    Check.betaN (lamTel domains (star.liftN domains.length)) args = star := by
  rw [open_all domains args _ arity, arity]
  simpa only [List.length_reverse, liftN_zero] using outside star args.reverse 0

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {s : Lean.DefinitionSafety} {Γ Δ fields answers xs hs : List Expr}
    {handler T : Expr} {k : Nat}

/-- The resulting equation belongs to typed conversion. Its premises
check the domains, body and arguments in their respective scopes.
No computation of the recursive arguments occurs in the result. -/
theorem typed (closed : EnvClosed E eqs) (fits : k ≤ Γ.length)
    (domains : Domains ext pg E eqs U s (Γ.drop k) (fields ++ answers) Δ)
    (body : TypedDefEq ext pg E eqs U s (Δ.map .cdecl)
      (forward handler fields.length answers.length) (forward handler fields.length answers.length) T)
    (arguments : Arguments ext pg E eqs U s Γ k [] (fields ++ answers) (xs ++ hs))
    (args : fields.length = xs.length) (calls : answers.length = hs.length) :
    TypedDefEq ext pg E eqs U s (Γ.map .cdecl)
      (((method handler fields answers).liftN k).appN (xs ++ hs))
      ((handler.liftN k).appN xs) (T.substAll (xs ++ hs).reverse k) := by
  have proof := TypedDefEq.betas closed fits domains body arguments
  unfold method
  rw [args, calls] at proof ⊢
  rw [supply] at proof
  exact proof

namespace Controls

theorem changed_answer (handler x y p q : Expr) :
    Check.betaN (method handler [x] [y]) [x,p] = Check.betaN (method handler [x] [y]) [x,q] := by
  have a := selected handler (fields := [x]) (xs := [x]) (answers := [y]) (hs := [p]) rfl rfl
  have b := selected handler (fields := [x]) (xs := [x]) (answers := [y]) (hs := [q]) rfl rfl
  exact a.trans b.symm

theorem changed_field {x y : Expr} (different : x ≠ y) (handler A I p : Expr) :
    Check.betaN (method handler [A] [I]) [x,p] ≠ Check.betaN (method handler [A] [I]) [y,p] := by
  intro eq
  have a := selected handler (fields := [A]) (xs := [x]) (answers := [I]) (hs := [p]) rfl rfl
  have b := selected handler (fields := [A]) (xs := [y]) (answers := [I]) (hs := [p]) rfl rfl
  exact different (Expr.app.inj (a.symm.trans (eq.trans b))).2

end Controls
end Mettapedia.Languages.Lean.Spec.CaseElimination
