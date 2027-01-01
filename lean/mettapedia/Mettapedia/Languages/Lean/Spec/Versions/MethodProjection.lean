module

public import Mettapedia.Languages.Lean.Spec.Versions.CheckedHead

/-!
# Reading a method from a constructed dictionary

The field is at the constructor's parameter count plus the field index.
Consume the method's own initial lambda binders simultaneously and leave
further arguments on the result. The algebraic read is for an application
that has already been checked. Reading a constructor slot alone says nothing
about whether the application is well typed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.MethodProjection

open HeadMachine.Checked Check
open _root_.Lean (Name DefinitionSafety)

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety} {Γ : List Expr} {rec : Task → Res Expr}
    {name : Name} {i : Nat} {s f y T : Expr} {args : List Expr}

/-- The field read does no checking of the other fields. -/
def field (ctor : Name) (params i : Nat) (s : Expr) : Option Expr :=
  match spine s [] with
  | (.const c _, xs) => if nameEqB c ctor then xs[params + i]? else none
  | _ => none

/-- Instantiation stops at the original lambda block, even if opening a
parameter exposes another lambda at the head. -/
def applyField (f : Expr) (args : List Expr) : Expr :=
  let seg := peel f args
  (seg.body.substAll seg.supplied.reverse 0).appN seg.rest

def read (r : StructRec) (i : Nat) (s : Expr) (args : List Expr) : Option Expr :=
  (field r.ctorNm r.nP i s).map (fun impl => applyField impl args)

/-- The ordinary projection rule locates its own witness independently. -/
theorem field_of_checked {ctx : List LocalDecl}
    (checked : projBetaJ true pg E U rec ctx name i s = .ok (f, T)) :
    ∃ r, structRec? E name = some r ∧ field r.ctorNm r.nP i s = some f := by
  unfold projBetaJ at checked
  split at checked
  · next r c ls xs found head =>
    split at checked
    · next valid =>
      split at checked
      · next v slot =>
        obtain ⟨_, _, checked⟩ := Res.bind_eq_ok checked
        obtain ⟨_, _, checked⟩ := Res.bind_eq_ok checked
        obtain ⟨_, _, checked⟩ := Res.bind_eq_ok checked
        obtain ⟨_, _, eq⟩ := Res.map_eq_ok checked
        cases eq
        exact ⟨r, found, by simp only [field, head, valid.2.1, ite_true, slot]⟩
      · contradiction
    · contradiction
  · contradiction

/-- Projection and application with the successive argument types. The
two paths can infer different but convertible result types. -/
def checkApplication (openMany : Segment → Res Expr) (pg : ProjGuardPolicy)
    (E : Env) (U : Nat) (rec : Task → Res Expr) (Γ : List Expr)
    (name : Name) (i : Nat) (s : Expr) (args : List Expr) : Res (Expr × Expr) :=
  let ctx := Γ.map LocalDecl.cdecl
  (projBetaJ true pg E U rec ctx name i s).bind fun p =>
  (spineCong rec ctx (.proj name i s) p.1 p.2 args).bind fun T =>
  (beta openMany rec Γ (peel p.1 args)).bind fun q =>
  (conv rec ctx q.2 T).map fun _ => (q.1,T)

theorem application_eq (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (rec : Task → Res Expr) (Γ : List Expr) (name : Name) (i : Nat) (s : Expr)
    (args : List Expr) :
    checkApplication delayed pg E U rec Γ name i s args =
    checkApplication eager pg E U rec Γ name i s args := by
  simp only [checkApplication, beta, eager, delayed_sequential _ (peel_length _ _),
    betaN_eq _ _ _ (peel_length _ _)]

private theorem beta_reads
    (checked : beta delayed rec Γ (peel f args) = .ok (y,T)) :
    applyField f args = y := by
  unfold beta at checked
  obtain ⟨_, _, checked⟩ := Res.bind_eq_ok checked
  obtain ⟨_, _, checked⟩ := Res.bind_eq_ok checked
  obtain ⟨_, _, checked⟩ := Res.bind_eq_ok checked
  obtain ⟨_, result, checked⟩ := Res.bind_eq_ok checked
  rw [delayed_eq _ (peel_length f args)] at result
  obtain ⟨_, _, eq⟩ := Res.map_eq_ok checked
  cases result
  cases eq
  rfl

/-- A successful application licenses exactly the result of reading the
selected method. There is no rule identifying a method by its name alone. -/
theorem application_sound (closed : EnvClosed E eqs)
    (sound : ResSound true pg E eqs U safety rec)
    (checked : checkApplication delayed pg E U rec Γ name i s args = .ok (y,T)) :
    (∃ r, structRec? E name = some r ∧ read r i s args = some y) ∧
    TypedDefEq true pg E eqs U safety (Γ.map .cdecl) ((Expr.proj name i s).appN args) y T := by
  unfold checkApplication at checked
  obtain ⟨⟨impl,A⟩, projected, checked⟩ := Res.bind_eq_ok checked
  obtain ⟨_, applied, checked⟩ := Res.bind_eq_ok checked
  obtain ⟨⟨_,_⟩, opened, checked⟩ := Res.bind_eq_ok checked
  obtain ⟨_, converted, eq⟩ := Res.map_eq_ok checked
  cases eq
  obtain ⟨r, found, selected⟩ := field_of_checked projected
  have exposed := beta_sound closed sound opened
  rw [peel_input] at exposed
  refine ⟨⟨r, found, ?_⟩, ?_⟩
  · simp only [read, selected, Option.map_some, beta_reads opened]
  · exact .trans (spineCong_sound sound (projBetaJ_sound sound projected) applied)
      (conv_sound sound converted _ _ exposed)

theorem projection_out
    (stuck : projBetaJ true pg E U rec (Γ.map .cdecl) name i s = .out) :
    checkApplication delayed pg E U rec Γ name i s args = .out := by
  simp only [checkApplication, stuck, Res.bind]

theorem projection_refused
    (absent : projBetaJ true pg E U rec (Γ.map .cdecl) name i s = .no) :
    checkApplication delayed pg E U rec Γ name i s args = .no := by
  simp only [checkApplication, absent, Res.bind]

/-- Every solution of the premise search reads the same method and arguments.
Different searches can reach different types for the result. -/
theorem deterministic {rec' : Task → Res Expr} {z S : Expr}
    (closed : EnvClosed E eqs)
    (a : ResSound true pg E eqs U safety rec)
    (b : ResSound true pg E eqs U safety rec')
    (left : checkApplication delayed pg E U rec Γ name i s args = .ok (y,T))
    (right : checkApplication delayed pg E U rec' Γ name i s args = .ok (z,S)) :
    y = z := by
  obtain ⟨⟨r, hr, hy⟩, _⟩ := application_sound closed a left
  obtain ⟨⟨r', hr', hz⟩, _⟩ := application_sound closed b right
  have eq := Option.some.inj (hr.symm.trans hr')
  subst r'
  exact Option.some.inj (hy.symm.trans hz)

end Mettapedia.Languages.Lean.Spec.MethodProjection
