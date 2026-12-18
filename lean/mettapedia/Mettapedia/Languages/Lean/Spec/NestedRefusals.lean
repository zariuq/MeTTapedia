module

public import Mettapedia.Languages.Lean.Spec.NestedClosure

/-!
# Source-level refusal of hidden nonuniform and locally varying parameters
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

variable {E : Env} {src : InductDecl} {k i j : Nat} {xs : List Expr}
    {us : List VLevel} {I : Name} {c : Constructor} {f : Field}
    {fuel : Nat} {ext : Bool} {safety : Lean.DefinitionSafety}
    {eqL : List Equation} {pg : ProjGuardPolicy} {p : Expansion}

theorem uniform_external (external : I ∉ src.typeNames) :
    uniform src k (appN (.const I us) xs) = true ↔ ∀ x ∈ xs, uniform src k x = true := by
  have absent : src.typeNames.any (nameEqB · I) = false := by
    rw [List.any_eq_false]
    intro n hn eq
    exact external (nameEqB_iff.mp eq ▸ hn)
  have miss (ys : List Expr) : prefixCheck src k (appN (.const I us) ys) = none := by
    simp [prefixCheck, unApp_appN, unApp, absent]
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = back
  induction back with
  | nil =>
    have eq := miss []
    rw [appN_nil] at eq
    simp [uniform, eq]
  | cons a ys ih =>
    have eq := miss (ys.reverse ++ [a])
    rw [appN_append, appN_cons, appN_nil] at eq
    rw [List.reverse_cons, appN_append, appN_cons, appN_nil, uniform, eq]
    simp [ih, or_imp, forall_and]

private theorem uniform_at {b A : Expr}
    (ok : uniform src k (forallTel xs b) = true) (atA : xs[i]? = some A) :
    uniform src (k+i) A = true := by
  induction xs generalizing k i with
  | nil => simp at atA
  | cons x xs ih =>
    rw [forallTel, uniform, Bool.and_eq_true] at ok
    cases i with
    | zero =>
      cases Option.some.inj atA
      exact ok.1
    | succ i =>
      rw [show k+(i+1) = k+1+i by omega]
      exact ih ok.2 atA

private theorem dom_at (field : c.fields[i]? = some f) :
    (c.params ++ c.fields.map Field.dom)[c.params.length+i]? = some f.dom := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, field]
  rfl

/-- A nonuniform occurrence in a container parameter is checked even when
the auxiliary declaration would erase the whole parameter. The same
holds for a nonuniform occurrence in a residual index. -/
theorem hidden_nonuniform {J : Name} {levels : List VLevel} {pars indices : List Expr}
    (member : (j,c) ∈ src.ctors) (field : c.fields[i]? = some f)
    (dom : f.dom = appN (.const I us) xs) (external : I ∉ src.typeNames)
    (hidden : appN (.const J levels) (pars ++ indices) ∈ xs)
    (mutualMember : J ∈ src.typeNames) (arity : pars.length = src.nparams)
    (bad : levels ≠ VLevel.params src.uvars ∨ pars ≠ bvarsFrom i src.nparams)
    (E : Env) (fuel : Nat) (ext : Bool) (safety : Lean.DefinitionSafety)
    (eqL : List Equation := []) (pg : ProjGuardPolicy := .strictNeverZero) :
    expand E fuel src ext safety eqL pg = .error .source := by
  apply bad_source
  intro valid
  obtain ⟨len, _, _, _, _, checked⟩ := valid.2.2.2 _ member
  have whole := uniform_at checked (dom_at field)
  rw [dom, uniform_external external] at whole
  obtain ⟨_, lvls, params, _⟩ := (uniform_spine mutualMember _ _ arity indices).mp (whole _ hidden)
  rw [Nat.zero_add, len, Nat.add_sub_cancel_left] at params
  exact bad.elim (fun h => h lvls) (fun h => h params)

private theorem reserved_at {b A : Expr}
    (ok : reserved (forallTel xs b) = false) (atA : xs[i]? = some A) : reserved A = false := by
  induction xs generalizing i with
  | nil => simp at atA
  | cons x xs ih =>
    rw [forallTel, reserved, Bool.or_eq_false_iff] at ok
    cases i with
    | zero =>
      cases Option.some.inj atA
      exact ok.1
    | succ i => exact ih ok.2 atA

/-- Constructor fields cannot refer to temporary declarations, even
through the structure name of a projection. -/
theorem reserved_field (member : (j,c) ∈ src.ctors) (field : c.fields[i]? = some f)
    (bad : reserved f.dom = true)
    (E : Env) (fuel : Nat) (ext : Bool) (safety : Lean.DefinitionSafety)
    (eqL : List Equation := []) (pg : ProjGuardPolicy := .strictNeverZero) :
    expand E fuel src ext safety eqL pg = .error .source := by
  apply bad_source
  intro valid
  have clean := reserved_at (valid.2.2.2 _ member).2.2.1 (dom_at field)
  exact Bool.false_ne_true (clean.symm.trans bad)

theorem reserved_projection {n : Name} {pos : Nat} {s : Expr}
    (member : (j,c) ∈ src.ctors) (field : c.fields[i]? = some f)
    (dom : f.dom = .proj n pos s) (bad : reservedName n = true)
    (E : Env) (fuel : Nat) (ext : Bool) (safety : Lean.DefinitionSafety)
    (eqL : List Equation := []) (pg : ProjGuardPolicy := .strictNeverZero) :
    expand E fuel src ext safety eqL pg = .error .source :=
  reserved_field member field (by simp [dom, reserved, bad]) E fuel ext safety eqL pg

private theorem walk_at {b out A : Expr} {rs : List Request}
    (ok : walk E src (resolve rs) k (forallTel xs b) = .ok out)
    (atA : xs[i]? = some A) : ∃ v, walk E src (resolve rs) (k+i) A = .ok v := by
  induction xs generalizing k i out with
  | nil => simp at atA
  | cons x xs ih =>
    rw [forallTel, walk] at ok
    obtain ⟨y, hy, ok⟩ := bind_ok.mp ok
    obtain ⟨tail, ht, _⟩ := bind_ok.mp ok
    cases i with
    | zero =>
      cases Option.some.inj atA
      exact ⟨y,hy⟩
    | succ i =>
      rw [show k+(i+1) = k+1+i by omega]
      exact ih ht atA

/-- Each source field was visited at exactly the number of earlier
fields, outside the common parameter prefix. -/
theorem source_field_visit (ok : expand E fuel src ext safety eqL pg = .ok p)
    (member : (j,c) ∈ src.ctors) (field : c.fields[i]? = some f) :
    ∃ rs v, gather E src fuel = .ok rs ∧ walk E src (resolve rs) i f.dom = .ok v := by
  obtain ⟨rs, ds, trace⟩ := expand_trace ok
  obtain ⟨t, ht, hc⟩ := InductDecl.mem_ctors.mp member
  obtain ⟨u, _, w⟩ := trace.split.1.forall_exists_l t (List.mem_iff_getElem?.mpr ⟨j,ht⟩)
  have visited := List.forall₂_map_left_iff.mp w.constructors
  obtain ⟨cc, _, wc⟩ := visited.forall_exists_l c hc
  have pos : (c.fields.map Field.dom)[i]? = some f.dom := by rw [List.getElem?_map, field]; rfl
  obtain ⟨v, h⟩ := walk_at wc.body pos
  rw [Nat.zero_add] at h
  exact ⟨rs, v, trace.discovered, h⟩

private theorem app_of_nonempty (a : Expr) (ys : List Expr) (f : Expr) :
    ∃ g x, appN f (a :: ys) = .app g x := by
  induction ys generalizing f a with
  | nil => exact ⟨f,a,rfl⟩
  | cons y ys ih => exact ih y (.app f a)

private theorem walk_tail {b out : Expr} {rs : List Request}
    (ok : walk E src (resolve rs) k (forallTel xs b) = .ok out) :
    ∃ v, walk E src (resolve rs) (k + xs.length) b = .ok v := by
  induction xs generalizing k out with
  | nil => exact ⟨_, ok⟩
  | cons x xs ih =>
    rw [forallTel, walk] at ok
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    obtain ⟨_, ht, _⟩ := bind_ok.mp ok
    rw [List.length_cons, show k+(xs.length+1) = k+1+xs.length by omega]
    exact ih ht

/-- The parameter of an installed container must be independent of
earlier fields and of binders local to the field's own type, even if
well scoped in that larger context. Residual indices may use either. -/
theorem varying_parameter {n : Name} {U ni nn : Nat} {T : Expr} {all cs : List Name}
    {recFlag reflFlag unsafeFlag : Bool} {binders args is : List Expr} {x : Expr} {q : Nat}
    (member : (j,c) ∈ src.ctors) (field : c.fields[i]? = some f)
    (dom : f.dom = forallTel binders (appN (.const I us) (args ++ is)))
    (lookup : E.lookup I = some (.inductInfo n U T args.length ni nn all cs
      recFlag reflFlag unsafeFlag))
    (active : args.any (·.mentions src.typeNames) = true)
    (localVar : q < i + binders.length) (part : x ∈ args) (varies : x.hasLooseBVar q = true) :
    expand E fuel src ext safety eqL pg ≠ .ok p := by
  intro ok
  obtain ⟨rs, v, _, visited⟩ := source_field_visit ok member field
  have rejected := occurrence_local us is lookup active localVar part varies
  rw [dom] at visited
  obtain ⟨_, visited⟩ := walk_tail visited
  cases args with
  | nil => contradiction
  | cons a rest =>
    obtain ⟨g, y, app⟩ := app_of_nonempty a (rest ++ is) (.const I us)
    rw [List.cons_append, app] at rejected visited
    rw [walk, rejected] at visited
    cases visited

end Mettapedia.Languages.Lean.Spec.Nested
