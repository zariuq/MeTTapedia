module

public import Mettapedia.Languages.Lean.Spec.NestedInput
public import Mettapedia.Languages.Lean.Spec.KernelLevel

/-!
# Opening and specializing installed constructor telescopes
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

/-- A constructor body after opening the parameter prefix. The field
domains and the result are still one dependent telescope. -/
structure Telescope where
  name : Name
  params : List Expr
  nfields : Nat
  body : Expr

/-- A type former whose constructor fields have not yet been classified.
The same representation serves declared and freshly specialized families. -/
structure Row where
  name : Name
  type : Expr
  indices : List Expr
  level : VLevel
  ctors : List Telescope

def sourceRow (src : InductDecl) (t : InductiveType) : Row where
  name := t.name
  type := t.type
  indices := t.indices
  level := t.level
  ctors := t.ctors.map fun c =>
    ⟨c.name, c.params, c.fields.length,
      forallTel (c.fields.map (·.dom))
        (appN (.const t.name (VLevel.params src.uvars))
          (bvarsFrom c.fields.length src.nparams ++ c.ret))⟩

/-- The scan sees the declared constructor type, including every field
domain and result index, after exactly its parameter prefix. -/
theorem sourceRow_types {src : InductDecl} {t : InductiveType} {j : Nat}
    (ht : src.types[j]? = some t) :
    (sourceRow src t).ctors.map (fun c => forallTel c.params c.body) =
      t.ctors.map (src.ctorType j) := by
  simp [sourceRow, List.map_map, Function.comp_def, InductDecl.ctorType, forallTel_append,
    InductDecl.typeName, ht]

/-- Open exactly the installed parameters after specializing the universe
levels. The arguments are simultaneous, outermost binder first. The levels are
instantiated as the kernel's nested elimination instantiates them (`instLK`,
which simplifies every changed `max`/`imax`), because the generated declarations
are compared exactly with the kernel's; `instLK_eqUpToLevels` relates it to the
structural `instL`. -/
def specialize (C : Container) (type : Expr) : Option Expr :=
  (peelForall C.args.length (type.instLK C.levels)).map fun p => p.2.substArgs C.args

theorem specialize_forallTel (C : Container) {ps : List Expr}
    (hlen : ps.length = C.args.length) (body : Expr) :
    specialize C (forallTel ps body) = some ((body.instLK C.levels).substArgs C.args) := by
  rw [specialize, instLK_forallTel]
  have len : (ps.map (·.instLK C.levels)).length = C.args.length := by simpa
  rw [← len, peelForall_forallTel]
  rfl

theorem peelForall_sound {n : Nat} {e b : Expr} {ps : List Expr}
    (h : peelForall n e = some (ps, b)) :
    ps.length = n ∧ e = forallTel ps b := by
  induction n generalizing e ps with
  | zero =>
    simp only [peelForall, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases e <;> simp only [peelForall, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨⟨ys, y⟩, hy, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨len, rfl⟩ := ih hy
    exact ⟨congrArg Nat.succ len, rfl⟩

theorem specialize_sound {C : Container} {type result : Expr}
    (h : specialize C type = some result) :
    ∃ ps body, ps.length = C.args.length ∧
      type.instLK C.levels = forallTel ps body ∧ result = body.substArgs C.args := by
  obtain ⟨⟨ps, body⟩, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ps, body, (peelForall_sound hps).1, (peelForall_sound hps).2, rfl⟩

/-- The kernel's specialization is level-equivalent to the structural one: the
structurally instantiated type is a telescope of the same length, and the specialized
body agrees with its body up to levels, so typing facts about `instL` transfer. -/
theorem specialize_upToLevels {C : Container} {type result : Expr}
    (h : specialize C type = some result) :
    ∃ ps body, ps.length = C.args.length ∧ type.instL C.levels = forallTel ps body ∧
      EqUpToLevels result (body.substArgs C.args) := by
  obtain ⟨psK, bodyK, len, hK, rfl⟩ := specialize_sound h
  have e := instLK_eqUpToLevels C.levels type
  rw [hK] at e
  obtain ⟨ps, body, hS, len', hb⟩ := EqUpToLevels.forallTel_inv e
  exact ⟨ps, body, by rw [len', len], hS, hb.substArgs' C.args⟩

private theorem closed_body (ps : List Expr) (b : Expr) {k : Nat}
    (h : (forallTel ps b).ClosedN k) : b.ClosedN (k + ps.length) := by
  induction ps generalizing k with
  | nil => exact h
  | cons _ ps ih =>
    rw [List.length_cons, show k + (ps.length + 1) = k + 1 + ps.length by omega]
    exact ih h.2

/-- Specializing a closed declaration cannot capture a constructor-local variable. -/
theorem specialize_closed {C : Container} {type result : Expr} {k : Nat}
    (closed : type.ClosedN 0) (args : ∀ a ∈ C.args, a.ClosedN k)
    (h : specialize C type = some result) : result.ClosedN k := by
  obtain ⟨ps, b, len, defn, rfl⟩ := specialize_sound h
  have hc := closed.instLK C.levels
  rw [defn] at hc
  exact closedN_substArgs ((closed_body ps b hc).mono (by omega)) args

section
variable {α β : Type}

theorem bind_ok {x : Except Error α} {f : α → Except Error β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem pure_ok {a b : α} : (pure a : Except Error α) = .ok b ↔ a = b :=
  ⟨Except.ok.inj, congrArg Except.ok⟩

/-- Successful list traversal witnesses every row at its own position. -/
theorem mapM_ok {f : α → Except Error β} {xs : List α} {ys : List β} :
    xs.mapM f = .ok ys ↔ List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil =>
    rw [List.mapM_nil, pure_ok]
    constructor
    · rintro rfl
      exact .nil
    · intro h
      cases h
      rfl
  | cons x xs ih =>
    rw [List.mapM_cons, bind_ok]
    simp only [bind_ok, pure_ok, ih]
    constructor
    · rintro ⟨y, hy, tail, ht, rfl⟩
      exact .cons hy ht
    · intro h
      cases h with
      | cons hy ht => exact ⟨_, hy, _, ht, rfl⟩

theorem aligned_maps {R : α → β → Prop} {xs : List α} {ys : List β} {γ : Type}
    {f : α → γ} {g : β → γ} (h : List.Forall₂ R xs ys)
    (eq : ∀ a b, R a b → f a = g b) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons t _ ih => rw [List.map_cons, List.map_cons, eq _ _ t, ih]

end

end Mettapedia.Languages.Lean.Spec.Nested
