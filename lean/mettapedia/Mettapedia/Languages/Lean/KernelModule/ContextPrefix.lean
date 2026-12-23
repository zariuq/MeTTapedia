module

public import Mettapedia.Languages.Lean.KernelModule.Read
public import Mettapedia.Languages.Lean.Spec.ComparisonReuse

/-!
# Comparing the prefixes of two telescopes

The nearest local declaration is first in both lists. Each matching pair
uses the same encoded declaration, including the value of a let. Once the
shorter list ends, the remaining declarations form the outer context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec

/-- Prefix evidence for a list presented by two constructors. -/
inductive KVal.ListPrefix (empty cell : String) : KVal → KVal → Prop where
  | nil (tail : KVal) : ListPrefix empty cell (.atom empty) tail
  | cons {xs ys : KVal} (d : KVal) (tail : ListPrefix empty cell xs ys) :
    ListPrefix empty cell (.app (.app (.atom cell) d) xs) (.app (.app (.atom cell) d) ys)

namespace KVal.ListPrefix

variable {empty cell : String} {xs ys : KVal}

/-- Read an arbitrary prefix using the very reader that accepted the whole
list. No injectivity of the element reader is required. -/
theorem decode {α : Type} {rd : KVal → Option α} {values : List α}
    (initial : ListPrefix empty cell xs ys)
    (read : Read.list empty cell rd ys = some values) :
    ∃ before after, Read.list empty cell rd xs = some before ∧ values = before ++ after := by
  induction initial generalizing values with
  | nil => exact ⟨[], values, by simp [Read.list], rfl⟩
  | cons d _ ih =>
    simp only [Read.list, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at read
    obtain ⟨a, ha, rest, hr, rfl⟩ := read
    obtain ⟨before, after, hp, rfl⟩ := ih hr
    exact ⟨a :: before, after, by simp [Read.list, ha, hp], rfl⟩

/-- Two successive extensions may be cited as one. -/
theorem trans {zs : KVal} (p : ListPrefix empty cell xs ys) (q : ListPrefix empty cell ys zs) :
    ListPrefix empty cell xs zs := by
  induction p generalizing zs with
  | nil => exact .nil _
  | cons d _ ih =>
    cases q with
    | cons _ rest => exact .cons d (ih rest)

/-- Present a list of encoded elements without interpreting its elements. -/
def encode (empty cell : String) (values : List KVal) : KVal :=
  values.foldr (fun d rest => .app (.app (.atom cell) d) rest) (.atom empty)

/-- The two clauses recognize exactly list prefix, including repetitions. -/
theorem encode_iff (short full : List KVal) :
    ListPrefix empty cell (encode empty cell short) (encode empty cell full) ↔
      ∃ tail, short ++ tail = full := by
  induction short generalizing full with
  | nil => exact ⟨fun _ => ⟨full, rfl⟩, fun _ => .nil _⟩
  | cons d ds ih =>
    constructor
    · intro initial
      cases full with
      | nil => cases initial
      | cons f fs =>
        change ListPrefix empty cell (.app (.app (.atom cell) d) (encode empty cell ds))
          (.app (.app (.atom cell) f) (encode empty cell fs)) at initial
        cases initial with
        | cons _ rest =>
          obtain ⟨tail, rfl⟩ := (ih fs).mp rest
          exact ⟨tail, rfl⟩
    · rintro ⟨tail, rfl⟩
      exact .cons d ((ih _).mpr ⟨tail, rfl⟩)

end KVal.ListPrefix

/-- A telescope prefix retains every declaration nearest the occurrence. -/
abbrev ContextPrefix : KVal → KVal → Prop := KVal.ListPrefix "lds.nil" "lds.cons"

/-- Both contexts belong to the same host. Copying an equality uses the
earlier derivation with its whole context, its type and both endpoints. -/
theorem ContextPrefix.transport {h : Host} {small large : KVal} {Γ Δ : List LocalDecl}
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {s : Lean.DefinitionSafety} {x y A : Expr}
    (initial : ContextPrefix small large)
    (source : Read.ctx h small = some Γ) (target : Read.ctx h large = some Δ)
    (checked : TypedDefEq ext pg E eqs U s Γ x y A) : TypedDefEq ext pg E eqs U s Δ x y A := by
  obtain ⟨before, after, earlier, rfl⟩ := initial.decode target
  obtain rfl := Option.some.inj (source.symm.trans earlier)
  exact checked.along_prefix ⟨after, rfl⟩

/-- An unrelated outer declaration is allowed. Replacing the nearest
declaration is refused even when the tail of the context is identical. -/
theorem prefix_shadow {d e : KVal} (different : d ≠ e) (outer : KVal) :
    ContextPrefix (.spine "lds.cons" [d, .atom "lds.nil"]) (.spine "lds.cons" [d, outer]) ∧
    ¬ ContextPrefix (.spine "lds.cons" [d, .atom "lds.nil"]) (.spine "lds.cons" [e, outer]) := by
  refine ⟨.cons d (.nil _), ?_⟩
  intro bad
  simp only [KVal.spine, List.foldl_cons, List.foldl_nil] at bad
  cases bad
  exact different rfl

#print axioms KVal.ListPrefix.decode
#print axioms KVal.ListPrefix.trans
#print axioms KVal.ListPrefix.encode_iff
#print axioms ContextPrefix.transport
#print axioms prefix_shadow

end Mettapedia.Languages.Lean.KernelModule
