module

public import Mettapedia.Languages.Lean.Spec.DisplayedMethods
public import Mettapedia.Languages.Lean.Spec.RecursorApplication
public import Mettapedia.Languages.Lean.Spec.ProjectionFree

/-!
# Using an installed recursor at its displayed signature

At the declaration's generic levels, the field conversion gives the
result directly. At caller levels an unchanged field list needs only
the public signature, even when the universe substitution would not
preserve an earlier projection test. A nontrivial conversion can also
be moved when that substitution preserves the required guards.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.DisplayedRecursor

open Expr Lean4Lean Revision
open Recursors (Policy)
open RecursorApplication (Installed)
open CanonicalRecursion (display)
open MotiveSpecialization (arguments)
open _root_.Lean (DefinitionSafety)
open TelescopeComparison (Related)

variable {d : InductDecl} {t : Theory} {r : Layout.Request} {p : Policy}
    {U i : Nat} {xs ys : List VLevel} {m n : VLevel}

theorem generic (stage : Installed t r p) (inside : i < r.d.ntypes) :
    Derives t (p.arity r.d) r.safety []
      (RecursorApplication.name r.d p i) (RecursorApplication.name r.d p i)
      (p.signature (display r.d) i) := by
  obtain ⟨_,types⟩ := DisplayedMethods.signature stage.toData inside p
  exact .defeqDF (.symm types) (stage.at_name inside)

theorem direct (stage : Installed t r p) (inside : i < r.d.ntypes)
    (wf : ∀ l ∈ xs, l.WF U) (right : ∀ l ∈ ys, l.WF U) (size : xs.length = p.arity r.d)
    (equal : List.Forall₂ (· ≈ ·) xs ys) (Γ : List LocalDecl) :
    Derives t U r.safety Γ (.const (r.d.recNameOf i) xs) (.const (r.d.recNameOf i) ys)
      ((p.signature r.d i).instL xs) := by
  have allowed : constAllowed r.safety (p.record r.d r.isUnsafe i) := by
    unfold Policy.record Layout.Request.safety
    cases r.isUnsafe <;> simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]
  have atType := List.getElem?_eq_getElem (show i < r.d.types.length from inside)
  exact .constDF (stage.read i inside) allowed (MethodConclusion.levels stage.toData atType p)
    wf right size equal

/-- Test the actual constructor rows, independently of whether
they come from a public or a copied member. -/
def Canonical (d : InductDecl) := ∀ i c, (i,c) ∈ d.ctors →
  c.fields.map Field.type = ConstructorTelescopes.domains d 0 c.fields

theorem canonical (d : InductDecl) : Canonical (display d) := CanonicalRecursion.at_fields d

theorem fields {k : Nat} {fs : List Field}
    (ok : fs.map Field.type = ConstructorTelescopes.domains d k fs) :
    CanonicalRecursion.fields d k fs = fs := by
  induction fs generalizing k with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,ConstructorTelescopes.domains,List.cons.injEq] at ok
    rw [CanonicalRecursion.fields,← ok.1,ih ok.2]

theorem fixed (ok : Canonical d) : display d = d := by
  have unchanged : d.types.map (CanonicalRecursion.family d) = d.types.map id := by
    apply List.map_congr_left
    intro ty mem
    obtain ⟨i,present⟩ := List.mem_iff_getElem?.mp mem
    have same : ty.ctors.map (CanonicalRecursion.constructor d) = ty.ctors.map id := by
      apply List.map_congr_left
      intro c atCtor
      have entry := InductDecl.mem_ctors.mpr ⟨ty,present,atCtor⟩
      rw [CanonicalRecursion.constructor,fields (ok i c entry)]
      rfl
    rw [CanonicalRecursion.family,same,List.map_id]
    rfl
  rw [display,unchanged,List.map_id]

theorem criterion : Canonical d ↔ display d = d :=
  ⟨fixed,fun eq => eq ▸ canonical d⟩

inductive CanUse (t : Theory) (d : InductDecl) (p : Policy) (xs : List VLevel) : Prop
  | same : Canonical d → CanUse t d p xs
  | preserves : LevelRenaming.Permitted t (p.arity d) xs → CanUse t d p xs

theorem strict (rule : t.guard = .strictNeverZero) : CanUse t d p xs := by
  apply CanUse.preserves
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [rule]
  exact fun a _ h => projGuardStable_strict xs a h

theorem inactive (quiet : ProjectionFree.Inactive t) : CanUse t d p xs := by
  apply CanUse.preserves
  intro _ _ _ _ _ _ _ _ _ _ _ seen enabled
  exact (quiet seen enabled).elim

theorem specialize (stage : Installed t r p) (inside : i < r.d.ntypes)
    (wf : ∀ l ∈ xs, l.WF U) (right : ∀ l ∈ ys, l.WF U) (size : xs.length = p.arity r.d)
    (equal : List.Forall₂ (· ≈ ·) xs ys)
    (ok : CanUse t r.d p xs) :
    Derives t U r.safety [] (.const (r.d.recNameOf i) xs) (.const (r.d.recNameOf i) ys)
      ((p.signature (display r.d) i).instL xs) := by
  have called := direct stage inside wf right size equal []
  cases ok with
  | same unchanged => rw [fixed unchanged]; exact called
  | preserves stable =>
    obtain ⟨_,dom⟩ := DisplayedMethods.signature stage.toData inside p
    have changed := LevelRenaming.specialize stable wf dom
    exact .defeqDF (.symm changed) called

theorem well_formed (d : InductDecl) (p : Policy) (wf : m.WF d.uvars) :
    ∀ l ∈ arguments d p m, l.WF d.uvars := by
  intro l mem
  rw [arguments] at mem
  split at mem
  · rcases List.mem_cons.mp mem with rfl | earlier
    · exact wf
    · exact VLevel.params_wf earlier
  · exact VLevel.params_wf mem

theorem small (off : p.large = false) : CanUse t d p (arguments d p m) := by
  apply CanUse.preserves
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [arguments,Policy.arity,off,ite_eq_right (by decide),ite_eq_right (by decide)]
  intro a wf
  rw [VLevel.inst_id wf]
  exact id

theorem targets (d : InductDecl) (p : Policy) :
    List.Forall₂ (· ≈ ·) (arguments d p m) (arguments d p n) ↔ (p.large = true → m ≈ n) := by
  unfold arguments
  split
  · constructor
    · intro rel _
      cases rel with | cons h _ => exact h
    · exact fun h => .cons (h (by assumption)) (forall₂_equiv_refl _)
  · exact iff_of_true (forall₂_equiv_refl _) (fun h => absurd h (by assumption))

theorem at_target (stage : Installed t r p) (inside : i < r.d.ntypes)
    (wf : m.WF r.d.uvars) (right : n.WF r.d.uvars) (equal : p.large = true → m ≈ n)
    (ok : CanUse t r.d p (arguments r.d p m)) :
    let cs := arguments r.d p m
    let x := Expr.const (r.d.recNameOf i) cs
    let y := Expr.const (r.d.recNameOf i) (arguments r.d p n)
    Derives t r.d.uvars r.safety [] x y ((p.signature (display r.d) i).instL cs) :=
  specialize stage inside (well_formed _ _ wf) (well_formed _ _ right)
    (MotiveSpecialization.count _ _ _) ((targets _ _).mpr equal) ok

end Mettapedia.Languages.Lean.Spec.DisplayedRecursor
