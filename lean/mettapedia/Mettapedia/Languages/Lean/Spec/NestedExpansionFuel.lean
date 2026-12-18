module

public import Mettapedia.Languages.Lean.Spec.NestedQueueFuel
public import Mettapedia.Languages.Lean.Spec.NestedRealization

/-!
# A successful nested expansion is independent of the search bound
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

variable {E : Env} {src : InductDecl} {ext : Bool} {safety : Lean.DefinitionSafety}
  {eqL : List Equation} {pg : ProjGuardPolicy}
  {f g : Nat} {p : Expansion}

namespace Fuel

theorem sorts_le (le : f ≤ g) :
    Block.SortOracle.Le (Check.sortOf ext pg E eqL safety f) (Check.sortOf ext pg E eqL safety g) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact Check.sortOf_le f k

theorem whnf_le (le : f ≤ g) (Γ : List Expr) (e : Expr) :
    (Check.run ext pg E eqL [] src.uvars safety f (.whnfTy (Γ.map .cdecl) e)).Le
      (Check.run ext pg E eqL [] src.uvars safety g (.whnfTy (Γ.map .cdecl) e)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact Check.run_le f k _

theorem deepWhnfField_le {w₁ w₂ : List Expr → Expr → Check.Res Expr}
    (hw : ∀ Γ e, (w₁ Γ e).Le (w₂ Γ e)) (le : f ≤ g) (Γ : List Expr) (A : Expr) :
    (deepWhnfField w₁ f Γ A).Le (deepWhnfField w₂ g Γ A) := by
  induction f generalizing g Γ A with
  | zero => exact Check.Res.out_le _
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [deepWhnfField]
      exact Check.Res.bind_le (hw Γ A) fun A' => by
        cases A' with
        | forallE D B =>
          exact Check.Res.map_le (ih (Nat.le_of_succ_le_succ le) _ _)
        | _ => exact .refl _

variable {so so' : Block.SortOracle} {w₁ w₂ : List Expr → Expr → Check.Res Expr}
  {names : List Name} {rs : List Request}

theorem classify_le (hw : ∀ Γ e, (w₁ Γ e).Le (w₂ Γ e)) (le : f ≤ g)
    (k : Nat) (Γ : List Expr) (A : Expr) :
    Refines (classify src names w₁ f k Γ A) (classify src names w₂ g k Γ A) := by
  unfold classify
  split
  · rcases deepWhnfField_le hw le Γ (consumeTypeAnnotations A) with hOut | hEq
    · rw [hOut]
      exact .inr (.inl rfl)
    · rw [hEq]
      exact .refl _
  · exact .refl _

theorem fields_le (more : so.Le so') (hw : ∀ Γ e, (w₁ Γ e).Le (w₂ Γ e)) (le : f ≤ g)
    (k : Nat) (Γ ds : List Expr) :
    Refines (readFields src names so w₁ f k Γ ds) (readFields src names so' w₂ g k Γ ds) := by
  induction ds generalizing k Γ with
  | nil => exact .refl _
  | cons A ds ih =>
    rw [readFields, readFields]
    apply Refines.bind (classify_le hw le k Γ A)
    intro kind
    rcases more src.uvars Γ (consumeTypeAnnotations A) with unresolved | eq
    · rw [unresolved]
      exact .inr (.inl rfl)
    · rw [eq]
      split
      · exact (ih (k+1) (consumeTypeAnnotations A :: Γ)).bind fun _ => .refl _
      · exact .refl _

theorem ctor_le (more : so.Le so') (hw : ∀ Γ e, (w₁ Γ e).Le (w₂ Γ e)) (le : f ≤ g)
    (r : Row) (t : Telescope) :
    Refines (readCtor E src rs names so w₁ f r t) (readCtor E src rs names so' w₂ g r t) := by
  unfold readCtor
  apply Refines.bind (.refl _)
  intro body
  split
  · simp only
    split
    · exact (fields_le more hw le _ _ _).bind fun _ => .refl _
    · exact .refl _
  · exact .refl _

theorem row_le (more : so.Le so') (hw : ∀ Γ e, (w₁ Γ e).Le (w₂ Γ e)) (le : f ≤ g) (r : Row) :
    Refines (readRow E src rs names so w₁ f r) (readRow E src rs names so' w₂ g r) :=
  (Refines.mapM (ctor_le more hw le r) r.ctors).bind fun _ => .refl _

end Fuel

/-- More fuel can only change a queue timeout or an unsupported or
unfinished field inference. A successful declaration, its copy table,
and all definite failures persist exactly. -/
theorem expand_le (le : f ≤ g) :
    Fuel.Refines (expand E f src ext safety eqL pg) (expand E g src ext safety eqL pg) := by
  unfold expand
  split
  · apply Fuel.Refines.bind (Fuel.gather_le le)
    intro rs
    apply Fuel.Refines.bind (.refl _)
    intro ds
    exact (Fuel.Refines.mapM (Fuel.row_le (Fuel.sorts_le le) (Fuel.whnf_le le) le) _).bind
      fun _ => .refl _
  · exact .refl _

theorem expand_mono (le : f ≤ g) (ok : expand E f src ext safety eqL pg = .ok p) :
    expand E g src ext safety eqL pg = .ok p := by
  have stable := expand_le (E := E) (src := src) (ext := ext) (safety := safety) (eqL := eqL) (pg := pg) le
  rw [ok] at stable
  rcases stable with h | h | h
  · contradiction
  · contradiction
  · exact h.symm

theorem expand_refusal_mono {err : Error} (le : f ≤ g)
    (fail : expand E f src ext safety eqL pg = .error err)
    (queue : err ≠ .exhausted) (inference : err ≠ .inference) :
    expand E g src ext safety eqL pg = .error err := by
  have stable := expand_le (E := E) (src := src) (ext := ext) (safety := safety) (eqL := eqL) (pg := pg) le
  rw [fail] at stable
  rcases stable with h | h | h
  · exact False.elim (queue (Except.error.inj h))
  · exact False.elim (inference (Except.error.inj h))
  · exact h.symm

theorem expand_unique {q : Expansion} (first : expand E f src ext safety eqL pg = .ok p)
    (second : expand E g src ext safety eqL pg = .ok q) : p = q := by
  rcases Nat.le_total f g with le | le
  · exact Except.ok.inj ((expand_mono le first).symm.trans second)
  · exact Except.ok.inj (first.symm.trans (expand_mono le second))

end Mettapedia.Languages.Lean.Spec.Nested
