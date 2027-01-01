module

public import Mettapedia.Languages.Lean.Spec.Infer
public import Mettapedia.Languages.Lean.Spec.ExpressionSupport
public import Mettapedia.Languages.Lean.Spec.OpenContexts

/-!
# Inference below unused binders

Inserting declarations commutes with the *function* computing a type.
This includes failure at any fixed search depth. The stronger observation
needed to share an answer across siblings is the type opened in the outer
environment. The number of discarded binders can then vary.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

variable {Γ Δ : List LocalDecl} {n k : Nat}

open OpenTerms

theorem localTy?_lift (W : LiftCtx n k Γ Δ) (i : Nat) :
    localTy? Δ (liftVar n i k) = (localTy? Γ i).map (·.liftN n k) := by
  simpa only [lift_eq_ren] using (insertion W).type i

theorem localTy?_prepend (i : Nat) (ds : List LocalDecl) :
    localTy? (ds ++ Γ) (i + ds.length) = (localTy? Γ i).map (·.liftN ds.length) := by
  simpa only [liftVar_base'] using localTy?_lift (Γ := Γ) (.zero ds rfl) i

variable {ρ : Nat → Nat}

private theorem rename_test (t : Option Expr) (A : Expr) (h : Function.Injective ρ) :
    t.map (ren ρ) = some (ren ρ A) ↔ t = some A := by
  cases t with
  | none => simp
  | some B =>
    simp only [Option.map_some, Option.some.injEq]
    exact (ren_injective h).eq_iff

variable {ext : Bool} {E : Env} {U : Nat} {safety : DefinitionSafety}

/-- Only the types of global constants must be closed. No typing or
conversion hypothesis on the inserted local declarations is needed. -/
theorem infer_ren
    (hglobal : ∀ {c ci}, E.lookup c = some ci → ci.type.ClosedN 0)
    (W : Embeds ρ Γ Δ) (fuel : Nat) (e : Expr) :
    infer ext E U safety fuel Δ (ren ρ e) =
      (infer ext E U safety fuel Γ e).map (ren ρ) := by
  induction fuel generalizing e Γ Δ ρ with
  | zero => rfl
  | succ fuel ih =>
    cases e with
    | bvar i => exact W.type i
    | sort u =>
      simp only [OpenTerms.sort, infer]
      split <;> rfl
    | const c ls =>
      simp only [OpenTerms.const, infer]
      split
      · next ci hit =>
        split
        · exact congrArg some (closed ρ ((hglobal hit).instL ls)).symm
        · rfl
      · rfl
    | app f a =>
      simp only [OpenTerms.app, infer, ih W]
      cases infer ext E U safety fuel Γ f with
      | none => rfl
      | some ty =>
        cases ty <;> try rfl
        simp only [Option.map_some, pi, rename_test _ _ W.inj]
        split <;> simp only [Option.map_some, Option.map_none, ren_inst]
    | lam A b =>
      have body := ih (W.binder A) b
      simp only [OpenTerms.lam, infer, ih W, body]
      cases infer ext E U safety fuel Γ A with
      | none => rfl
      | some ty =>
        cases ty <;> try rfl
        cases infer ext E U safety fuel (.cdecl A :: Γ) b <;>
          simp only [Option.map_none, Option.map_some, OpenTerms.sort, pi]
    | forallE A b =>
      have body := ih (W.binder A) b
      simp only [pi, infer, ih W, body]
      cases infer ext E U safety fuel Γ A with
      | none => rfl
      | some ty =>
        cases ty <;> try rfl
        cases infer ext E U safety fuel (.cdecl A :: Γ) b with
        | none => rfl
        | some ty => cases ty <;> rfl
    | letE A v b =>
      have body := ih (W.definition A v) b
      simp only [OpenTerms.letE, infer, ih W, body]
      split
      · cases infer ext E U safety fuel Γ A with
        | none => rfl
        | some ty =>
          cases ty <;> try rfl
          simp only [Option.map_some, OpenTerms.sort, rename_test _ _ W.inj]
          split
          · cases infer ext E U safety fuel (.ldecl A v :: Γ) b <;>
              simp only [Option.map_some, Option.map_none, ren_inst]
          · rfl
      · rfl
    | lit l =>
      have test (t C : Expr) (ht : t.ClosedN 0) (hc : C.ClosedN 0) :
          infer ext E U safety fuel Δ t = some C ↔ infer ext E U safety fuel Γ t = some C := by
        have h := ih W t
        rw [closed ρ ht] at h
        rw [h]
        simpa only [closed ρ hc] using
          rename_test (infer ext E U safety fuel Γ t) C W.inj
      cases l with
      | natVal i =>
        simp only [OpenTerms.lit, infer, test _ (.const natName []) (natLitToConstructor_closed i 0) (by trivial)]
        split
        · split <;> rfl
        · rfl
      | strVal s =>
        simp only [OpenTerms.lit, infer, test _ (.const stringName []) (strLitToConstructor_closed s 0) (by trivial)]
        split
        · split <;> rfl
        · rfl
    | proj => rfl

theorem infer_lift
    (closed : ∀ {c ci}, E.lookup c = some ci → ci.type.ClosedN 0)
    (W : LiftCtx n k Γ Δ) (fuel : Nat) (e : Expr) :
    infer ext E U safety fuel Δ (e.liftN n k) =
      (infer ext E U safety fuel Γ e).map (·.liftN n k) := by
  simpa only [lift_eq_ren] using infer_ren (ext := ext) (U := U) (safety := safety)
    closed (insertion W) fuel e

/-- Raw contexts and positions can differ. The operands and answer are
compared in the shared vocabulary of the two assignments. -/
theorem infer_named {r : Registry} {τ : Nat → Nat} {e f : Expr}
    (hglobal : ∀ {c ci}, E.lookup c = some ci → ci.type.ClosedN 0)
    (left : Assigned r Γ ρ) (right : Assigned r Δ τ)
    (same : ren ρ e = ren τ f) (fuel : Nat) :
    (infer ext E U safety fuel Γ e).map (ren ρ) =
      (infer ext E U safety fuel Δ f).map (ren τ) := by
  rw [← infer_ren hglobal left.embedding, ← infer_ren hglobal right.embedding, same]

/-! ## Sharing a synthesized answer -/

variable {e A : Expr} {fuel : Nat} {eqs : Equation → Prop}

/-- An inferred result cannot introduce a reference to a skipped inner binder.
This would be false with an arbitrary type obtained by conversion. -/
theorem infer_skips (H : EnvClosed E eqs) (ds : List LocalDecl)
    (unused : e.Skips 0 ds.length)
    (ok : infer ext E U safety fuel (ds ++ Γ) e = some A) :
    A.Skips 0 ds.length := by
  obtain ⟨a, rfl⟩ := (skips_iff_lift ..).mp unused
  rw [infer_lift H.type_closed (.zero ds rfl)] at ok
  obtain ⟨B, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact (skips_iff_lift ..).mpr ⟨B, rfl⟩

/-- Two sibling scopes share the actual computed answer, including failure.
Both use the same search depth and the same external theory. -/
theorem infer_siblings (H : EnvClosed E eqs) (ds es : List LocalDecl)
    (same : ds.length = es.length) (unused : e.Skips 0 ds.length) :
    infer ext E U safety fuel (ds ++ Γ) e = infer ext E U safety fuel (es ++ Γ) e := by
  obtain ⟨a, rfl⟩ := (skips_iff_lift ..).mp unused
  rw [infer_lift H.type_closed (.zero ds rfl), infer_lift H.type_closed (.zero es same.symm)]

/-- Return a type in stable coordinates. The first entry of `images` is the
image of the innermost binder. The type is opened only on success. -/
def openedType (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety) (fuel : Nat)
    (Γ : List LocalDecl) (images : List Expr) (e : Expr) : Option Expr :=
  (infer ext E U safety fuel Γ e).map (·.substAll images 0)

/-- Removing skipped frames and their images requires no shift of the
already opened answer. Images of remaining frames must be stable. -/
theorem openedType_insert (H : EnvClosed E eqs) (ds : List LocalDecl)
    (inner outer : List Expr) (len : inner.length = ds.length) :
    openedType ext E U safety fuel (ds ++ Γ) (inner ++ outer) (e.liftN ds.length) =
      openedType ext E U safety fuel Γ outer e := by
  unfold openedType
  rw [infer_lift H.type_closed (.zero ds rfl)]
  cases infer ext E U safety fuel Γ e with
  | none => rfl
  | some B =>
    simp only [Option.map_some, ← len, substAll_prepend]

theorem openedType_siblings (H : EnvClosed E eqs) (ds es : List LocalDecl)
    (same : ds.length = es.length) (unused : e.Skips 0 ds.length)
    (xs ys ρ : List Expr) (left : xs.length = ds.length) (right : ys.length = es.length) :
    openedType ext E U safety fuel (ds ++ Γ) (xs ++ ρ) e =
      openedType ext E U safety fuel (es ++ Γ) (ys ++ ρ) e := by
  obtain ⟨a, rfl⟩ := (skips_iff_lift ..).mp unused
  rw [openedType_insert H ds xs ρ left, same, openedType_insert H es ys ρ right]

/-- A closed input can cross scopes of different lengths, with no restriction
on the values of the dropped images. -/
theorem openedType_closed (H : EnvClosed E eqs) (closed : e.ClosedN 0)
    (images : List Expr) (len : images.length = Γ.length) :
    openedType ext E U safety fuel Γ images e = infer ext E U safety fuel [] e := by
  have eq := openedType_insert (Γ := []) (e := e) (ext := ext) (safety := safety)
    (U := U) (fuel := fuel) H Γ images [] len
  rw [closed.liftN_eq (Nat.le_refl _), List.append_nil, List.append_nil] at eq
  simpa [openedType, substAll_nil, liftN_zero] using eq

/-! ## Separating observations -/

/-- The same syntax in siblings can name different variables. -/
theorem raw_sibling_fails :
    infer ext E U safety 1 [.cdecl (.sort .zero)] (.bvar 0) ≠
      infer ext E U safety 1 [.cdecl (.sort (.succ .zero))] (.bvar 0) := by
  intro h
  cases h

/-- A checked type of a closed expression can mention an inner variable.
Here `Prop` has the type `(fun _ : Prop => Type) x` by beta conversion. -/
theorem checked_type_can_escape (pg : ProjGuardPolicy) :
    ∃ B, TypedHasType ext pg E eqs U safety [.cdecl (.sort .zero)] (.sort .zero) B ∧
      B.hasLooseBVar 0 = true := by
  refine ⟨.app (.lam (.sort .zero) (.sort (.succ .zero))) (.bvar 0), ?_, rfl⟩
  apply TypedDefEq.defeqDF (A := .sort (.succ .zero)) (u := .succ (.succ .zero))
  · exact .symm (.beta (B := .sort (.succ (.succ .zero))) (.sortDF trivial trivial rfl)
        (.bvar .zeroC))
  · exact .sortDF trivial trivial rfl

end Mettapedia.Languages.Lean.Spec
