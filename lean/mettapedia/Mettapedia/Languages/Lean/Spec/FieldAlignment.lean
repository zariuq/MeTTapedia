module

public import Mettapedia.Languages.Lean.Spec.FieldTransport
public import Mettapedia.Languages.Lean.Spec.OuterContext
public import Mettapedia.Languages.Lean.Spec.Versions.Eta

/-!
# Comparing fields with different displayed domains

A declaration can present a recursive domain by a type equal to
the literal application of its family. Compare two telescopes at
each binder in the context of the declaration. Supply the same
parameters, then the very same earlier projections, on both sides.
No injectivity of products or uniqueness of typing is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FieldAlignment

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open Expr FieldGuard ProjectionWalk
open ProjectionFormation (Domains weaken substitute)
open ProjectionBeta (arguments)

variable {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety}
    {Γ Δ Ξ : List LocalDecl} {k i n : Nat} {s t a b x y v z : Expr}
    {owner : Name} {r : Check.StructRec} {levels ls us : List VLevel}
    {params indices : List Expr} {l : VLevel}

/-- Only the prefix of fields is compared. The final result is
outside the observations of a projection. -/
inductive Aligned (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Expr → List VLevel → Prop
  | stop {Γ a b : _} : Aligned E eqs safety Γ a b []
  | next {Γ a b x y u us : _} :
    Instances E eqs safety Γ a b (.sort u) →
    Aligned E eqs safety (.cdecl a :: Γ) x y us →
    Aligned E eqs safety Γ (.forallE a x) (.forallE b y) (u :: us)

theorem Aligned.formed (h : Aligned E eqs safety Γ s t levels) :
    Domains E eqs safety Γ s levels := by
  induction h with
  | stop => exact .stop
  | next domain _ ih =>
    exact .next (fun U ls good => .trans (domain U ls good) (.symm (domain U ls good))) ih

theorem Aligned.plug (closed : EnvClosed E eqs) (arg : Instances E eqs safety Γ v v a)
    (h : Aligned E eqs safety Δ s t levels) (map : InstCtx Γ (.cdecl a) v k Δ Ξ) :
    Aligned E eqs safety Ξ (s.inst v k) (t.inst v k) levels := by
  induction h generalizing Ξ k with
  | stop => exact .stop
  | next domain _ ih =>
    exact .next (substitute closed arg map domain) (ih (InstCtx.succ map))

theorem Aligned.lift (closed : EnvClosed E eqs)
    (h : Aligned E eqs safety Γ s t levels) (map : LiftCtx n k Γ Δ) :
    Aligned E eqs safety Δ (s.liftN n k) (t.liftN n k) levels := by
  induction h generalizing Δ k with
  | stop => exact .stop
  | next domain _ ih => exact .next (weaken closed domain map) (ih (LiftCtx.succ map))

/-- The suffix can first be checked under a common intermediate
type. Insert the actual binder and supply it at the converted type. -/
theorem Aligned.change (closed : EnvClosed E eqs)
    (conversion : Instances E eqs safety Γ a b (.sort l))
    (h : Aligned E eqs safety (.cdecl b :: Γ) s t levels) :
    Aligned E eqs safety (.cdecl a :: Γ) s t levels := by
  have shift : LiftCtx 1 1 (.cdecl b :: Γ) (.cdecl b.lift :: .cdecl a :: Γ) :=
    LiftCtx.succ (d := .cdecl b) LiftCtx.one
  have typed : Instances E eqs safety (.cdecl a :: Γ) (.bvar 0) (.bvar 0) b.lift := by
    have lifted := weaken closed conversion (LiftCtx.one (d := .cdecl a))
    exact fun U ls good => .defeqDF (lifted U ls good) (.bvar (LocalTyLookup.instL ls .zeroC))
  have next := (h.lift closed shift).plug closed typed .zero
  rwa [inst_self_lift s 0,inst_self_lift t 0] at next

theorem Aligned.outer (h : Aligned E eqs safety Γ s t levels) (Δ : List LocalDecl) :
    Aligned E eqs safety (Γ ++ Δ) s t levels := by
  induction h with
  | stop => exact .stop
  | next domain _ ih =>
    refine .next ?_ ih
    intro U ls good
    rw [List.map_append]
    exact (domain U ls good).append _

theorem Aligned.at_levels (h : Aligned E eqs safety Γ s t levels) (ls : List VLevel) :
    Aligned E eqs safety (Γ.map (LocalDecl.instL ls)) (s.instL ls) (t.instL ls)
      (levels.map (VLevel.inst ls)) := by
  induction h with
  | stop => exact .stop
  | next domain _ ih => exact .next (ProjectionFormation.at_levels domain ls) ih

theorem Aligned.supply (closed : EnvClosed E eqs)
    (h : Aligned E eqs safety Γ s t (us ++ levels))
    (left : Through (arguments E eqs safety Γ) k s params x)
    (right : Parameters t params y) (count : us.length = params.length) :
    Aligned E eqs safety Γ x y levels := by
  induction left generalizing us t y with
  | stop =>
    obtain rfl := List.eq_nil_of_length_eq_zero count
    cases right
    exact h
  | enter typed _ ih =>
    cases us with
    | nil => cases count
    | cons l us =>
      cases h with
      | next _ rest =>
        cases right with
        | apply after =>
          exact ih (rest.plug closed typed .zero) after (Nat.succ.inj count)

theorem Aligned.opened (closed : EnvClosed E eqs) (h : Aligned E eqs safety [] s t (us ++ levels))
    (left : Through (arguments E eqs safety Γ) k (s.instL ls) params x)
    (right : Parameters (t.instL ls) params y) (count : us.length = params.length) :
    Aligned E eqs safety Γ x y (levels.map (VLevel.inst ls)) := by
  have all := (h.at_levels ls).outer Γ
  rw [List.map_append] at all
  exact all.supply closed left right (by rw [List.length_map,count])


variable {test : Expr → Prop}

/-- At each step select the earlier field in the original declaration
before continuing. This justifies the substitution into the relation
even if the other spelling makes a different use of the binder. -/
theorem compare (closed : EnvClosed E eqs)
    (record : Check.structRec? E owner = some r)
    (np : params.length = r.nP) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU)
    (typed : Instances E eqs safety Γ
      ((Expr.const owner ls).appN (params ++ indices))
      ((Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (obj : Instances E eqs safety Γ x y ((Expr.const owner ls).appN (params ++ indices)))
    (args : Parameters (r.ctorTy.instL ls) params s)
    (same : Aligned E eqs safety Γ s t levels)
    (bound : ∀ u ∈ levels, Pointwise (r.lT.inst ls) u)
    (size : levels.length = r.nF) (within : n < r.nF)
    (read : Select test owner x 0 n t z) :
    ∃ a u, Reads (Allowed E eqs safety Γ (r.lT.inst ls)) owner x params n
      (r.ctorTy.instL ls) a ∧ Instances E eqs safety Γ a z (.sort u) := by
  let P := Allowed E eqs safety Γ (r.lT.inst ls)
  have go : ∀ (i : Nat) (ws : List VLevel) (left right : Expr),
      Aligned E eqs safety Γ left right ws →
      (∀ u ∈ ws, Pointwise (r.lT.inst ls) u) → i + ws.length = r.nF →
      (∀ j a, Select P owner x i j left a → Select P owner x 0 j s a) →
      Select test owner x i n right z →
      ∃ a u, Reads P owner x params n (r.ctorTy.instL ls) a ∧
        Instances E eqs safety Γ a z (.sort u) := by
    intro i ws
    induction ws generalizing i with
    | nil =>
      intro left right _ _ len _ step
      have := step.le
      simp only [List.length_nil] at len
      omega
    | cons u ws ih =>
      intro left right rel allowed len returnTo step
      cases rel with
      | @next _ a b a' b' _ _ eq tail =>
        have ok : P a := allowed_iff.mpr ⟨u,allowed _ List.mem_cons_self,
          fun U vs good => .trans (eq U vs good) (.symm (eq U vs good))⟩
        have atPos := returnTo _ _ (.here ok)
        cases step with
        | here _ => exact ⟨a,u,⟨_,args,atPos⟩,eq⟩
        | later _ rest =>
          have before := rest.le
          have sameObj : Instances E eqs safety Γ x x ((Expr.const owner ls).appN (params ++ indices)) :=
            fun U vs good => .trans (obj U vs good) (.symm (obj U vs good))
          have field := project (n := i) record (by omega) np ni ti ci ctorScope typed sameObj
            ⟨s,args,atPos⟩
          exact ih (i+1) _ _ (tail.plug closed field .zero)
            (fun v mem => allowed _ (List.mem_cons_of_mem _ mem))
            (by simp only [List.length_cons] at len; omega)
            (fun _ _ more => returnTo _ _ (.later (fun _ => ok) more)) rest
  exact go 0 levels _ _ same bound (by simpa) (fun _ _ p => p) read


end Mettapedia.Languages.Lean.Spec.FieldAlignment
