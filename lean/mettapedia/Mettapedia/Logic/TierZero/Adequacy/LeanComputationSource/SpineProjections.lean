module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineFields

/-!
# Field formation in a permission-sensitive theory

The field domains are checked once under their binders. Apply each
earlier projection to the remaining telescope at its actual dependent
type. The resulting path supplies every test made by the selection
rules as well as the field arguments used in reconstruction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionWalk (Parameters Through Guard Select fields)
open TypedProjection (Typed Allowed Row)
open RecordEta (typeOf)
open Check (StructRec)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

namespace TypedSpine

inductive Fields (t : Theory) (U : Nat) (s : DefinitionSafety) (l : VLevel) :
    List LocalDecl → Expr → Nat → Prop
  | stop {Γ C} : Fields t U s l Γ C 0
  | next {Γ A B n} :
      Allowed t U s Γ l A → Fields t U s l (.cdecl A :: Γ) B n →
      Fields t U s l Γ (.forallE A B) (n+1)

def Checked (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (l : VLevel) : Guard :=
  fun _ x a _ => Allowed t U s Γ l a ∧ Revision.Derives t U s Γ x x a

variable {t : Theory} {U i j k n : Nat} {s : DefinitionSafety} {Γ Δ Ξ : List LocalDecl}
    {x y z v T A B C : Expr} {ps is ds xs : List Expr} {owner : Name}
    {ls : List VLevel} {r : StructRec} {l : VLevel}

theorem Fields.supply (formed : Fields t U s l Δ C n) (closed : EnvClosed t.visible t.equations)
    (arg : Revision.Derives t U s Γ v v A) (bind : InstCtx Γ (.cdecl A) v k Δ Ξ) :
    Fields t U s l Ξ (C.inst v k) n := by
  induction formed generalizing k Ξ with
  | stop => exact .stop
  | next permit _ ih =>
    obtain ⟨u,wf,typed,guard⟩ := permit
    exact .next ⟨u,wf,typed.supply closed (d := .cdecl A) arg bind,guard⟩ (ih bind.succ)

theorem projections (closed : EnvClosed t.visible t.equations)
    (row : Row t U s Γ owner r ls ps is) (grant : t.allow Features.projections owner)
    (obj : Revision.Derives t U s Γ x x (typeOf owner ls (ps ++ is)))
    (args : Parameters (r.ctorTy.instL ls) ps C)
    (formed : Fields t U s (r.lT.inst ls) Γ C r.nF) :
    ∃ z, Through (Checked t U s Γ (r.lT.inst ls)) 0 C (fields owner x 0 r.nF) z := by
  let test := Allowed t U s Γ (r.lT.inst ls)
  have go : ∀ n j T, Fields t U s (r.lT.inst ls) Γ T n → j + n = r.nF →
      (∀ i A, Select test owner x j i T A → Select test owner x 0 i C A) →
      ∃ z, Through (Checked t U s Γ (r.lT.inst ls)) j T (fields owner x j n) z := by
    intro n
    induction n with
    | zero => intro j T _ _ _; exact ⟨_,.stop⟩
    | succ n ih =>
      intro j T typed length extend
      cases typed with
      | @next _ a b _ permit more =>
        have here := extend _ _ (.here permit)
        have projected := row.project grant (i := j) (by omega) obj ⟨_,args,here⟩
        have next := more.supply closed projected .zero
        obtain ⟨z,tail⟩ := ih (j+1) _ next (by omega)
          (fun _ _ read => extend _ _ (.later (fun _ => permit) read))
        rw [fields,List.range'_succ,List.map_cons]
        exact ⟨z,.enter ⟨permit,projected⟩ tail⟩
  exact go r.nF 0 C formed (Nat.zero_add _) (fun _ _ read => read)

theorem checked (path : Through (Checked t U s Γ l) i C (fields owner x i n) z)
    (prior : Parameters C (fields owner x i j) (.forallE A B)) (inside : j < n) :
    Allowed t U s Γ l A := by
  induction n generalizing i j C with
  | zero => cases inside
  | succ n ih =>
    rw [fields,List.range'_succ,List.map_cons] at path
    cases path with
    | enter permit tail =>
      cases j with
      | zero => cases prior; exact permit.1
      | succ j =>
        rw [fields,List.range'_succ,List.map_cons] at prior
        cases prior with
        | apply rest => exact ih tail rest (Nat.lt_of_succ_lt_succ inside)

theorem typed (path : Through (Checked t U s Γ l) i C xs z) :
    Through (Typed t U s Γ) j C xs z := by
  induction path generalizing j with
  | stop => exact .stop
  | enter permit _ ih => exact .enter permit.2 ih

theorem terminal (size : xs.length = ds.length)
    (path : Parameters (Expr.forallTel ds (T.liftN ds.length)) xs z) : z = T := by
  induction xs generalizing ds with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp size.symm
    rw [List.length_nil,Expr.liftN_zero] at path
    cases path
    rfl
  | cons x xs ih =>
    cases ds with
    | nil => cases size
    | cons d ds =>
      rw [Expr.forallTel_cons,List.length_cons] at path
      cases path with
      | apply tail =>
        rw [ProjectionSpelling.specialize,Nat.zero_add,
          Expr.inst_liftN_gap T x ds.length 0 ds.length (Nat.zero_le _) (by omega)] at tail
        apply ih (ds := Expr.instTel x 0 ds)
        · rw [Expr.length_instTel]; exact Nat.succ.inj size
        · rwa [Expr.length_instTel]

theorem reconstruction (closed : EnvClosed t.visible t.equations)
    (row : Row t U s Γ owner r ls ps []) (grant : t.allow Features.projections owner)
    (obj : Revision.Derives t U s Γ x x (typeOf owner ls ps))
    (args : Through (Typed t U s Γ) 0 (r.ctorTy.instL ls) ps C)
    (formed : Fields t U s (r.lT.inst ls) Γ C r.nF)
    (result : ∃ ds : List Expr, ds.length = r.nF ∧
      C = Expr.forallTel ds ((typeOf owner ls ps).liftN ds.length)) :
    Through (Typed t U s Γ) 0 (r.ctorTy.instL ls)
      (ps ++ fields owner x 0 r.nF) (typeOf owner ls ps) := by
  obtain ⟨z,path⟩ := projections closed row grant (by rwa [List.append_nil])
    (ReadbackApplications.forget args) formed
  obtain ⟨ds,count,equality⟩ := result
  have ends := ReadbackApplications.forget path
  rw [equality] at ends
  obtain rfl := terminal (by rw [fields,List.length_map,List.length_range',count]) ends
  exact ProjectionWalk.split.mpr ⟨_,args,typed path⟩

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
