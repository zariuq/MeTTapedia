module

public import Mettapedia.Languages.Lean.Spec.ProductRecovery

/-!
# Mapping checked premises into the temporary header environment

First specialize levels, keeping their given order. Then substitute
the already typed family meanings. The same operations apply to
expressions, earlier dependent locals, telescopes and arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

open Expr

variable {decl : InductDecl} {source before terms args : List Expr}

structure Realization (E : Env) (eqs : Equation → Prop) (decl : InductDecl) : Prop
    extends Headers E eqs decl where
  members : ∀ t ∈ decl.types, Block.TypeWF (Local E eqs) (Block.InEnvOf E eqs .safe) decl t

theorem Realization.assignment (ready : Realization E eqs decl) :
    Filling (Nested.headers E decl) eqs decl.uvars decl.params.reverse (locals decl) (values decl) :=
  ready.filling ready.members

def region (decl : InductDecl) (before : List Expr) :=
  under (values decl) before ++ decl.params.reverse

structure Layout (decl : InductDecl) (ls : List VLevel) (source before : List Expr) : Prop where
  levels : ∀ l ∈ ls, l.WF decl.uvars
  rows : source.map (Expr.instL ls) = before ++ locals decl ++ decl.params.reverse

theorem Layout.deeper (read : Layout decl ls source before) (es : List Expr) :
    Layout decl ls (es.reverse ++ source) ((es.map (Expr.instL ls)).reverse ++ before) := by
  refine ⟨read.levels,?_⟩
  rw [List.map_append,List.map_reverse,read.rows]
  simp only [List.append_assoc]

theorem region_deeper (decl : InductDecl) (before : List Expr) (ls : List VLevel) (es : List Expr) :
    region decl ((es.map (Expr.instL ls)).reverse ++ before) =
      (recoverDomains decl ls before.length es).reverse ++ region decl before := by
  simp only [region,under_telescope,List.append_assoc,recoverDomains]

theorem region_length (decl : InductDecl) (before : List Expr) :
    (region decl before).length - decl.nparams = before.length := by
  simp [region,InductDecl.nparams]

theorem Layout.map (read : Layout decl ls source before)
    (ready : Realization E eqs decl)
    (typed : (Local E eqs) U source x y A) :
    (Local (Nested.headers E decl) eqs) decl.uvars (region decl before)
      (recoverAt decl ls before.length x) (recoverAt decl ls before.length y)
      (recoverAt decl ls before.length A) := by
  have special := TypedDefEq.instL_strict read.levels typed
  have same : (source.map LocalDecl.cdecl).map (LocalDecl.instL ls) =
      (before ++ locals decl ++ decl.params.reverse).map LocalDecl.cdecl := by
    rw [← read.rows,List.map_map,List.map_map]
    rfl
  rw [same] at special
  exact ready.assignment.substitute (before := before) ready.closed
    (special.envMono ready.unused.headers_le.lookup (fun _ known => known))

theorem Layout.mapDomain (read : Layout decl ls source before)
    (ready : Realization E eqs decl)
    (typed : (Local E eqs) U source x y (.sort u)) :
    (Local (Nested.headers E decl) eqs) decl.uvars (region decl before)
      (recoverAt decl ls before.length x) (recoverAt decl ls before.length y)
      (.sort (u.inst ls)) :=
  read.map ready typed

theorem Layout.telescope (read : Layout decl ls source before)
    (ready : Realization E eqs decl)
    (typed : (Local E eqs).TelWF U source terms) :
    (Local (Nested.headers E decl) eqs).TelWF decl.uvars (region decl before)
      (recoverDomains decl ls before.length terms) := by
  induction terms generalizing source before with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨⟨u,first⟩,remaining⟩ := typed
    have next : Layout decl ls (x::source) (x.instL ls :: before) := by
      exact read.deeper [x]
    exact ⟨⟨_,read.mapDomain ready first⟩,ih next remaining⟩

theorem map_instantiate (terms : List Expr) (ls : List VLevel) (a : Expr) (k : Nat) :
    (instTel a k terms).map (Expr.instL ls) =
      instTel (a.instL ls) k (terms.map (Expr.instL ls)) := by
  induction terms generalizing k with
  | nil => rfl
  | cons _ _ ih => rw [instTel_cons,List.map_cons,List.map_cons,instTel_cons,instL_inst,ih]

theorem Layout.arguments (read : Layout decl ls source before)
    (ready : Realization E eqs decl)
    (typed : (Local E eqs).ArgsWF U source args terms) :
    (Local (Nested.headers E decl) eqs).ArgsWF decl.uvars (region decl before)
      (args.map (recoverAt decl ls before.length)) (recoverDomains decl ls before.length terms) := by
  induction args generalizing terms with
  | nil => cases terms with
    | nil => trivial
    | cons => cases typed
  | cons a rest ih =>
    cases terms with
    | nil => cases typed
    | cons T terms =>
      have first := read.map ready typed.1
      have tail := ih typed.2
      unfold recoverDomains at tail
      rw [map_instantiate] at tail
      have same := consume (terms.map (Expr.instL ls)) (values decl) (a.instL ls) before.length 0
      rw [Nat.add_zero] at same
      rw [same] at tail
      exact ⟨first,tail⟩

end Mettapedia.Languages.Lean.Spec.ProductFormation
