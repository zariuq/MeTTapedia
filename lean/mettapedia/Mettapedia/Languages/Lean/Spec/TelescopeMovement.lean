module

public import Mettapedia.Languages.Lean.Spec.LevelRenaming
public import Mettapedia.Languages.Lean.Spec.FamilyDomains
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyTerms

/-!
# Moving dependent arguments and binders together

A recursor binds parameters, motives, methods and a final argument.
A whole segment can be inserted under a dependent telescope. At each
position the domain and the supplied term must move by the same map.
The equalities here also apply to proof plans with later obligations
depending on earlier contributions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.TelescopeMovement

open Expr Lean4Lean Revision
open Block (Judgment)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {s : DefinitionSafety} {U i k n : Nat}
    {Γ Δ xs ys args : List Expr} {x y T : Expr} {d : InductDecl}

/-- Transform one term, keeping the local names at their positions. -/
theorem reindex (p : Recursors.Policy)
    (h : familyJ t s d.uvars Γ x y T) :
    familyJ t s (p.arity d) (Γ.map (p.liftLevels d))
      (p.liftLevels d x) (p.liftLevels d y) (p.liftLevels d T) := by
  have move := LevelRenaming.to_recursor (d := d) p h
  unfold familyJ
  rw [List.map_map] at move ⊢
  exact move

theorem reindex_domains (p : Recursors.Policy)
    (h : (familyJ t s).TelWF d.uvars Γ xs) :
    (familyJ t s).TelWF (p.arity d) (Γ.map (p.liftLevels d)) (xs.map (p.liftLevels d)) := by
  induction xs generalizing Γ with
  | nil => trivial
  | cons A xs ih =>
    obtain ⟨⟨u,first⟩,rest⟩ := h
    exact ⟨⟨u.inst (p.levels d),reindex (d := d) p first⟩,ih rest⟩

theorem map_instTel (us : List VLevel) (xs : List Expr) (x : Expr) (i : Nat) :
    (instTel x i xs).map (·.instL us) =
      instTel (x.instL us) i (xs.map (·.instL us)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons A xs ih => rw [instTel_cons,List.map_cons,List.map_cons,instTel_cons,instL_inst,ih]

theorem reindex_arguments (p : Recursors.Policy)
    (h : (familyJ t s).ArgsWF d.uvars Γ args xs) :
    (familyJ t s).ArgsWF (p.arity d) (Γ.map (p.liftLevels d))
      (args.map (p.liftLevels d)) (xs.map (p.liftLevels d)) := by
  induction args generalizing xs with
  | nil => cases xs with | nil => trivial | cons => cases h
  | cons a args ih =>
    cases xs with
    | nil => cases h
    | cons A xs =>
      obtain ⟨first,rest⟩ := h
      have tail := ih rest
      unfold Recursors.Policy.liftLevels at tail
      rw [map_instTel] at tail
      exact ⟨reindex (d := d) p first,tail⟩

theorem below (W : LiftCtx n k (Γ.map .cdecl) (Δ.map .cdecl)) (xs : List Expr) :
    LiftCtx n (k + xs.length) ((xs.reverse ++ Γ).map .cdecl)
      (((liftTel n k xs).reverse ++ Δ).map .cdecl) := by
  induction xs generalizing Γ Δ k with
  | nil => exact W
  | cons A xs ih =>
    rw [liftTel_cons,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,List.length_cons,show k+(xs.length+1) = k+1+xs.length by omega]
    exact ih (Γ := A :: Γ) (Δ := A.liftN n k :: Δ) (k := k+1) (W.succ (d := .cdecl A))

theorem insert (Γ Δ : List Expr) :
    LiftCtx Δ.length 0 (Γ.map .cdecl) ((Δ ++ Γ).map .cdecl) := by
  rw [List.map_append]
  exact .zero _ (List.length_map ..)

theorem shift_domains (closed : EnvClosed t.visible t.equations)
    (W : LiftCtx n k (Γ.map .cdecl) (Δ.map .cdecl))
    (h : (familyJ t s).TelWF U Γ xs) :
    (familyJ t s).TelWF U Δ (liftTel n k xs) := by
  induction xs generalizing Γ Δ k with
  | nil => trivial
  | cons A xs ih =>
    obtain ⟨⟨u,first⟩,rest⟩ := h
    exact ⟨⟨u,Derives.weakN closed first W⟩, ih (Γ := A::Γ) (Δ := A.liftN n k :: Δ)
      (k := k+1) (W.succ (d := .cdecl A)) rest⟩

theorem shift_inst (xs : List Expr) (a : Expr) (n k j : Nat) :
    liftTel n (k+j) (instTel a j xs) =
      instTel (a.liftN n k) j (liftTel n (k+j+1) xs) := by
  induction xs generalizing j with
  | nil => rfl
  | cons A xs ih =>
    simp only [liftTel_cons,instTel_cons,liftN_inst_hi]
    exact congrArg (List.cons _) (ih (j+1))

theorem shift_arguments (closed : EnvClosed t.visible t.equations)
    (W : LiftCtx n k (Γ.map .cdecl) (Δ.map .cdecl))
    (h : (familyJ t s).ArgsWF U Γ args xs) :
    (familyJ t s).ArgsWF U Δ (args.map (·.liftN n k)) (liftTel n k xs) := by
  induction args generalizing xs with
  | nil => cases xs with | nil => trivial | cons => cases h
  | cons x args ih =>
    cases xs with
    | nil => cases h
    | cons A xs =>
      obtain ⟨first,rest⟩ := h
      have tail := ih rest
      rw [show k = k + 0 from rfl,shift_inst] at tail
      exact ⟨Derives.weakN closed first W,tail⟩


variable {J : Judgment}

theorem count (h : J.ArgsWF U Γ args xs) : args.length = xs.length := by
  induction args generalizing xs with
  | nil => cases xs with | nil => rfl | cons => cases h
  | cons a args ih =>
    cases xs with
    | nil => cases h
    | cons A xs =>
      have tail := ih h.2
      rw [length_instTel] at tail
      exact congrArg Nat.succ tail

theorem inst_products (xs : List Expr) (T a : Expr) (j : Nat) :
    (forallTel xs T).inst a j = forallTel (instTel a j xs) (T.inst a (j+xs.length)) := by
  induction xs generalizing j with
  | nil => rfl
  | cons A xs ih =>
    rw [forallTel_cons,inst,ih,instTel_cons,forallTel_cons,List.length_cons,
      show j+1+xs.length = j+(xs.length+1) by omega]

theorem lift_products (xs : List Expr) (T : Expr) (n j : Nat) :
    (forallTel xs T).liftN n j = forallTel (liftTel n j xs) (T.liftN n (j+xs.length)) := by
  induction xs generalizing j with
  | nil => rfl
  | cons A xs ih =>
    rw [forallTel_cons,liftN,ih,liftTel_cons,forallTel_cons,List.length_cons,
      show j+1+xs.length = j+(xs.length+1) by omega]

/-- The order on the supplied arguments is the order of the binders.
At the first application all remaining binders are still in scope. -/
theorem apply_arguments (fn : familyJ t s U Γ x y (forallTel xs T))
    (h : (familyJ t s).ArgsWF U Γ args xs) :
    familyJ t s U Γ (x.appN args) (y.appN args) (T.substArgs args) := by
  induction args generalizing xs T x y with
  | nil => cases xs with | nil => exact fn | cons => cases h
  | cons a args ih =>
    cases xs with
    | nil => cases h
    | cons A xs =>
      obtain ⟨first,rest⟩ := h
      rw [forallTel_cons] at fn
      have applied := Derives.appDF fn first
      have length := count rest
      rw [length_instTel] at length
      rw [inst_products,Nat.zero_add,← length] at applied
      exact ih applied rest

theorem abstract_terms (tel : (familyJ t s).TelWF U Γ xs)
    (body : familyJ t s U (xs.reverse ++ Γ) x y T) :
    familyJ t s U Γ (lamTel xs x) (lamTel xs y) (forallTel xs T) := by
  induction xs generalizing Γ with
  | nil => exact body
  | cons A xs ih =>
    obtain ⟨⟨u,first⟩,rest⟩ := tel
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at body
    exact Derives.lamDF first (ih rest body)

/-- A list of types all in the same context may be bound in sequence.
Accounting for the preceding binders prevents accidental dependence. -/
theorem independent (closed : EnvClosed t.visible t.equations)
    (ok : ∀ A ∈ xs, (familyJ t s).IsType U Γ A) (prior : List Expr) :
    (familyJ t s).TelWF U (prior ++ Γ) (indepTel prior.length xs) := by
  induction xs generalizing prior with
  | nil => trivial
  | cons A xs ih =>
    obtain ⟨u,h⟩ := ok _ List.mem_cons_self
    exact ⟨⟨u,Derives.weakN closed h (insert Γ prior)⟩,
      ih (fun _ m => ok _ (List.mem_cons_of_mem _ m)) (A.liftN prior.length::prior)⟩

theorem reversed (xs prior : List Expr) :
    (indepTel prior.length xs).reverse ++ ProductFormation.independent prior =
      ProductFormation.independent (xs.reverse ++ prior) := by
  induction xs generalizing prior with
  | nil => rfl
  | cons a xs ih =>
    rw [indepTel_cons,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append]
    exact ih (a::prior)

theorem member (before base : List Expr) (atIndex : xs[i]? = some T) :
    LocalTyLookup ((before ++ (indepTel 0 xs).reverse ++ base).map .cdecl)
      (before.length + (xs.length-1-i)) (T.liftN (before.length+xs.length)) := by
  have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
  have found : xs.reverse[xs.length-1-i]? = some T := by
    rw [List.getElem?_reverse (by omega),show xs.length-1-(xs.length-1-i) = i by omega,atIndex]
  have entry := (ProductFormation.lookup (base := base) found).prepend (before.map .cdecl)
  have tail := reversed xs []
  rw [List.length_nil,ProductFormation.independent,List.append_nil,List.append_nil] at tail
  rw [List.append_assoc,tail,List.map_append]
  rw [List.length_map,List.length_reverse,liftN_liftN_merge T _ _ _ _ (by omega) (by omega),
    Nat.add_comm _ before.length,Nat.add_comm xs.length] at entry
  exact entry

end Mettapedia.Languages.Lean.Spec.TelescopeMovement
