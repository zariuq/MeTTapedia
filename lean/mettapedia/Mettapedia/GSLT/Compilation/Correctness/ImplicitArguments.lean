module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference

/-!
# Shared object binders of a schematic parameter

A parameter without a written spine can use the enclosing object
variables common to its occurrences. Scopes are innermost first, so
the common outer telescope is the longest common suffix. Its sorts
are read after the proposed assignments have been supplied. Fresh
hypotheses and local members are not implicit arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ImplicitArguments

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open List

section
variable {α : Type} [DecidableEq α]

def meet : List α → List α → List α
  | x :: xs, y :: ys => if x = y then x :: meet xs ys else []
  | _, _ => []

theorem prefix_iff (xs ys zs : List α) :
    zs <+: meet xs ys ↔ zs <+: xs ∧ zs <+: ys := by
  induction xs generalizing ys zs with
  | nil => cases zs <;> simp [meet]
  | cons x xs ih =>
    cases ys with
    | nil => cases zs <;> simp [meet]
    | cons y ys =>
      cases zs with
      | nil => simp
      | cons z zs =>
        by_cases eq : x = y
        · subst y
          simp [meet,ih,and_assoc,and_left_comm]
        · simp only [meet,ite_eq_right eq,prefix_nil,cons_prefix_cons]
          constructor
          · intro bad; cases bad
          · rintro ⟨⟨rfl,_⟩,⟨rfl,_⟩⟩
            contradiction

def shared (xs ys : List α) : List α := (meet xs.reverse ys.reverse).reverse

theorem suffix_iff (xs ys zs : List α) :
    zs <:+ shared xs ys ↔ zs <:+ xs ∧ zs <:+ ys := by
  rw [← reverse_prefix,shared,reverse_reverse,prefix_iff,reverse_prefix,reverse_prefix]

def outer : List (List α) → List α
  | [] => []
  | first :: rest => rest.foldl shared first

theorem universal (first : List α) (rest : List (List α)) (bs : List α) :
    bs <:+ outer (first :: rest) ↔ ∀ Γ ∈ first :: rest, bs <:+ Γ := by
  simp only [outer]
  induction rest generalizing first with
  | nil => simp
  | cons Γ rest ih =>
    rw [foldl_cons,ih]
    simp only [forall_mem_cons,suffix_iff,and_assoc]

theorem supported {xs : List (List α)} {Γ : List α} (member : Γ ∈ xs) :
    outer xs <:+ Γ := by
  cases xs with
  | nil => contradiction
  | cons first rest => exact (universal _ _ _).mp suffix_rfl _ member

omit [DecidableEq α] in
/-- A position in the common suffix is read under the additional
intervening binders, from the end of the actual local telescope. -/
theorem projection {Γ bs : List α} (visible : bs <:+ Γ) (i : Fin bs.length) :
    Γ[Γ.length - bs.length + i.val]? = some (bs.get i) := by
  obtain ⟨pre,rfl⟩ := visible
  simp

structure Telescope (α : Type) where
  home : List α
  parameters : List α
  includes : parameters <:+ home

/-- A one-way rule first takes the actual input occurrence. Free
parameters of an undirected law have a symmetric binding interface. -/
def bindAt (source : Option (List α)) (uses : List (List α)) : Telescope α :=
  match source with
  | none => ⟨outer uses,outer uses,suffix_rfl⟩
  | some Γ => ⟨Γ,outer (Γ :: uses),supported mem_cons_self⟩

theorem outer_perm {xs ys : List (List α)} (order : xs.Perm ys) : outer xs = outer ys := by
  have moves : ∀ {xs ys : List (List α)}, xs.Perm ys → outer xs <:+ outer ys := by
    intro xs ys h
    cases ys with
    | nil => rw [List.Perm.eq_nil h]
    | cons Γ rest => exact (universal _ _ _).mpr fun _ mem => supported (h.mem_iff.mpr mem)
  exact (moves order).eq_of_length_le (moves order.symm).length_le

theorem exchange (left right : List (List α)) :
    bindAt none (left ++ right) = bindAt none (right ++ left) := by
  simp only [bindAt,outer_perm (List.perm_append_comm (l₁ := left) (l₂ := right))]

theorem first (Γ : List α) (uses : List (List α)) :
    (bindAt (some Γ) uses).home = Γ ∧ ∀ bs,
      bs <:+ (bindAt (some Γ) uses).parameters ↔ bs <:+ Γ ∧ ∀ Δ ∈ uses, bs <:+ Δ :=
  ⟨rfl,fun _ => (universal _ _ _).trans forall_mem_cons⟩

theorem readAt {s : Option (List α)} {xs : List (List α)} {Γ : List α} (member : Γ ∈ xs) :
    (bindAt s xs).parameters <:+ Γ := by
  cases s with
  | none => exact supported member
  | some Γ => exact supported (mem_cons_of_mem _ member)

end

variable {H : Sorts} {V : Type} [DecidableEq V]

abbrev Readings (H : Sorts) (V : Type) := List (String × List (Ty H V))
abbrev Captures (H : Sorts) (V : Type) := List (String × Telescope (Ty H V))

structure Sites (H : Sorts) (V : Type) where
  inputs : Readings H V
  all : Readings H V

def readList (ts : List (Ty H V)) (seen : List (String × List (Unification.Open H V))) :
    Option (Readings H V) :=
  seen.mapM fun pair => do
    let bs ← pair.2.mapM (fun t => Unification.close? (Unification.apply (SortInference.assignment ts) t))
    return (pair.1,bs)

def readScopes (p : SortInference.Problem H V) (ts : List (Ty H V)) :
    Option (Sites H V) := do
  return ⟨← readList ts p.sourceScopes,← readList ts p.objectScopes⟩

def scopes (uses : Sites H V) (x : String) : List (List (Ty H V)) :=
  (uses.all.filter (fun key => key.1 == x)).map Prod.snd

def bindName (uses : Sites H V) (x : String) : Telescope (Ty H V) :=
  bindAt (uses.inputs.lookup x) (scopes uses x)

def table (uses : Sites H V) (ctx : List (String × Ty H V)) : Captures H V :=
  ctx.map fun entry => (entry.1,bindName uses entry.1)

theorem lookup (uses : Sites H V) {ctx : List (String × Ty H V)} {x t}
    (known : (x,t) ∈ ctx) :
    (table uses ctx).lookup x = some (bindName uses x) := by
  unfold table
  induction ctx with
  | nil => contradiction
  | cons entry rest ih =>
    obtain ⟨y,a⟩ := entry
    by_cases same : x = y
    · simp [same]
    · have kept := ih ((List.mem_cons.mp known).resolve_left (fun h => same (Prod.mk.inj h).1))
      have ne : (x == y) = false := by simp [same]
      simpa only [List.map_cons,List.lookup,ne] using kept

theorem inferred_at (uses : Sites H V) {x Γ}
    (seen : (x,Γ) ∈ uses.all) :
    (bindName uses x).parameters <:+ Γ :=
  readAt <| List.mem_map.mpr ⟨(x,Γ),List.mem_filter.mpr ⟨seen,by simp⟩,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.ImplicitArguments
