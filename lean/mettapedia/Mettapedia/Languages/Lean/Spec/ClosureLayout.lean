module

public import Mettapedia.Languages.Lean.Spec.ClosureSupport
public import Init.Data.List.Nat.Pairwise

/-!
# Compact closure keys

Number each distinct surrounding variable by its place in the occurrence
list, ignoring the order in which the caller allocated its locals. This
identifies closures across changes of environment length and arbitrary
renumberings injective on the live positions. The values can themselves
be delayed. An environment of values is only read at the selected slots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures

open NatWeakHead OpenTerms

variable {V : Type} {ρ : Nat → Nat}

def Separates (xs : List Nat) (ρ : Nat → Nat) :=
  ∀ i ∈ xs, ∀ j ∈ xs, ρ i = ρ j → i = j

theorem separate_keys {e : Expr} (one : Separates (slots e) ρ) :
    slots (ren ρ e) = (slots e).map ρ := by
  rw [slots,uses_ren]
  simp only [slots,Separates,List.mem_dedup] at one ⊢
  let xs := uses e
  change (xs.map ρ).dedup = xs.dedup.map ρ
  change ∀ i ∈ xs, ∀ j ∈ xs, ρ i = ρ j → i = j at one
  clear_value xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons]
    have tail := ih (fun a ha b hb => one a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    by_cases repeated : i ∈ xs
    · rw [List.dedup_cons_of_mem repeated,List.dedup_cons_of_mem (List.mem_map_of_mem repeated),tail]
    have fresh : ρ i ∉ xs.map ρ := by
      intro dup
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp dup
      obtain rfl := one j (List.mem_cons_of_mem _ hj) i List.mem_cons_self eq
      contradiction
    rw [List.dedup_cons_of_notMem repeated,List.dedup_cons_of_notMem fresh,tail,List.map_cons]

def position (xs : List Nat) (i : Nat) := xs.idxOf i

theorem position_separates (xs : List Nat) : Separates xs (position xs) := by
  intro i hi j hj eq
  have look := congrArg (fun k => xs[k]?) eq
  simpa only [position,List.getElem?_idxOf hi,List.getElem?_idxOf hj,Option.some.injEq] using look

theorem position_map {xs : List Nat} (one : Separates xs ρ) {i : Nat} (used : i ∈ xs) :
    position (xs.map ρ) (ρ i) = position xs i := by
  unfold position
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons]
    by_cases same : j = i
    · simp [same]
    have distinct : ρ j ≠ ρ i := fun eq => same (one _ List.mem_cons_self i used eq)
    have h := ih (fun a ha b hb => one a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      ((List.mem_cons.mp used).resolve_left (Ne.symm same))
    simp [distinct,same,h]

def body (e : Expr) := ren (position (slots e)) e

theorem dense (e : Expr) : slots (body e) = List.range (slots e).length := by
  rw [body,separate_keys (position_separates _)]
  apply List.ext_getElem
  · simp
  · intro j h _
    rw [List.getElem_map,List.getElem_range]
    exact (distinct e).idxOf_getElem _ _

theorem same_body (e : Expr) (one : Separates (slots e) ρ) :
    body (ren ρ e) = body e := by
  unfold body
  rw [separate_keys one,compose]
  apply (read_iff ..).mpr
  intro i used
  exact congrArg Expr.bvar (position_map one ((member ..).mpr used))

structure Closure (V : Type) where
  code : Expr
  row : List V

def capture (e : Expr) (env : Nat → V) : Closure V :=
  ⟨body e,(slots e).map env⟩

/-- On the live positions, even arbitrary renumbering has no effect
on the entire closure, including the comparison key. -/
theorem key_iff (e : Expr) (one : Separates (slots e) ρ) (left right : Nat → V) :
    capture (ren ρ e) right = capture e left ↔
      ∀ i, e.hasLooseBVar i = true → right (ρ i) = left i := by
  simp only [capture,Closure.mk.injEq,same_body _ one,true_and,separate_keys one,
    List.map_map,List.map_inj_left,member,Function.comp_apply]

def lookup (row : List Expr) (delta : Nat) : Subst :=
  fun i => row[i]?.getD (.bvar (i-row.length+delta))

def Closure.read (draw : V → Expr) (c : Closure V) : Expr :=
  esubst (lookup (c.row.map draw) 0) c.code

theorem read_capture (draw : V → Expr) (e : Expr) (env : Nat → V) :
    (capture e env).read draw = esubst (draw ∘ env) e := by
  apply (retarget e (position (slots e)) (draw ∘ env)
    (lookup (((slots e).map env).map draw) 0)).mpr
  intro i used
  have live := (member e i).mpr used
  simp only [position,lookup,List.getElem?_map,List.getElem?_idxOf live,
    Option.map_some,Option.getD_some,Function.comp_apply]

theorem read_key_iff (draw : V → Expr) (exactKeys : Function.Injective draw)
    (e : Expr) (one : Separates (slots e) ρ) (left right : Nat → V) :
    (capture (ren ρ e) right).read draw = (capture e left).read draw ↔
      capture (ren ρ e) right = capture e left := by
  simp only [read_capture,retarget,key_iff _ one,Function.comp_apply,exactKeys.eq_iff]

end Mettapedia.Languages.Lean.Spec.Closures
