module

public import Mettapedia.Machines.DelayedServices

/-!
# Releasing unreferenced closure slots

The environment remains indexed by binder position. An unused slot
may be cleared, but deleting it would shift the outer variables. The
read set must account for both execution and readback, including
annotations retained by the latter. An application splits that set
between its function and argument. Entering a binder shifts the live
outer indices by one. A pending stack has a separate environment for
each argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed

variable {α : Type} [SizeOf α] {L : Language α}

/-- A conservative test for references to environment slots. -/
structure Support (L : Language α) where
  reads : α → Nat → Bool
  var {e i} : L.view e = .var i → reads e i
  fn {e f x i} : L.view e = .app f x → reads f i → reads e i
  arg {e f x i} : L.view e = .app f x → reads x i → reads e i
  binder {e b i} : L.view e = .lam b → reads b (i+1) → reads e i
  value {e x b i} : L.view e = .letE x b → reads x i → reads e i
  body {e x b i} : L.view e = .letE x b → reads b (i+1) → reads e i
  fill {e : α} {xs ys : List α} : xs.length = ys.length →
    (∀ i, reads e i → xs[i]? = ys[i]?) → L.fill xs 0 e = L.fill ys 0 e

namespace Support

variable (S : Support L)

/-- Slots that cannot be observed are deliberately unconstrained. -/
inductive Related : Closure α → Closure α → Prop
  | save {e : α} {xs ys : List (Closure α)} :
      xs.length = ys.length →
      (∀ i, S.reads e i → ∀ (a : i < xs.length) (b : i < ys.length), Related xs[i] ys[i]) →
      Related (.save e xs) (.save e ys)

def Paired (a b : State α) : Prop :=
  S.Related a.focus b.focus ∧ List.Forall₂ S.Related a.stack b.stack

/-- The blank value stands for a cleared reference at an unchanged
binder index. Its contents cannot be observed. -/
def compact (blank : α) : Closure α → Closure α
  | .save e xs => .save e (List.ofFn fun i : Fin xs.length =>
      if S.reads e i then compact blank xs[i.val] else pack blank)
termination_by c => sizeOf c
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem (l := xs) i.isLt)
  rw [Closure.save.sizeOf_spec]
  omega

def collect (blank : α) (a : State α) : State α :=
  ⟨S.compact blank a.focus,a.stack.map (S.compact blank)⟩

theorem compact_eq (blank : α) (c : Closure α) : S.Related c (S.compact blank c) := by
  cases c with
  | save e xs =>
    rw [compact]
    refine .save List.length_ofFn.symm ?_
    intro i used a b
    rw [List.getElem_ofFn,ite_eq_left used]
    exact compact_eq blank xs[i]
termination_by sizeOf c
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem (l := xs) a)
  rw [Closure.save.sizeOf_spec]
  omega

theorem collected (blank : α) (a : State α) : S.Paired a (S.collect blank a) := by
  refine ⟨S.compact_eq _ _,?_⟩
  change List.Forall₂ S.Related a.stack (a.stack.map (S.compact blank))
  induction a.stack with
  | nil => exact .nil
  | cons c _ ih => exact .cons (S.compact_eq _ c) ih

variable {S} {c d : Closure α} {a b : State α}

theorem Related.read (h : S.Related c d) : L.read c = L.read d := by
  have len (xs : List (Closure α)) : (L.values xs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [Language.values,List.length_cons,ih,List.length_cons]
  induction h with
  | @save e xs ys size _ ih =>
    rw [Language.read,Language.read]
    apply S.fill (by rw [len,len,size])
    intro i used
    rw [Language.get_value,Language.get_value]
    by_cases active : i < xs.length
    · have also : i < ys.length := by omega
      rw [List.getElem?_eq_getElem active,List.getElem?_eq_getElem also,
        Option.map_some,Option.map_some,ih i used active also]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem Paired.readback (h : S.Paired a b) : L.readback a = L.readback b := by
  have stack : L.values a.stack = L.values b.stack := by
    have coupled := h.2
    generalize a.stack = xs, b.stack = ys at coupled ⊢
    induction coupled with
    | nil => rfl
    | cons rel _ ih => rw [Language.values,Language.values,rel.read,ih]
  rw [Language.readback,Language.readback,h.1.read,stack]

theorem Related.canonical (h : S.Related c d) (blank : α) :
    S.compact blank c = S.compact blank d := by
  induction h with
  | @save e xs ys size _ ih =>
    rw [compact,compact]
    congr 1
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_ofFn,List.getElem?_ofFn]
    by_cases bound : i < xs.length
    · have also : i < ys.length := by omega
      rw [dite_eq_left bound,dite_eq_left also]
      by_cases used : S.reads e i
      · exact congrArg some (by simpa only [used,ite_true] using ih i used bound also)
      · simp [used]
    · simp [bound,show ¬ i < ys.length by omega]

theorem Paired.canonical (h : S.Paired a b) (blank : α) :
    S.collect blank a = S.collect blank b := by
  have same : a.stack.map (S.compact blank) = b.stack.map (S.compact blank) := by
    have coupled := h.2
    generalize a.stack = xs, b.stack = ys at coupled ⊢
    induction coupled with
    | nil => rfl
    | cons rel _ ih => rw [List.map_cons,List.map_cons,rel.canonical blank,ih]
  rw [collect,collect,h.1.canonical blank,same]

theorem idempotent (blank : α) (a : State α) :
    S.collect blank (S.collect blank a) = S.collect blank a :=
  ((S.collected blank a).canonical blank).symm

end Support

end Mettapedia.Machines.Delayed
