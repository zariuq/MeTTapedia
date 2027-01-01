module

public import Mettapedia.Languages.Lean.Spec.KernelLevel

/-!
# Universe instances shared between walks

Structural substitution preserves the exact tree of maximum operations.
A container copy can rebuild maxima whose inputs changed. A third policy
from the typed specification rebuilds at parameter occurrences. These
operations have equivalent levels but may return different syntax.

The observation needed by a cache of raw terms is characterized first for
arbitrary level transformations, then for parameter substitution. All
indices here are relative to the declaration's parameter ordering.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelImages

open Lean4Lean

/-- Rebuild a maximum only when its pair of children changes. -/
def update (ls : List VLevel) : VLevel → VLevel
  | .zero => .zero
  | .param i => ls.getD i .zero
  | .succ u => .succ (update ls u)
  | .max a b =>
    let x := update ls a
    let y := update ls b
    if a = x ∧ b = y then .max a b else KernelLevel.mkMax x y
  | .imax a b =>
    let x := update ls a
    let y := update ls b
    if a = x ∧ b = y then .imax a b else KernelLevel.mkIMax x y

theorem update_equiv (ls : List VLevel) : ∀ u : VLevel, update ls u ≈ u.inst ls
  | .zero | .param _ => rfl
  | .succ u => VLevel.succ_congr (update_equiv ls u)
  | .max a b => by
    have same := VLevel.max_congr (update_equiv ls a) (update_equiv ls b)
    rw [update, VLevel.inst]
    split
    · rename_i h
      rw [← h.1, ← h.2] at same
      exact same
    · exact (VLevel.equiv_congr_left (KernelLevel.mkMax_equiv _ _)).mpr same
  | .imax a b => by
    have same := VLevel.imax_congr (update_equiv ls a) (update_equiv ls b)
    rw [update, VLevel.inst]
    split
    · rename_i h
      rw [← h.1, ← h.2] at same
      exact same
    · exact (VLevel.equiv_congr_left (KernelLevel.mkIMax_equiv _ _)).mpr same

inductive Policy where
  | structural
  | onChange
  | onParameter
  deriving DecidableEq

def Policy.act (mode : Policy) (ls : List VLevel) : VLevel → VLevel :=
  match mode with
  | .structural => VLevel.inst ls
  | .onChange => update ls
  | .onParameter => KernelLevel.inst ls

theorem Policy.equivalent (m : Policy) (ls : List VLevel) (u : VLevel) :
    m.act ls u ≈ u.inst ls := by
  cases m with
  | structural => rfl
  | onChange => exact update_equiv ls u
  | onParameter => exact KernelLevel.inst_equiv ls u

/-- All universe occurrences, without erasing any constant arguments. -/
def roots : Expr → List VLevel
  | .bvar _ | .lit _ => []
  | .sort u => [u]
  | .const _ us => us
  | .app a b | .lam a b | .forallE a b => roots a ++ roots b
  | .letE t v b => roots t ++ roots v ++ roots b
  | .proj _ _ x => roots x

def decorate (f : VLevel → VLevel) : Expr → Expr
  | .bvar i => .bvar i
  | .lit l => .lit l
  | .sort u => .sort (f u)
  | .const c ls => .const c (ls.map f)
  | .app a b => .app (decorate f a) (decorate f b)
  | .lam a b => .lam (decorate f a) (decorate f b)
  | .forallE a b => .forallE (decorate f a) (decorate f b)
  | .letE t v b => .letE (decorate f t) (decorate f v) (decorate f b)
  | .proj t i x => .proj t i (decorate f x)

theorem exact_roots (f g : VLevel → VLevel) (e : Expr) :
    decorate f e = decorate g e ↔ ∀ u ∈ roots e, f u = g u := by
  induction e <;> simp_all [decorate, roots, List.map_inj_left, or_imp, forall_and]

theorem structural (ls : List VLevel) (e : Expr) :
    decorate (.inst ls) e = e.instL ls := by
  induction e <;> simp_all [decorate, Expr.instL]

theorem onParameter (ls : List VLevel) (e : Expr) :
    decorate (KernelLevel.inst ls) e = e.instLK ls := by
  induction e <;> simp_all [decorate, Expr.instLK]

theorem carries_levels (m : Policy) (ls : List VLevel) :
    ∀ e : Expr, EqUpToLevels (decorate (m.act ls) e) (e.instL ls)
  | .bvar i => .bvar i
  | .lit l => .lit l
  | .sort u => .sort (m.equivalent ls u)
  | .const c us => by
    apply EqUpToLevels.const
    induction us with
    | nil => exact .nil
    | cons u us ih => exact .cons (m.equivalent ls u) ih
  | .app a b => .app (carries_levels m ls a) (carries_levels m ls b)
  | .lam a b => .lam (carries_levels m ls a) (carries_levels m ls b)
  | .forallE a b => .forallE (carries_levels m ls a) (carries_levels m ls b)
  | .letE t v b => .letE (carries_levels m ls t) (carries_levels m ls v) (carries_levels m ls b)
  | .proj t i x => .proj t i (carries_levels m ls x)

/-- A list suffices for specifying dependencies. Distinct slots can be
collected separately when counting information reads. -/
def uses : VLevel → List Nat
  | .zero => []
  | .param i => [i]
  | .succ u => uses u
  | .max a b | .imax a b => uses a ++ uses b

def slots (e : Expr) : List Nat := (roots e).flatMap uses

theorem level_iff (ls rs : List VLevel) (u : VLevel) :
    u.inst ls = u.inst rs ↔ ∀ i ∈ uses u, ls.getD i .zero = rs.getD i .zero := by
  induction u <;> simp_all [VLevel.inst, uses, or_imp, forall_and]

theorem by_slot (m : Policy) {ls rs : List VLevel} (u : VLevel)
    (same : ∀ i ∈ uses u, ls.getD i .zero = rs.getD i .zero) :
    m.act ls u = m.act rs u := by
  cases m with
  | structural => exact (level_iff ls rs u).mpr same
  | onParameter =>
    simp only [Policy.act]
    induction u <;> simp only [uses, List.forall_mem_append] at same <;>
      simp_all [KernelLevel.inst]
  | onChange =>
    simp only [Policy.act]
    induction u with
    | zero => rfl
    | param i => exact same i List.mem_cons_self
    | succ u ih => rw [update, update, ih same]
    | max a b ih jh | imax a b ih jh =>
      rw [uses, List.forall_mem_append] at same
      rw [update, update, ih same.1, jh same.2]

theorem exact_slots (ls rs : List VLevel) (e : Expr) :
    e.instL ls = e.instL rs ↔ ∀ i ∈ slots e, ls.getD i .zero = rs.getD i .zero := by
  rw [← structural, ← structural, exact_roots]
  simp only [level_iff, slots, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h i u hit used => h u hit i used, fun h u hit i used => h i u hit used⟩

theorem reuse (m : Policy) {ls rs : List VLevel} (e : Expr)
    (same : ∀ i ∈ slots e, ls.getD i .zero = rs.getD i .zero) :
    decorate (m.act ls) e = decorate (m.act rs) e := by
  apply (exact_roots _ _ _).mpr
  exact fun u hu => by_slot m u fun i used => same i (List.mem_flatMap.mpr ⟨u, hu, used⟩)

/-- An unchanged pair may nevertheless contain parameters. -/
theorem modes_differ_on_identity :
    update [.param 0] (.max .zero (.param 0)) = .max .zero (.param 0) ∧
    KernelLevel.inst [.param 0] (.max .zero (.param 0)) = .param 0 := by decide

theorem rebuild_matters :
    update [.zero] (.max .zero (.param 0)) = .zero ∧
    VLevel.inst [.zero] (.max .zero (.param 0)) = .max .zero .zero := by decide

theorem simplification_can_erase_a_read :
    update [.zero] (.imax (.param 0) .zero) = update [.succ .zero] (.imax (.param 0) .zero) ∧
    VLevel.inst [.zero] (.imax (.param 0) .zero) ≠
      VLevel.inst [.succ .zero] (.imax (.param 0) .zero) := by decide

end Mettapedia.Languages.Lean.Spec.LevelImages
