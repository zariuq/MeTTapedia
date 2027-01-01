module

public import Mettapedia.Languages.Lean.Spec.ModuleProofRightsRun

/-!
# Resolving the statement of a theorem in a client

An imported theorem is established in the environment of its provider.
The client's statement may mention fewer names than its proof. A change
of a helper used only by the proof need not give the statement a fresh
identity. A change of a projection label in the statement can.

The criterion below concerns the statement. A body request is governed
separately by the provider and the reader's permission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Links

open _root_.Lean (Name)

/-- Names affected by a change of spelling. The owner of a projection
is part of its syntax even though it is not a constant occurrence. -/
def references : Expr → List Name
  | .const n _ => [n]
  | .proj n _ obj => n :: references obj
  | .app f x | .lam f x | .forallE f x => references f ++ references x
  | .letE t v b => references t ++ references v ++ references b
  | .bvar .. | .sort .. | .lit .. => []

variable {f g : Name → Name} {c x y : ConstInfo}

theorem resolve_iff (e : Expr) :
    e.rename f = e.rename g ↔ ∀ n ∈ references e, f n = g n := by
  induction e <;> simp_all [references, Expr.rename, List.mem_append, or_imp,
    forall_and, List.mem_cons]

/-- Only changed references need entries. The reference order is
fixed by the statement, independently of any traversal of the proof. -/
def changed (names : List Name) (f : Name → Name) : List (Name × Name) :=
  names.filterMap fun n => if f n = n then none else some (n, f n)

theorem found {n m : Name} {names : List Name} :
    (n,m) ∈ changed names f ↔ n ∈ names ∧ f n ≠ n ∧ f n = m := by
  simp only [changed, List.mem_filterMap]
  constructor
  · rintro ⟨x, mem, hit⟩
    split at hit
    · contradiction
    · next ne =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨mem, ne, rfl⟩
  · rintro ⟨mem, ne, rfl⟩
    exact ⟨n, mem, by simp [ne]⟩

theorem read_unchanged {names : List Name} (same : changed names f = changed names g) :
    ∀ n ∈ names, f n = g n := by
  intro n mem
  by_cases fixed : f n = n
  · by_cases kept : g n = n
    · exact fixed.trans kept.symm
    have read : (n,g n) ∈ changed names g := found.mpr ⟨mem,kept,rfl⟩
    rw [← same] at read
    exact (found.mp read).2.2
  · have read : (n,f n) ∈ changed names f := found.mpr ⟨mem,fixed,rfl⟩
    rw [same] at read
    exact (found.mp read).2.2.symm

theorem equal_iff (names : List Name) :
    changed names f = changed names g ↔ ∀ n ∈ names, f n = g n := by
  refine ⟨read_unchanged, ?_⟩
  induction names with
  | nil => intro _; rfl
  | cons n rest ih =>
    intro h
    have tail := ih (fun m mem => h m (List.mem_cons_of_mem _ mem))
    unfold changed at tail ⊢
    rw [List.filterMap_cons, List.filterMap_cons, h n List.mem_cons_self, tail]

theorem statement_source (a : Presents c x) : header x = header c := by
  cases a <;> simp [header, statement, ConstInfo.isPartial, ConstInfo.isUnsafe,
    ConstInfo.uvars, ConstInfo.type, ConstInfo.name]

theorem key_iff (a : Presents c x) (b : Presents c y) :
    (header x).rename f = (header y).rename g ↔
      f c.name = g c.name ∧ changed (references c.type) f = changed (references c.type) g := by
  rw [statement_source a, statement_source b, equal_iff, ← resolve_iff]
  simp [header, statement, ConstInfo.rename]

/-- The permission to give two clients the same statement does not
authorize rechecking the provider's proof with their private names. -/
theorem private_helper (n m : Name) (ty : Expr)
    (same : f n = g n) (inType : ∀ i ∈ references ty, f i = g i) (different : f m ≠ g m) :
    let th := ConstInfo.thmInfo n 0 ty (.const m [])
    (header th).rename f = (header th).rename g ∧ th.rename f ≠ th.rename g := by
  intro th
  constructor
  · exact (key_iff (.full th) (.full th)).mpr ⟨same, (equal_iff _).mpr inType⟩
  · simp [th, ConstInfo.rename, Expr.rename, different]

theorem projection_owner {n : Name} (different : f n ≠ g n) :
    (Expr.proj n 0 (.bvar 0)).rename f ≠ (Expr.proj n 0 (.bvar 0)).rename g := by
  simp [Expr.rename, different]

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Links
