module

public import Mettapedia.Languages.Lean.Spec.Versions.ExternalReads
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedSupport

/-!
# Transport of mutually recursive definitions

A block can refer to an earlier declaration in its domains and to
every member of its own block in its bodies. Only the former class of
names needs a source outside the block. The test for availability of
each new name is separate from the test for the continued validity of
the earlier reads. The policy may change between the two libraries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Evidence Theory
open _root_.Lean (DefinitionSafety)

variable {t u : Theory} {p q : AxiomPolicy} {s : DefinitionSafety} {U fuel : Nat}
    {defs : List MutualDef} {eqL : List Equation}

theorem Evidence.Supports.members {α : Type} {ds : List α} {R : α → Theory → Prop}
    (each : ∀ d ∈ ds, Supports t s (R d)) :
    Supports t s (fun u => ∀ d ∈ ds, R d u) := by
  induction ds with
  | nil => exact .pure fun _ _ _ mem => nomatch mem
  | cons d ds rest =>
    have head := each d List.mem_cons_self
    have tail := rest fun x m => each x (List.mem_cons_of_mem _ m)
    apply (head.both tail).map
    intro u _ all x m
    rcases List.mem_cons.mp m with rfl | m
    · exact all.1
    · exact all.2 x m

/-- Permission attached to a value follows the same projection sites
as its storage rule, including under local definitions. -/
theorem Theory.permitted_support (s : DefinitionSafety) (x : Expr) (ok : t.permitted x) :
    Supports t s (fun u => u.permitted x = true) := by
  induction x with
  | app _ _ a b | forallE _ _ a b | letE _ _ _ _ a b =>
    rw [permitted, Bool.and_eq_true] at ok
    apply ((a ok.1).both (b ok.2)).map
    intro u _ both
    rwa [permitted, Bool.and_eq_true]
  | lam _ _ _ b =>
    apply (b (by simpa only [permitted] using ok)).map
    intro u _ body
    rwa [permitted]
  | proj n _ _ a =>
    rw [permitted, Bool.and_eq_true] at ok
    have yes : Supports t s (fun u => Holds u s (.project n)) := .single ok.1
    apply (yes.both (a ok.2)).map
    intro u _ both
    rw [permitted, Bool.and_eq_true]
    exact both
  | _ => exact .pure fun _ _ => rfl

namespace Mutual

/-- The outstanding tests after the positive observations have been
validated. The mode still applies to a block consisting of one member. -/
structure Available (p : AxiomPolicy) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (defs : List MutualDef) : Prop where
  unsafeMode : s = .unsafe → p.allowUnsafe = true
  partialMode : s = .partial → p.allowPartial = true
  free : ∀ ci ∈ mutualInfos U s defs, t.env.lookup ci.name = none

theorem available (ok : Mutual p t U s defs) : Available p t U s defs :=
  ⟨ok.allowUnsafe, ok.allowPartial, ok.fresh⟩

private theorem component (h : Mutual p t U s defs) (ok : Valid t)
    {d : MutualDef} (m : d ∈ defs) :
    Supports t s (fun u =>
      u.permitted d.value = true ∧
      Derives u U s [] d.type d.type (.sort d.level) ∧
      ((∀ ci ∈ mutualInfos U s defs, u.env.lookup ci.name = none) →
        Marked.Body (u.append (mutualInfos U s defs)) U s [] d.value d.type)) :=
  (permitted_support s _ (h.scope d m).2.2.2).both
    ((h.domains d m).support.both ((h.bodies d m).support.before_block ok h.distinct))

/-- The same finite external observations suffice under all policies.
This is an equivalence even with collisions and changes in safety mode
permissions. The block itself, including its values, stays fixed. -/
theorem support (h : Mutual p t U s defs) (ok : Valid t) :
    Supports t s (fun u => ∀ q, Mutual q u U s defs ↔ Available q u U s defs) := by
  have all := Supports.members (ds := defs) (fun d m => h.component ok m)
  apply all.map
  intro u _ parts q
  refine ⟨available, fun a =>
    ⟨h.nonempty, h.safety, a.unsafeMode, a.partialMode, h.reserved, a.free, h.distinct,
      ?_, fun d m => (parts d m).2.1, fun d m => (parts d m).2.2 a.free⟩⟩
  intro d m
  have old := h.scope d m
  exact ⟨old.1, old.2.1, old.2.2.1, (parts d m).1⟩

/-- From a successful executable check to a finite test against the
old environment alone. On a new branch a successful test issues the
actual extension step and preserves admission from the empty theory. -/
theorem reuse (prior : History p t) (table : Core.Complete t eqL)
    (checked : Core.simultaneous p t eqL fuel U s defs = true) :
    ∃ facts, validate t eqL s facts = true ∧
      ∀ u es, SameProfile t u → Core.Complete u es → validate u es s facts = true →
        ∀ q, (Mutual q u U s defs ↔ Available q u U s defs) ∧
          (History q u → Available q u U s defs →
            History q (u.append (mutualInfos U s defs))) := by
  have source := Core.simultaneous_sound table.laws checked
  obtain ⟨facts, seen, go⟩ := source.support prior.valid
  refine ⟨facts, (validate_iff table).mpr seen, ?_⟩
  intro u es profile target passed q
  have result := go u profile ((validate_iff target).mp passed) q
  exact ⟨result, fun old free => old.step (.mutualDefs (result.mpr free))⟩

end Mutual

end Mettapedia.Languages.Lean.Spec.Revision
