module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Schemas

/-!
# Short references in an accepted library

The key of a constant is its name. Repeating the whole declaration
in every reference is redundant under single issuance. This argument
is relative to one accepted library, and to a fixed safety mode.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised.Library

open Mettapedia.Languages.Lean.Spec
open Revision Revision.Theory
open _root_.Lean (Name DefinitionSafety)

def resolve (lib : Library) (s : DefinitionSafety) (c : Name) : Option ConstInfo :=
  (lib.visible s).find? fun entry => nameEqB entry.name c

variable {p : AxiomPolicy} {t : Theory} {lib : Library} {s : DefinitionSafety}
  {c : Name} {ci cj : ConstInfo} {n : Nat} {A v : Expr}

theorem unique_visible (built : Builds p t lib)
    (first : ci ∈ lib.visible s) (second : cj ∈ lib.visible s)
    (same : ci.name = cj.name) : ci = cj := by
  obtain ⟨history,agree⟩ := built.exact_library
  have a := (visible_iff agree history.valid).mp first
  have b := (visible_iff agree history.valid).mp second
  exact Option.some.inj (a.1.symm.trans (same.symm ▸ b.1))

theorem resolve_iff (built : Builds p t lib) :
    lib.resolve s c = some ci ↔ ci ∈ lib.visible s ∧ ci.name = c := by
  unfold resolve
  constructor
  · intro h
    have key := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,nameEqB_iff.mp key⟩
  · rintro ⟨m,rfl⟩
    have hits : ((lib.visible s).find? fun x => nameEqB x.name ci.name).isSome := by
      exact List.find?_isSome.mpr ⟨ci,m,nameEqB_iff.mpr rfl⟩
    obtain ⟨first,h⟩ := Option.isSome_iff_exists.mp hits
    have key := List.find?_some h
    have eq := unique_visible built (List.mem_of_find?_eq_some h) m (nameEqB_iff.mp key)
    exact eq ▸ h

theorem declared_by_name (built : Builds p t lib) :
    Schema.declared c n A ∈ lib.schemas s ↔
      ∃ ci, lib.resolve s c = some ci ∧ ci.uvars = n ∧ ci.type = A := by
  simp only [declared_iff,resolve_iff built,and_assoc]

/-- Short references to earlier names retain their meanings after
any accepted extension, including inside a later proof. -/
theorem resolve_persists (built : Builds p t lib) {e : Core.Event}
    (admission : Admits p t e) (found : lib.resolve s c = some ci) :
    (lib.publish t e).resolve s c = some ci := by
  have later := built.add admission
  obtain ⟨old,agree⟩ := built.exact_library
  obtain ⟨next,extended⟩ := later.exact_library
  obtain ⟨m,name⟩ := (resolve_iff built).mp found
  obtain ⟨read,allowed,wf⟩ := (visible_iff agree old.valid).mp m
  have growth := (admission.step.preserves old.valid).1
  exact (resolve_iff later).mpr ⟨(visible_iff extended next.valid).mpr
    ⟨growth.visible.lookup read,allowed,wf⟩,name⟩

/-- An unchecked list may give two different types to the same name. -/
theorem duplicate_changes_answer :
    let a := ConstInfo.axiomInfo `x 0 (.sort .zero) false
    let b := ConstInfo.axiomInfo `x 0 (.sort (.succ .zero)) false
    resolve ⟨[a,b],[]⟩ .safe `x = some a ∧
    resolve ⟨[b,a],[]⟩ .safe `x = some b ∧ a.type ≠ b.type := by
  exact ⟨rfl,rfl,by intro h; cases h⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised.Library
