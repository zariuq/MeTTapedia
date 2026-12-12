module

public import Mathlib.Data.List.MinMax
public import Mathlib.Logic.Equiv.Defs
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

/-!
# Renaming an opened private call

A name permutation acts on requests, replies and tests. Under a fresh
premise it also acts on the input name of the branch. A representative
opening is sufficient for answer existence when its transports preserve
the tested facts and the interpreted answers.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

universe u
variable {Request Value Test : Type u}

structure Renaming (Request Value Test : Type u) where
  names : Nat ≃ Nat
  request : Request ≃ Request
  value : Value ≃ Value
  test : Test ≃ Test

def Renaming.body (ρ : Renaming Request Value Test) :
    Body Request Value Test → Body Request Value Test
  | .refuse => .refuse
  | .yield value => .yield (ρ.value value)
  | .check test rest => .check (ρ.test test) (ρ.body rest)
  | .invoke request resume =>
      .invoke (ρ.request request) (fun reply => ρ.body (resume (ρ.value.symm reply)))
  | .fresh branch rest =>
      .fresh (fun x => ρ.body (branch (ρ.names.symm x))) (ρ.body rest)

structure Renaming.Preserves (ρ : Renaming Request Value Test)
    (tests : Test → Prop) (answers : Request → Value → Prop) : Prop where
  test : ∀ test, tests (ρ.test test) ↔ tests test
  answer : ∀ q v, answers (ρ.request q) (ρ.value v) ↔ answers q v

theorem Body.holdsIn_rename (ρ : Renaming Request Value Test)
    {tests : Test → Prop} {answers : Request → Value → Prop}
    (preserves : ρ.Preserves tests answers) (body : Body Request Value Test) (value : Value) :
    (ρ.body body).holdsIn tests answers (ρ.value value) ↔ body.holdsIn tests answers value := by
  induction body generalizing value with
  | refuse => rfl
  | yield output => simp [Renaming.body, holdsIn]
  | check test rest ih => simp only [Renaming.body, holdsIn, preserves.test test, ih]
  | invoke request resume ih =>
      simp only [Renaming.body, holdsIn]
      constructor
      · rintro ⟨received, known, continued⟩
        refine ⟨ρ.value.symm received, ?_, (ih _ value).mp continued⟩
        apply (preserves.answer request _).mp
        simpa using known
      · rintro ⟨received, known, continued⟩
        exact ⟨ρ.value received, (preserves.answer request received).mpr known,
          by simpa using (ih received value).mpr continued⟩
  | fresh branch rest ihBranch ihRest =>
      simp only [Renaming.body, holdsIn, ihRest]
      constructor
      · rintro ⟨⟨avoid, all⟩, later⟩
        refine ⟨⟨avoid.map ρ.names.symm, ?_⟩, later⟩
        intro x outside
        have fresh : ρ.names x ∉ avoid := by
          intro member
          exact outside (List.mem_map.mpr ⟨ρ.names x, member, ρ.names.symm_apply_apply x⟩)
        obtain ⟨reply, read⟩ := all (ρ.names x) fresh
        refine ⟨ρ.value.symm reply, (ihBranch x _).mp ?_⟩
        simpa using read
      · rintro ⟨⟨avoid, all⟩, later⟩
        refine ⟨⟨avoid.map ρ.names, ?_⟩, later⟩
        intro x outside
        have fresh : ρ.names.symm x ∉ avoid := by
          intro member
          exact outside (List.mem_map.mpr ⟨ρ.names.symm x, member, ρ.names.apply_symm_apply x⟩)
        obtain ⟨reply, read⟩ := all (ρ.names.symm x) fresh
        exact ⟨ρ.value reply, (ihBranch _ _).mpr read⟩

theorem Renaming.returns_iff (ρ : Renaming Request Value Test)
    {tests : Test → Prop} {answers : Request → Value → Prop}
    (preserves : ρ.Preserves tests answers) (body : Body Request Value Test) :
    (∃ v, (ρ.body body).holdsIn tests answers v) ↔ ∃ v, body.holdsIn tests answers v := by
  constructor
  · rintro ⟨value, read⟩
    refine ⟨ρ.value.symm value, (body.holdsIn_rename ρ preserves _).mp ?_⟩
    simpa using read
  · rintro ⟨value, read⟩
    exact ⟨ρ.value value, (body.holdsIn_rename ρ preserves _).mpr read⟩

structure FreshRepresentative (tests : Test → Prop) (answers : Request → Value → Prop)
    (branch : Nat → Body Request Value Test) (chosen : Nat) where
  support : List Nat
  fresh : chosen ∉ support
  transport : ∀ x ∉ support, ∃ ρ : Renaming Request Value Test,
    ρ.names chosen = x ∧ ρ.body (branch chosen) = branch x ∧ ρ.Preserves tests answers

/-- Both a positive answer and a complete miss at the representative
    describe the cofinite premise, independently of the fresh event's spelling. -/
theorem FreshRepresentative.cofinite_iff {tests : Test → Prop} {answers : Request → Value → Prop}
    {branch : Nat → Body Request Value Test} {chosen : Nat}
    (representative : FreshRepresentative tests answers branch chosen) :
    (∃ avoid : List Nat, ∀ x ∉ avoid, ∃ v, (branch x).holdsIn tests answers v) ↔
      ∃ v, (branch chosen).holdsIn tests answers v := by
  have equivalent (x : Nat) (outside : x ∉ representative.support) :
      (∃ v, (branch x).holdsIn tests answers v) ↔ ∃ v, (branch chosen).holdsIn tests answers v := by
    obtain ⟨ρ, _, opened, preserves⟩ := representative.transport x outside
    rw [← opened]
    exact ρ.returns_iff preserves (branch chosen)
  constructor
  · rintro ⟨avoid, all⟩
    let excluded := representative.support ++ avoid
    let x := excluded.foldr max 0 + 1
    have outside : x ∉ excluded := fun member =>
      Nat.not_succ_le_self _ (List.le_max_of_le' 0 member le_rfl)
    exact (equivalent x (fun member => outside (List.mem_append_left _ member))).mp
      (all x (fun member => outside (List.mem_append_right _ member)))
  · intro read
    exact ⟨representative.support, fun x outside => (equivalent x outside).mpr read⟩

#print axioms Body.holdsIn_rename
#print axioms FreshRepresentative.cofinite_iff

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
