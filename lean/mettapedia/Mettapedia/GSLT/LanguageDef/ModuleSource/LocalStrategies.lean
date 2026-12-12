module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategySyntax

/-! # Lookup by theory and name preserves local declaration occurrences -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource
open Control.AuthoredEvaluation.Named (StrategyBlock)

def UniqueStrategy (blocks : List StrategyBlock) (target name : String) (b : StrategyBlock) : Prop :=
  b ∈ blocks ∧ b.target = target ∧ b.label = name ∧
    blocks.countP (fun a => a.target == target && a.label == name) = 1

theorem select_singleton (blocks : List StrategyBlock) (target name : String) (b : StrategyBlock) :
    selectStrategy blocks target name = .ok b ↔ matching blocks target name = [b] := by
  unfold selectStrategy
  cases h : matching blocks target name with
  | nil => simp
  | cons a xs => cases xs <;> simp

theorem select_iff (blocks : List StrategyBlock) (target name : String) (b : StrategyBlock) :
    selectStrategy blocks target name = .ok b ↔ UniqueStrategy blocks target name b := by
  rw [select_singleton]
  have present : b ∈ matching blocks target name ↔ b ∈ blocks ∧ b.target = target ∧ b.label = name := by
    simp [matching]
  have length : blocks.countP (fun a => a.target == target && a.label == name) = (matching blocks target name).length :=
    List.countP_eq_length_filter
  unfold UniqueStrategy
  rw [length]
  constructor
  · intro one
    obtain ⟨mem,key,label⟩ := present.mp (one ▸ List.mem_cons_self)
    exact ⟨mem,key,label,by simp [one]⟩
  · rintro ⟨mem,key,label,n⟩
    have inside := present.mpr ⟨mem,key,label⟩
    obtain ⟨a,one⟩ := List.length_eq_one_iff.mp n
    rw [one] at inside ⊢
    simp at inside
    simp [inside]

theorem select_missing (blocks : List StrategyBlock) (target name : String) :
    selectStrategy blocks target name = .error (.missing target name) ↔
      ∀ b ∈ blocks, ¬ (b.target = target ∧ b.label = name) := by
  have empty : matching blocks target name = [] ↔ ∀ b ∈ blocks, ¬ (b.target = target ∧ b.label = name) := by
    change (blocks.filter _ = []) ↔ ∀ b ∈ blocks, ¬ (b.target = target ∧ b.label = name)
    simp
  rw [←empty]
  unfold selectStrategy
  cases matching blocks target name with
  | nil => simp
  | cons _ rest => cases rest <;> simp

theorem select_ambiguous (blocks : List StrategyBlock) (target name : String) (n : Nat) :
    selectStrategy blocks target name = .error (.ambiguous target name n) ↔
      blocks.countP (fun a => a.target == target && a.label == name) = n ∧ 2 ≤ n := by
  rw [List.countP_eq_length_filter]
  change selectStrategy blocks target name = _ ↔ (matching blocks target name).length = n ∧ 2 ≤ n
  unfold selectStrategy
  cases matching blocks target name with
  | nil => simp; omega
  | cons a rest => cases rest <;> simp <;> omega

/-- Reordering the document preserves successful lookup, exact ambiguity
counts and missing-name diagnostics. -/
theorem select_permute {a b : List StrategyBlock} (p : a.Perm b) (target name : String) :
    selectStrategy a target name = selectStrategy b target name := by
  have sub : (matching a target name).Perm (matching b target name) := p.filter _
  cases h : matching a target name with
  | nil =>
    have zero := (h ▸ sub).symm.eq_nil
    simp [selectStrategy,h,zero]
  | cons x xs =>
    cases xs with
    | nil =>
      have one := (h ▸ sub).symm.eq_singleton
      simp [selectStrategy,h,one]
    | cons y ys =>
      have n := sub.length_eq
      rw [h] at n
      unfold selectStrategy
      cases k : matching b target name with
      | nil => simp [k] at n
      | cons z zs =>
        cases zs with
        | nil => simp [k] at n
        | cons z' zs => simpa [h,k] using congrArg (fun m => Except.error (ε := StrategyError) (α := StrategyBlock) (.ambiguous target name m)) (by simpa [k] using n)

theorem atTheory_strategies (src : Module) (a b : List StrategyBlock) (name : Option String) :
    (Document.mk src a).atTheory name = (Document.mk src b).atTheory name := rfl

end Mettapedia.GSLT.LanguageDef.ModuleSource
