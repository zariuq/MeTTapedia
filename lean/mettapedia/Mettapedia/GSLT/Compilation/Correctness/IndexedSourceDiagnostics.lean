module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceTelescopes

/-!
# Refuting a named telescope at the source

A repeated name has at least two positions in one telescope.
A shadowing name has a position in the telescope and another in
the simultaneous list of declared heads. Both tests give a refusal
independently of the search allowance and notation supplied later.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open ModuleSource (Block ModuleData ApplicationPolicy)
open ModuleSource.InductiveSyntax (Family Binder)
open DependentSignatures (Declaration declarations)
open DependentFormation (ScopedBlock blockNames telescope telescope_iff)

inductive Clash where
  | repeated (head field : String)
  | shadow (head field : String)
  deriving Repr, DecidableEq

namespace Clash

def reports (globals : List String) (d : Declaration) : Clash → Bool
  | .repeated label field => d.name == label &&
      1 < (d.arguments.map Binder.name).count field
  | .shadow label field => d.name == label && (d.arguments.map Binder.name).contains field &&
      globals.contains field

def inside (fs : List Family) (issue : Clash) : Bool :=
  (fs.flatMap declarations).any fun d => reports (blockNames fs) d issue

theorem precise (globals : List String) (d : Declaration) :
    telescope globals d.arguments ↔ ∀ issue, ¬ reports globals d issue := by
  rw [telescope_iff]
  constructor
  · rintro ⟨unique,external⟩ issue
    cases issue with
    | repeated label field =>
      have count := List.nodup_iff_count_le_one.mp unique field
      simp [reports,Nat.not_lt_of_le count]
    | shadow label field =>
      simp only [reports,Bool.and_eq_true,List.contains_iff_mem]
      rintro ⟨⟨_,mem⟩,global⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
      exact external b hb global
  · intro no
    constructor
    · refine List.nodup_iff_count_le_one.mpr fun field => ?_
      simpa [reports] using no (.repeated d.name field)
    · intro b hb global
      exact no (.shadow d.name b.name) (by
        simp only [reports,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,true_and]
        exact ⟨List.mem_map_of_mem hb,global⟩)

theorem exact_at (fs : List Family) :
    (∀ issue, ¬ inside fs issue) ↔
      ∀ d ∈ fs.flatMap declarations, telescope (blockNames fs) d.arguments := by
  constructor
  · intro no d mem
    exact (precise _ d).mpr (fun issue h => no issue (List.any_eq_true.mpr ⟨d,mem,h⟩))
  · intro good issue h
    obtain ⟨d,mem,bad⟩ := List.any_eq_true.mp h
    exact (precise _ d).mp (good d mem) issue bad

theorem refutes {fs : List Family} {issue : Clash} (h : inside fs issue) :
    ¬ ScopedBlock fs := by
  intro good
  apply (exact_at fs).mpr _ issue h
  exact fun d mem => (telescope_iff _ _).mpr ⟨good.distinct d mem,good.external d mem⟩

def block (issue : Clash) : Block → Bool
  | .inductives fs => inside fs issue
  | _ => false

/-- This command diagnoses a direct application. The block-level
criterion applies also at arbitrary reached extensions. -/
def directEntry (issue : Clash) : ModuleData → Bool
  | ⟨[],_,[⟨label,[],.extend none bs⟩],some ([entry],[])⟩ =>
    entry == label && bs.any (block issue)
  | _ => false

theorem located {issue : Clash} {m : ModuleData} (h : issue.directEntry m) :
    ∃ owner label bs fs, m = direct owner label bs ∧ Block.inductives fs ∈ bs ∧ ¬ ScopedBlock fs := by
  unfold directEntry at h
  split at h
  · obtain ⟨same,bad⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl := beq_iff_eq.mp same
    obtain ⟨b,mem,why⟩ := List.any_eq_true.mp bad
    unfold block at why
    split at why
    · exact ⟨_,_,_,_,rfl,mem,refutes why⟩
    · contradiction
  · contradiction

theorem refused {issue : Clash} {m : ModuleData} (h : issue.directEntry m)
    (lib : Library) (policy : ApplicationPolicy) (forms : Notation) :
    ¬ ∃ p, prepare lib m none policy forms = .ok p := by
  obtain ⟨_,_,_,_,rfl,inside,bad⟩ := located h
  exact direct_refusal _ _ _ _ inside bad _

end Clash

#print axioms Clash.exact_at
#print axioms Clash.refused

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
