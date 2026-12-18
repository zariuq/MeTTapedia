module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementGuards

/-!
# Binding lookups at a family of request contexts

A parameter permutation can change the order in which the matcher
discovers a key. Each binding is required once and each value moves
through the operation interpretation. Lookup then commutes with the
action and with local shadowing.

For each use of a captured name only its actual two scope depths are
compared. There is no assumption about a complete guard verdict.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

structure Assignment (r : Control.OperatorTemplates.Action) (before after : Bindings) : Prop where
  unique : (before.map Prod.fst).Nodup
  pairs : after.Perm (before.map fun p => (p.1,term r p.2))

namespace Assignment

variable {bs cs : Bindings} {f : Control.OperatorTemplates.Action}
  (h : Assignment f bs cs)

private theorem located (p : String × Pattern) (mem : p ∈ bs) (unique : (bs.map Prod.fst).Nodup) :
    bs.find? (·.1 == p.1) = some p := by
  induction bs with
  | nil => cases mem
  | cons q qs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have diff : q.1 ≠ p.1 := fun same =>
        unique.1 (List.mem_map.mpr ⟨p,later,same.symm⟩)
      simp [diff,ih later unique.2]

private theorem find_permutation (x : String) (p : cs.Perm bs) (ok : (bs.map Prod.fst).Nodup) :
    cs.find? (·.1 == x) = bs.find? (·.1 == x) := by
  cases hit : bs.find? (·.1 == x) with
  | none => exact List.find?_eq_none.mpr fun y hy =>
      List.find?_eq_none.mp hit y (p.mem_iff.mp hy)
  | some q =>
    have key : q.1 = x := beq_iff_eq.mp (List.find?_some (p := fun v : String × Pattern => v.1 == x) hit)
    exact key ▸ located q (p.mem_iff.mpr (List.mem_of_find?_eq_some hit))
      ((p.map Prod.fst).symm.nodup ok)

include h

theorem entry (x : String) :
    cs.find? (·.1 == x) = (bs.find? (·.1 == x)).map fun p => (p.1,term f p.2) := by
  rw [find_permutation x h.pairs (by simpa only [List.map_map,Function.comp_def] using h.unique)]
  simp

theorem lookup (x : String) : cs.lookup x = (bs.lookup x).map (term f) := by
  simp only [Bindings.lookup,h.entry,Option.map_map]
  rfl

theorem shadow (p : String) (x : Pattern) :
    Assignment f (bindParameter bs p x) (bindParameter cs p (term f x)) := by
  unfold bindParameter
  constructor
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,h.unique.sublist ((List.filter_sublist ..).map _)⟩
    intro mem
    obtain ⟨entry,atKey,same⟩ := List.mem_map.mp mem
    exact (bne_iff_ne.mp (List.mem_filter.mp atKey).2) same
  · rw [List.map_cons]
    apply List.Perm.cons
    simpa only [List.filter_map,Function.comp_def] using h.pairs.filter (fun y => y.1 != p)

end Assignment

def Located (bs : Bindings) (source target : Frame) :=
  source.depth = target.depth ∧
  ∀ x ∈ bs.map Prod.fst, captureDepth x 0 source.sites = captureDepth x 0 target.sites

namespace Assignment

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {bs cs : Bindings} (h : Assignment r.action bs cs)

include named h

theorem name {a b : Frame} (sites : Located bs a b) (x : String) :
    Guard.nameAt (some b) cs x =
      (Guard.nameAt (some a) bs x).map (term r.action) := by
  simp only [Guard.nameAt,h.lookup]
  cases found : bs.lookup x with
  | none => rfl
  | some p =>
    obtain ⟨e,seen,_⟩ := Option.map_eq_some_iff.mp found
    have mem : x ∈ bs.map Prod.fst :=
      List.mem_map.mpr ⟨e,List.mem_of_find?_eq_some seen,beq_iff_eq.mp (List.find?_some (p := fun v : String × Pattern => v.1 == x) seen)⟩
    simp only [Option.map_some,sites.2 x mem,sites.1,r.movement named]

omit h in
theorem family {I : Type*} (a b : I → Frame) (before after : I → Bindings)
    (assign : ∀ i, Assignment r.action (before i) (after i))
    (sites : ∀ i, Located (before i) (a i) (b i)) (names : I → String) :
    (fun i => Guard.nameAt (some (b i)) (after i) (names i)) =
    (fun i => (Guard.nameAt (some (a i)) (before i) (names i)).map (term r.action)) :=
  funext fun i => name r named (assign i) (sites i) (names i)

#print axioms shadow
#print axioms family

end Assignment
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
