module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings

/-!
# Judgment families that depend on a hypothesis

Mark some judgments in a page. If each inference concluding one has
a marked premise in the same context, every derivation of a marked
judgment needs a marked hypothesis. Cycles among the marked judgments
cannot supply the missing starting point.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RequiredHypotheses

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open ParametricSource (objects relations)
open GuardedPremises (Query Requires)

variable {H : Sorts} {d : ParametricDecode.Declarations H}
  (mark : (relations d).Site → Bool)

def follows (r : Reading d) : Bool :=
  !mark r.body.2.head.index || r.body.1.any fun
    | .claim p => p.binders.isEmpty && p.hypotheses.isEmpty && mark p.judgment.head.index
    | _ => false

variable {V : Type} [DecidableEq V] {B : Frame (objects d V)}
  {C : GuardedPremises.Interpretation B}

def Depends (q : Query (relations d) B) : Prop :=
  mark q.conclusion.head.index = true → ∃ j ∈ q.hypotheses, mark j.head.index = true

theorem needs {rs : List (Reading d)} (read : readings d = .ok rs)
    (closed : rs.all (follows (d := d) mark)) {q : Query (relations d) B}
    (proof : FamilyFormation.Derives d B C q) : Depends (d := d) mark q := by
  refine (derives_iff_readings read B C q).mp proof (Depends (d := d) mark)
    (fun mem h => ⟨_,mem,h⟩) ?_
  intro r m Ω σ θ hs all tagged
  rw [SortInstantiation.atContext_strict] at tagged
  change mark r.body.2.head.index = true at tagged
  have some := List.all_eq_true.mp closed r m
  rw [follows,tagged] at some
  obtain ⟨p,hp,chosen⟩ := List.any_eq_true.mp (show r.body.1.any _ = true from some)
  have ih := all p hp
  cases p with
  | claim p =>
    obtain ⟨bs,asms,j⟩ := p
    change (bs.isEmpty && asms.isEmpty && mark j.head.index) = true at chosen
    simp only [Bool.and_eq_true,List.isEmpty_iff] at chosen
    obtain ⟨⟨rfl,rfl⟩,key⟩ := chosen
    rw [Requires,SortInstantiation.under_strict] at ih
    obtain ⟨fact,mem,selected⟩ := ih key
    change fact ∈ hs.map (fun x => x.weaken []) at mem
    obtain ⟨old,mold,eq⟩ := List.mem_map.mp mem
    subst fact
    exact ⟨old,mold,selected⟩
  | _ => contradiction

end Mettapedia.GSLT.Compilation.Correctness.RequiredHypotheses
