module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionPatterns

/-!
# Transport of the actual operational premises
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open AuthoredCompilation (Family)
open Mettapedia.GSLT.LanguageDef (isWellScopedAt_mapPattern)
open Judgments.Meaning (Model Judgment Assign liftK)
open Patterns (ren)
open Patterns.Closed (semantics query Motion Structural motion_iff)

namespace Stage

abbrev model (P : Stage) := semantics P.program .empty
abbrev value (P : Stage) := Judgment P.model P.heads
abbrev goal (P : Stage) := InferenceSearch.Goal P.model P.heads
abbrev source (P : Stage) := InferenceSearch.source P.model P.heads P.rules
abbrev tests (P : Stage) := Patterns.Closed.tests P.program .empty
abbrev replay (P : Stage) := Patterns.Closed.replay P.program .empty

end Stage

/-- Only names distinguished by a tested inequality have to remain
distinct. Identifications elsewhere are permitted. -/
def apart (s : LanguageDefSymbolMap) (d : Nat) (x y : Pattern) : Bool :=
  let f := liftK d (fun _ => 0)
  mapPattern s (ren f x) != mapPattern s (ren f y)

theorem apart_comp (s t : LanguageDefSymbolMap) (d : Nat) (x y : Pattern) :
    apart (s.comp t) d x y ↔
      apart s d x y ∧ apart t d (mapPattern s x) (mapPattern s y) := by
  simp only [apart,bne_iff_ne,LanguageDef.mapPattern_comp,← rename]
  exact ⟨fun ne => ⟨fun eq => ne (congrArg (mapPattern t) eq),ne⟩,And.right⟩

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q) {A B : TypeExpr} {x y : Pattern}

/-- The proof of a motion is carried with every chosen formation
visit. Existence of an unrelated target firing is insufficient. -/
theorem movement {w : ReferenceStep.Witness} {xs : List P.base.family.Use}
    (used : P.base.family.Issued .empty (query A B) x w y xs) :
    Q.base.family.Issued .empty (query (f.sort A) (f.sort B)) (f.term x)
      (f.base.syntaxMap.rules.carry w) (f.term y) (f.base.select xs) :=
  Family.transfer _ _ _ _ f.base.syntaxMap xs _ (f.base.legal xs) used

theorem motion (ok : Motion P.program .empty A B x y) :
    Motion Q.program .empty (f.sort A) (f.sort B) (f.term x) (f.term y) := by
  obtain ⟨w,xs,hit⟩ := (motion_iff ..).mp ok
  have issued := (P.base.family.firing_iff .empty (query A B) x w y xs).mpr hit
  exact (motion_iff ..).mpr ⟨_,_,(Family.firing_iff ..).mp (f.movement issued)⟩

theorem conversion (ok : Structural P.program .empty A B x y) :
    Structural Q.program .empty (f.sort A) (f.sort B) (f.term x) (f.term y) := by
  obtain ⟨rfl,s,t,e⟩ := ok
  exact ⟨rfl,f.residual.terms.typed s,f.residual.terms.typed t,f.residual.conversion e⟩

theorem relation {r : Judgments.Relation} (used : P.model.holds r A B x y) :
    Q.model.holds r (f.sort A) (f.sort B) (f.term x) (f.term y) := by
  obtain ⟨left,right,ok⟩ := used
  refine ⟨(isWellScopedAt_mapPattern f.symbols x 0).trans left,
    (isWellScopedAt_mapPattern f.symbols y 0).trans right,?_⟩
  cases r with
  | step => exact f.motion ok
  | equation => exact f.conversion ok

theorem path (used : P.model.Path A B x y) :
    Q.model.Path (f.sort A) (f.sort B) (f.term x) (f.term y) := by
  refine Model.Path.rec
    (motive := fun B x y _ => Q.model.Path (f.sort A) (f.sort B) (f.term x) (f.term y))
    (fun _ => .refl _) ?_ used
  exact fun _ step prior => .tail prior (f.relation step)

theorem condition {c : Judgments.Claim} {d : Nat} (used : P.model.claim c A B x y d) :
    Q.model.claim c (f.sort A) (f.sort B) (f.term x) (f.term y) d ↔
      (c = .apart → apart f.symbols d x y) := by
  cases c with
  | holds r => exact ⟨(by intro _ h; contradiction),fun _ => f.relation used⟩
  | path => exact ⟨(by intro _ h; contradiction),fun _ => f.path used⟩
  | apart =>
    have same := congrArg f.sort ((InferenceSearch.apart_iff ..).mp used).1
    erw [InferenceSearch.apart_iff]
    change f.sort A = f.sort B ∧ ren (liftK d (fun _ => 0)) (mapPattern f.symbols x) ≠
      ren (liftK d (fun _ => 0)) (mapPattern f.symbols y) ↔ _
    simp only [same,← rename,apart,bne_iff_ne,eq_self,true_implies,true_and]

#print axioms movement
#print axioms motion
#print axioms condition

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
