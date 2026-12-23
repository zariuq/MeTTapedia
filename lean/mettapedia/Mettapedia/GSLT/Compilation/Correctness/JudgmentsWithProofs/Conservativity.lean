module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Retractions
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TranslatedLaws
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofVariables

/-!
# A larger vocabulary derives no further old judgment

`Page.derivesWith_along_iff`: a page, read in a larger vocabulary, derives a judgment of the small vocabulary exactly
when the page itself derives it. This needs two things. The new sorts can be sent to old ones (`Retraction`), and for
every new operation there is a closed old term of the sort to which its result goes (`Replacements`).

`Page.derivesWith_along_weaken_iff` allows new variables of one sort, which may be a new sort. They change nothing for
the old judgments either.

This is about judgments, not about derivations. In the larger vocabulary a derivation may use the new sorts, for example
as the value of a sort parameter that no judgment shows (`NoSorts` has one).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lowerArgs_cast lowerArgs_mapArgs index_mapVar)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open FamilyImports (RelationMap)
open SuppliedJudgments (renamed weaken_eq)
open RecordedProofs (tree tree_injective)
open FamilyFormation (Instances DerivesWith)

/-! ## A judgment in the larger vocabulary -/

section Enlarged
variable {H K : Sorts} {h : Extends H K} {V : Type} {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h cs ds) {rs : Schemes H Relation} {ts : Schemes K Relation} (g : RelationMap h rs ts)
  {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}

/-- **A judgment of the small vocabulary, read in the larger one.** -/
def enlarged (j : JudgmentAt (arities cs rs V) B Γ) :
    JudgmentAt (arities ds ts V) (movedFrame f B) (Γ.map (Ty.weaken h)) :=
  ⟨g.occurrence j.head, castArgsArity (T := ParameterTerms ds (movedFrame f B)) (g.arity j.head).symm
    (mapArgs ((f.morphism V).withFamily B.arity) (fun s x => mapVar (Ty.weaken h) s x) j.arguments)⟩
end Enlarged

section Enlarged
variable {H K : Sorts} {h : Extends H K} {V : Type} {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds)) {decl tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Γ : List (Ty H V)}

theorem tree_enlarged (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ) :
    tree (enlarged f (both h decl tests) j) = (into f B decl tests).judgment (tree j) := by
  refine Prod.ext rfl ?_
  refine (lowerArgs_cast (S := ParameterTerms (CollectionSplices.extend ds) (movedFrame f B)) _ _).trans ?_
  refine (lowerArgs_mapArgs ((f.morphism V).withFamily B.arity) _ (fun s x => ?_) j.arguments).trans ?_
  · exact index_mapVar (S := ParameterTerms (CollectionSplices.extend cs) B)
      (A := ParameterTerms (CollectionSplices.extend ds) (movedFrame f B)) (Ty.weaken h) s x
  · exact Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.mapFieldHeads_eq _ _

/-- Everything in a sequent can be read in the larger vocabulary. -/
theorem image_enlarged (hs : Facts (table decl tests) B Γ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ) :
    (into f B decl tests).Image ⟨Γ, hs, j⟩
      ⟨Γ.map (Ty.weaken h), hs.map (enlarged f (both h decl tests)), enlarged f (both h decl tests) j⟩ where
  context := rfl
  hypotheses := List.map_map.trans (List.map_congr_left fun k _ => tree_enlarged f k)
  conclusion := tree_enlarged f j
end Enlarged

/-! ## The theorem -/

variable {H K : Sorts} {h : Extends H K} {V : Type} [DecidableEq V] {cs : Schemes H Constructor}
  {ds : Schemes K Constructor} (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds))
  (r : Retraction h V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (given : Replacements f r B)
  {C : GuardedPremises.Interpretation B} {C' : GuardedPremises.Interpretation (movedFrame f B)}

namespace Page

section Laws
variable {decl tests : Schemes H Relation} (L : Page cs decl tests)

/-- **An old judgment is derivable in the larger vocabulary exactly when it was derivable before**, together with
further inferences for the tests that are carried both ways. -/
theorem derivesWith_along_iff {E : Laws tests B} {E' : Laws (weakened h tests) (movedFrame f B)}
    (forth : (into f B decl tests).CarriesLaws E E') (back : (backward f r given decl tests).CarriesLaws E' E)
    {q : Query (table decl tests) B} {q' : Query (table (weakened h decl) (weakened h tests)) (movedFrame f B)}
    (image : (into f B decl tests).Image q q') :
    DerivesWith L.logic B C (E.instances decl) q ↔
      DerivesWith (L.along f).logic (movedFrame f B) C' (E'.instances (weakened h decl)) q' :=
  ⟨Along.derivesWith_along (carries_into f B L) (Along.holds_pulled forth) image,
    Along.derivesWith_along (carries_back f r given L) (Along.holds_pulled back) (image_restored f r given image)⟩

/-- **New variables change nothing either**, when their sort goes to a sort with a closed term. -/
theorem derivesWith_along_weaken_iff {E : Laws tests B} {E' : Laws (weakened h tests) (movedFrame f B)}
    (stable : E.Stable) (stable' : E'.Stable)
    (forth : (into f B decl tests).CarriesLaws E E') (back : (backward f r given decl tests).CarriesLaws E' E)
    {s : Ty K V} (t : Term (ParameterTerms (CollectionSplices.extend cs) B) [] (r.back s)) (n : Nat) {Γ : List (Ty H V)}
    (hs : Facts (table decl tests) B Γ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ) :
    DerivesWith L.logic B C (E.instances decl) ⟨Γ, hs, j⟩ ↔
      DerivesWith (L.along f).logic (movedFrame f B) C' (E'.instances (weakened h decl))
        ⟨List.replicate n s ++ Γ.map (Ty.weaken h),
          hs.map fun k => (enlarged f (both h decl tests) k).weaken (List.replicate n s),
          (enlarged f (both h decl tests) j).weaken (List.replicate n s)⟩ := by
  constructor
  · intro derived
    have larger := (L.derivesWith_along_iff f r given (C' := C') forth back (image_enlarged f hs j)).mp derived
    have moved := (L.along f).derivesWith_moved C' E' stable' larger _
      (fun s' v => .var (weakenVar (S := ParameterTerms (CollectionSplices.extend ds) (movedFrame f B))
        (List.replicate n s) v)) (hs.map fun k => (enlarged f (both h decl tests) k).weaken (List.replicate n s))
      fun k mem => by
        obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
        exact List.mem_map.mpr ⟨k, inside, (weaken_eq _ _).trans (renamed_eq_moved _ _)⟩
    exact cast (congrArg (fun j' => DerivesWith (L.along f).logic (movedFrame f B) C' (E'.instances (weakened h decl))
      ⟨_, _, j'⟩) ((weaken_eq _ _).trans (renamed_eq_moved _ _)).symm) moved
  · intro derived
    -- everything goes back, and the new variables become variables of the sort `r.back s`
    have judged (k : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ) :
        (backward f r given decl tests).judgment
          (tree ((enlarged f (both h decl tests) k).weaken (List.replicate n s))) =
            tree (k.weaken (List.replicate n (r.back s))) := by
      rw [Along.tree_weaken, Along.judgment_shift, tree_enlarged, judgment_restored, Along.tree_weaken,
        List.length_replicate, List.length_replicate]
    have scope : (List.replicate n s ++ Γ.map (Ty.weaken h)).map r.back = List.replicate n (r.back s) ++ Γ := by
      rw [List.map_append, List.map_replicate, List.map_map]
      exact congrArg _ ((List.map_congr_left fun t _ => r.restored t).trans (List.map_id _))
    have image : (backward f r given decl tests).Image
        ⟨List.replicate n s ++ Γ.map (Ty.weaken h),
          hs.map fun k => (enlarged f (both h decl tests) k).weaken (List.replicate n s),
          (enlarged f (both h decl tests) j).weaken (List.replicate n s)⟩
        ⟨List.replicate n (r.back s) ++ Γ, hs.map (·.weaken (List.replicate n (r.back s))),
          j.weaken (List.replicate n (r.back s))⟩ := by
      refine ⟨scope.symm, ?_, (judged j).symm⟩
      dsimp only
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun k _ => (judged k).symm
    have smaller := Along.derivesWith_along (carries_back f r given L) (C' := C) (Along.holds_pulled back) image derived
    let value : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ (r.back s) :=
      rename (S := ParameterTerms (CollectionSplices.extend cs) B) (fun _ (v : Var [] _) => nomatch v) t
    have settled := L.derivesWith_moved C E stable smaller Γ (settled value n) hs fun k mem => by
      obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
      exact (moved_settled value n k).symm ▸ inside
    exact cast (congrArg (fun j' => DerivesWith L.logic B C (E.instances decl) ⟨Γ, hs, j'⟩)
      (moved_settled value n j)) settled
end Laws

end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
