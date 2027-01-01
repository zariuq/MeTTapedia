module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagSelection
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagRenaming

/-!
# From a selected multiset match to a restriction-block reaction

A redex keeps just its selected occurrences, instantiated products,
and row of origin. The unrelated remainder can be completely different
at a new presentation, including other components brought into scope
by extrusion. All branches of the original nondeterministic match can
be transported in this way.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open Match MatchSpec ReferenceStep
open ScopedBags (scope view Delegates)
open ScopedBags.Frames (bag)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
  (DerivedInstance derivedInstance_equivalent EquationEquiv)
open ContextualStep (engineBasePremises)

structure Selected (language : LanguageDef.Source) (b : Block) where
  carrier : GrammarRule
  index : ℕ
  rule : RewriteRule
  found : language.rewrites[index]? = some rule
  inputs : List Pattern
  outputs : List Pattern
  rest : String
  row : Row language b carrier rule inputs outputs rest
  parts : List Pattern
  bs : Bindings
  hit : MatchBagRel inputs (some rest) .hashBag parts bs
  allSelected : parts.length = inputs.length

def Present (env : RelationEnv) (language : LanguageDef.Source) (b : Block)
    (r : Selected language b) (s t : Pattern) : Prop :=
  ∃ w depth parts ρ, StepValid env language (view b.unit b.restrict s) w t ∧
    inspect language (view b.unit b.restrict s) w = some ⟨depth,r.index,parts⟩ ∧
    parts.Perm (r.parts.map (rename ρ))

variable {language : LanguageDef.Source} {b : Block} {free : FreeTypeContext}
    {bound : List TypeExpr} {env : RelationEnv}
    {r : RewriteRule} {rest : String} {ps : List Pattern} {bs : Bindings}

theorem products {xs : List Pattern}
    (found : bs.find? (·.1 == rest) = some (rest,bag xs)) (sites : Pattern) :
    applyBindingsScoped sites bs 0 (.collection .hashBag ps (some rest)) =
      bag (ps.map (applyBindingsScoped sites bs 0) ++ xs) := by
  have splice : restSplice sites bs 0 .hashBag (some rest) = (xs,none) := by
    rw [restSplice,found]
    cases captureDepth rest 0 sites <;> simp
    rw [show Substitution.liftBVars 0 0 = id from funext fun x => Substitution.liftBVars_zero x 0,List.map_id]
  rw [applyBindingsScoped,splice,applyBindingsScopedList_eq_map]

theorem replacement {xs ys : List Pattern}
    (found : bs.find? (·.1 == rest) = some (rest,bag xs))
    (apart : ScopedBags.Frames.independent rest ps) (sites : Pattern) :
    ps.map (applyBindingsScoped sites (ScopedBags.Frames.replace rest (bag ys) bs) 0) =
      ps.map (applyBindingsScoped sites bs 0) := by
  obtain ⟨built,first,second⟩ := ScopedBags.Frames.preserved sites apart found ys
  have other : (ScopedBags.Frames.replace rest (bag ys) bs).find? (·.1 == rest) = some (rest,bag ys) := by
    rw [ScopedBags.Frames.find_replace,found]
    simp
  rw [products found] at first
  rw [products other] at second
  simp only [bag,Pattern.collection.injEq,true_and,and_true] at first second
  exact (List.append_cancel_right second).trans (List.append_cancel_right first).symm

namespace Selected

variable (redex : Selected language b)

def result := redex.outputs.map (applyBindingsScoped (captureSites redex.rule) redex.bs 0)

def change (ρ : ℕ → ℕ) : Selected language b :=
  { redex with
    parts := redex.parts.map (rename ρ)
    bs := move redex.rule ρ redex.bs
    hit := redex.row.inputsSorted.match_move redex.row.root redex.hit ρ
    allSelected := by simpa using redex.allSelected }

theorem result_change (ρ : ℕ → ℕ) : (redex.change ρ).result = redex.result.map (rename ρ) := by
  simpa only [result,change,liftIndex_zero] using redex.row.outputsSorted.result_move redex.bs ρ

theorem keys : MatchOrder.keys redex.bs = MatchOrder.pattern redex.rule.left := by
  have hit : redex.bs ∈ matchPattern redex.rule.left (bag redex.parts) := by
    rw [redex.row.left,matchPattern_iff_matchRel]
    exact .collection (by decide) redex.hit
  rw [← matchPatternReading_identity [] 0] at hit
  exact MatchOrder.fixed _ _ _ hit

theorem nonempty : redex.parts ≠ [] := by
  intro eq
  have length := redex.allSelected
  rw [eq,List.length_nil] at length
  exact redex.row.nonempty (List.length_eq_zero_iff.mp length.symm)

theorem split :
    (∀ p ∈ redex.parts, Atom language b p) ∧
    redex.bs.find? (·.1 == redex.rest) = some (redex.rest,bag []) ∧
    ∀ xs others : List Pattern, xs.Perm (redex.parts ++ others) → ∃ actual : List Pattern, actual.Perm others ∧
      MatchBagRel redex.inputs (some redex.rest) .hashBag xs
        (ScopedBags.Frames.replace redex.rest (bag actual) redex.bs) := by
  obtain ⟨picked,kept,perm,atoms,size,found,shift⟩ :=
    ScopedBags.Frames.decompose (Atom language b) redex.row.separate
      (fun p h _ _ m => by
        have atom := redex.row.atomic p h
        cases p <;> try contradiction
        cases m; exact atom) redex.hit
  have len := perm.length_eq
  rw [List.length_append,size,redex.allSelected] at len
  obtain rfl : kept = [] := List.length_eq_zero_iff.mp (by omega)
  rw [List.append_nil] at perm
  exact ⟨fun _ h => atoms _ (perm.subset h),found,fun _ _ h => shift _ _ (h.trans (perm.append_right _))⟩

theorem presents {xs others : List Pattern} (perm : xs.Perm (redex.parts ++ others)) :
    view b.unit b.restrict (Prenex.body b xs) = bag xs := by
  have hit := redex.split.1
  cases h : redex.parts with
  | nil => exact absurd h redex.nonempty
  | cons p tail =>
    rw [h] at perm hit
    have inside : p ∈ xs := perm.mem_iff.mpr (by simp)
    have atom : Atom language b p := hit p (by simp)
    cases xs with
    | nil => contradiction
    | cons x more =>
      cases more with
      | cons => rfl
      | nil =>
        obtain rfl := List.mem_singleton.mp inside
        rw [Prenex.body]
        cases p with
        | apply f args =>
          simp only [Atom,ScopedBags.atomic,ScopedBags.atomLabel,Bool.and_eq_true,bne_iff_ne] at atom
          unfold view
          split <;> simp_all
        | _ => contradiction

variable [laws : BlockLanguage language b]
include laws

theorem checked (c : Check) (ok : ∀ t ∈ redex.parts, c.holds language b 0 (.base b.proc) t) :
    ∀ t ∈ redex.result, c.holds language b 0 (.base b.proc) t :=
  redex.row.outputsSorted.result redex.keys
    (redex.row.inputsSorted.offers redex.row.stamped redex.row.notTested redex.hit ok)

theorem members (ok : Members language b free bound redex.parts) :
    Members language b free bound redex.result :=
  redex.checked (.sorted free bound) ok

omit laws in
/-- Firing in a new bag keeps exactly the selected part. The actual
remainder may carry the new order, so record the witness and permutation. -/
theorem fire {xs others : List Pattern} (perm : xs.Perm (redex.parts ++ others)) :
    ∃ final : Bindings, ∃ actual : List Pattern, actual.Perm others ∧
      final.find? (·.1 == redex.rest) = some (redex.rest,bag actual) ∧
      StepValid env language (bag xs) (.rule redex.index final []) (bag (redex.result ++ actual)) := by
  obtain ⟨_,empty,transfer⟩ := redex.split
  obtain ⟨actual,reorder,moved⟩ := transfer _ _ perm
  let final := ScopedBags.Frames.replace redex.rest (bag actual) redex.bs
  have hit : final ∈ matchPattern redex.rule.left (bag xs) := by
    rw [redex.row.left,matchPattern_iff_matchRel]
    exact .collection (by decide) moved
  have found : final.find? (·.1 == redex.rest) = some (redex.rest,bag actual) := by
    unfold final
    rw [ScopedBags.Frames.find_replace,empty]
    simp
  refine ⟨final,actual,reorder,found,.rule (final := final) redex.found ?_ ?_ ?_⟩
  · apply (Fixed.included redex.row.capture _).subset
    rwa [matchRule_eq_matchPattern redex.row.capture]
  · rw [redex.row.noPremises]
    exact .nil _
  · rw [MatchedOccurrences.schematic_reduct redex.row.noPremises hit redex.row.supplied
        redex.row.reads,redex.row.right,products found]
    dsimp only [final]
    rw [replacement empty redex.row.independent]
    rfl

theorem act (ρ : ℕ → ℕ) {xs others : List Pattern}
    (perm : xs.Perm ((redex.change ρ).parts ++ others))
    (typed : Members language b free bound xs) :
    ∃ target, Present env language b redex (Prenex.body b xs) target ∧
      EquationEquiv (engineBasePremises RelationEnv.empty) language target (bag ((redex.change ρ).result ++ others)) := by
  let shifted := redex.change ρ
  obtain ⟨final,actual,reorder,found,step⟩ := shifted.fire (env := env) perm
  refine ⟨bag (shifted.result ++ actual),⟨.rule redex.index final [],0,_,ρ,?_,?_,selected_diff perm reorder⟩,?_⟩
  · rw [shifted.presents perm]
    exact step
  · rw [shifted.presents perm]
    exact inspect_rule shifted.found shifted.row.left found _
  · have formed : Members language b free bound (shifted.result ++ actual) := by
      intro p mem
      rcases List.mem_append.mp mem with left | right
      · exact shifted.members (fun _ h => typed _ (perm.symm.subset (List.mem_append_left _ h))) p left
      · exact typed p (perm.symm.subset (List.mem_append_right _ (reorder.subset right)))
    exact derivedInstance_equivalent
      (DerivedInstance.bagPerm_of_sorted ⟨free,bound,laws.bag_typed (elementsHaveType_iff.mpr formed)⟩
        (reorder.append_left _))

end Selected

structure Profile (language : LanguageDef.Source) (b : Block) (carrier : GrammarRule) : Prop
    extends BlockLanguage language b where
  ordinary : b.multisets = []
  ordinaryUnits : b.emptyUnits = []
  closed : ScopedBags.dataClosed language b.proc
  rigid : RigidArguments.rigid language [b.name]
  driver : ∃ r ∈ language.rewrites, ScopedBags.under r b.restrict = true
  rows : ∀ r ∈ language.rewrites, action language b carrier r = true ∨ ScopedBags.under r b.restrict = true

variable {carrier : GrammarRule}

/-- The selected occurrences are tracked through the whole block proof.
A redex in these reactions is a renaming of the particular matched
redex. In particular no simulation changes the action label. -/
def Profile.reactions (profile : Profile language b carrier) (env : RelationEnv)
    (selected : Selected language b) :
    Reactions language b (Present env language b selected) := by
  letI := profile.toBlockLanguage
  exact
    { Redex := ℕ → ℕ
      parts := fun ρ => (selected.change ρ).parts
      result := fun ρ => (selected.change ρ).result
      rename := fun ρ θ => ρ ∘ θ
      parts_rename := by
        intro ρ θ
        simp [Selected.change,List.map_map,Function.comp_def,rename_comp]
      result_rename := by
        intro ρ θ
        simp [Selected.result_change,List.map_map,Function.comp_def,rename_comp]
      atoms := fun ρ _ m => atom_decomposes profile.ordinaryUnits ((selected.change ρ).split.1 _ m)
      result_members := fun ρ typed => (selected.change ρ).members typed
      result_objects := fun ρ obj => (selected.change ρ).checked .object obj
      freeIn_result := by
        intro ρ i t mem free
        by_contra absent
        push Not at absent
        exact (selected.change ρ).checked (.omits i) absent _ mem free
      canonical := by
        intro free bound _ fuel ρ typed obj
        refine ⟨ρ,?_,?_⟩
        · conv_lhs => rw [← List.map_id (selected.change ρ).parts]
          exact List.map_congr_left fun _ m =>
            (atom_fixed profile.ordinary profile.closed ((selected.change ρ).split.1 _ m)
              (typed _ m) (obj _ m) fuel).symm
        · rw [List.forall₂_same]
          exact fun _ _ => .refl _
      react := fun {_ _} ρ {_ _} h typed _ => selected.act ρ h typed
      restrict := by
        rintro s t ⟨w,n,ps,ρ,step,seen,perm⟩
        obtain ⟨r,mem,ok⟩ := profile.driver
        obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
        obtain ⟨x,y,_,row⟩ := ScopedBags.under_checked ok
        refine ⟨Delegates.above x y i (view b.unit b.restrict s) t w,n+1,ps,ρ,?_,?_,perm⟩
        · simp only [view,↓reduceIte]
          exact row.lift found step
        · simp [view,Delegates.above,scope,inspect,seen,Selection.above] }

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
