module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagReactions
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagFuel

/-!
# A scoped rule step reaches a reaction block

The inversion starts with the actual schematic witness. The selected
components become the redex. They lose their remainder only in the
redex record, and recover it in both endpoints of the block. Each
scoped premise adds a restriction, even when its display name changes.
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
open ScopedBags (scope Delegates)
open ScopedBags.Frames (bag)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff)

variable {language : LanguageDef.Source} {b : Block} {carrier : GrammarRule}
    {free : FreeTypeContext} {bound : List TypeExpr} {env : RelationEnv}
    {r : RewriteRule} {s t : Pattern} {inputs outputs : List Pattern} {rest : String}
    {i : ℕ} {initial final : Bindings} {ws : List Witness}

theorem Row.shape (row : Row language b carrier r inputs outputs rest)
    (hit : initial ∈ Inputs.schematic.matchLeft r s)
    (obj : isObjectPattern s) : ∃ xs, s = bag xs := by
  rw [Fixed.at_capture row.capture,row.left] at hit
  cases s <;> simp only [matchPatternReading,List.not_mem_nil] at hit
  rename_i kind xs tail
  by_cases same : CollType.hashBag = kind
  · subst kind
    exact ⟨xs,by rw [bag_tail_none obj]⟩
  · simp [same] at hit

theorem under_witness {x y : String} {p : ScopedStepPremise}
    (d : Delegates r b.restrict x y p)
    (hit : initial ∈ Inputs.schematic.matchLeft r s)
    (premises : PremisesValid env language (Inputs.schematic.start r) initial r.premises ws final)
    (out : ruleReduct? r final .schematic = some t) :
    ∃ binder a u w, s = .apply b.restrict [.lambda binder a] ∧
      t = scope b.restrict u ∧ StepValid env language a w u ∧
      Witness.rule i initial ws = Delegates.above x y i a u w := by
  obtain ⟨binder,a,rfl,rfl⟩ := ScopedBags.Fuel.entered d hit
  obtain ⟨w,u,child,rfl,rfl⟩ :=
    (d.toInPlace.premises_iff (s := a) (by simp) (by simp [d.separate])).mp premises
  rw [d.result] at out
  cases out
  exact ⟨_,_,_,_,rfl,rfl,child,rfl⟩

namespace Profile

variable (profile : Profile language b carrier)

def Realized (language : LanguageDef.Source) (b : Block) (free : FreeTypeContext) (bound : List TypeExpr)
    (s : Pattern) (w : Witness) (t : Pattern) : Prop :=
  HasType language free bound t (.base b.proc) ∧ isObjectPattern t = true ∧
    ∃ count, ∃ selected : Selected language b, ∃ kept seen : List Pattern,
      ReactsAt language b free bound s t count selected.parts selected.result kept ∧
      inspect language s w = some ⟨count,selected.index,seen⟩ ∧ seen.Perm selected.parts ∧
      ∀ l : StepLabel, l.admits w = true → Allows language b selected.index selected.parts bound.length l

include profile in
theorem reaction (row : Row language b carrier r inputs outputs rest) (found : language.rewrites[i]? = some r)
    (typed : HasType language free bound s (.base b.proc)) (obj : isObjectPattern s)
    (hit : initial ∈ Inputs.schematic.matchLeft r s)
    (out : ruleReduct? r initial .schematic = some t) :
    Realized language b free bound s (.rule i initial []) t := by
  let _ := profile.toBlockLanguage
  obtain ⟨xs,rfl⟩ := row.shape hit obj
  have members : Members language b free bound xs := elementsHaveType_iff.mp (profile.bag_members typed).2.2
  have objects := isObject_bag.mp obj
  rw [row.literal profile.rigid members objects] at hit
  rw [MatchedOccurrences.schematic_reduct row.noPremises hit row.supplied row.reads,row.right] at out
  rw [row.left,matchPattern_iff_matchRel] at hit
  cases hit with
  | collection _ matched =>
    obtain ⟨parts,kept,perm,_,size,located,shift⟩ :=
      ScopedBags.Frames.decompose (Atom language b) row.separate
        (fun p h _ _ m => by
          have atom := row.atomic p h
          cases p <;> try contradiction
          cases m; exact atom) matched
    obtain ⟨others,like,moved⟩ := shift parts [] (by simp)
    obtain rfl : others = [] := List.perm_nil.mp like
    let selected : Selected language b :=
      ⟨carrier,i,r,found,inputs,outputs,rest,row,parts,ScopedBags.Frames.replace rest (bag []) initial,moved,size⟩
    have produced : selected.result = outputs.map (applyBindingsScoped (captureSites r) initial 0) :=
      replacement located row.independent _
    rw [products located,← produced] at out
    cases out
    refine ⟨profile.bag_typed (elementsHaveType_iff.mpr ?_),isObject_bag.mpr ?_,
      0,selected,kept,xs.diff kept,ReactsAt.ofPerm typed members objects perm (.refl _),
      inspect_rule found row.left located xs,selected_diff perm (.refl _),?_⟩
    · intro p mem
      rcases List.mem_append.mp mem with left | right
      · exact selected.members (fun _ m => members _ (perm.symm.subset (List.mem_append_left _ m))) _ left
      · exact members p (perm.symm.subset (List.mem_append_right _ right))
    · intro p mem
      rcases List.mem_append.mp mem with left | right
      · exact selected.checked .object (fun _ m => objects _ (perm.symm.subset (List.mem_append_left _ m))) _ left
      · exact objects p (perm.symm.subset (List.mem_append_right _ right))
    · have well : Members language b free bound selected.parts :=
        fun _ m => members _ (perm.symm.subset (List.mem_append_left _ m))
      exact fun _ h => Allowance.leaf (fits_typed well) h

private theorem smaller {outer inner : Pattern} {label : String} {binder : Option String}
    (eq : outer = .apply label [.lambda binder inner]) : sizeOf inner < sizeOf outer := by
  rw [eq]
  simp only [Pattern.apply.sizeOf_spec,Pattern.lambda.sizeOf_spec,List.cons.sizeOf_spec]
  omega

include profile in
theorem realize {s t : Pattern} {bound : List TypeExpr} {w : Witness}
    (typed : HasType language free bound s (.base b.proc)) (obj : isObjectPattern s)
    (valid : StepValid env language s w t) : Realized language b free bound s w t := by
  let _ := profile.toBlockLanguage
  cases valid with
  | @rule _ _ i r initial final ws found matched premises out =>
    rcases profile.rows r (List.mem_of_getElem? found) with action | under
    · obtain ⟨_,_,_,row⟩ := checked action
      rw [row.noPremises] at premises
      cases premises
      exact profile.reaction row found typed obj matched out
    · obtain ⟨_,_,_,d⟩ := ScopedBags.under_checked under
      obtain ⟨binder,a,u,w,rfl,rfl,step,equal⟩ := under_witness (i := i) d matched premises out
      have inside := (profile.restriction_typed typed).1
      obtain ⟨typed',obj',count,selected,kept,seen,front,inspectEq,perm,allowed⟩ :=
        realize inside (isObject_restriction ▸ obj) step
      rw [equal]
      refine ⟨profile.restrict_typed typed',by rwa [scope,isObject_restriction],
        count+1,selected,kept,seen,ReactsAt.restrict_named binder inside front,?_,perm,?_⟩
      · simp [Delegates.above,inspect,inspectEq,Selection.above]
      · exact fun _ h => Allowance.outer (by simp [delegates,found,under]) allowed h
termination_by sizeOf s
decreasing_by exact smaller (label := b.restrict) (by assumption)

include profile in
theorem simulated {w : Witness} {l : StepLabel} (ok : domain language b s = true)
    (valid : StepValid env language s w t) (allowed : l.admits w = true) :
    domain language b t = true ∧
    ∃ target w' q, StepValid env language (ScopedBags.view b.unit b.restrict (canon b s)) w' target ∧
      inspect language (ScopedBags.view b.unit b.restrict (canon b s)) w' = some q ∧
      Allows language b q.index q.parts 0 l ∧ canon b target = canon b t := by
  let _ := profile.toBlockLanguage
  obtain ⟨typed,obj⟩ := admitted.mp ok
  obtain ⟨typed',obj',n,redex,kept,_,block,_,_,admission⟩ := profile.realize typed obj valid
  have front : StepBlock (profile.reactions env redex) (names b) [] s t := by
    refine ⟨n,id,kept,?_⟩
    change ReactsAt language b (names b) [] s t n (redex.change id).parts (redex.change id).result kept
    rw [redex.result_change]
    simpa [Selected.change,show rename id = id from funext rename_id] using block
  obtain ⟨target,⟨w',depth,parts,ρ,step,record,perm⟩,same⟩ :=
    simulation (profile.reactions env redex) (context b) front obj
  exact ⟨admitted.mpr ⟨typed',obj'⟩,target,w',_,step,record,
    (admission l allowed).transport (fun _ h => (h.change ρ).perm perm),same⟩

include profile in
theorem supported : ScopedBags.Fuel.Supported language := by
  intro r member
  rcases profile.rows r member with act | driver
  · obtain ⟨_,_,_,row⟩ := checked act
    exact .inl (by rw [row.noPremises]; rfl)
  · exact .inr ⟨_,driver⟩

end Profile
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
