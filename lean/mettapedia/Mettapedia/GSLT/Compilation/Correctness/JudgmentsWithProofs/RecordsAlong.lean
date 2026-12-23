module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.LargerVocabularies
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Statements

/-!
# What an inference records does not depend on the vocabulary

`Page.recorded` computes from the premises and the conclusion of an inference what a proof has to record. It looks at
the places of the unknowns and at the sort parameters, and both stay the same when the page is read in a larger
vocabulary (`Page.recorded_along`).
-/

@[expose] public section

set_option autoImplicit false

/-! ## Changing the operations of a scheme -/

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

variable {P Q N : Type} (change : P → Q)

mutual
theorem heads_mapHeads : ∀ tree : Term (P ⊕ N),
    heads (mapHeads (Sum.map change id) tree) = (heads tree).map (Sum.map change id)
  | .idx _ => rfl
  | .node head fields => congrArg (List.cons (Sum.map change id head)) (headsFields_mapHeads fields)

theorem headsFields_mapHeads : ∀ fields : Fields (P ⊕ N),
    headsFields (mapFieldHeads (Sum.map change id) fields) = (headsFields fields).map (Sum.map change id)
  | .nil => rfl
  | .cons _ tree rest =>
      (congrArg₂ (· ++ ·) (heads_mapHeads tree) (headsFields_mapHeads rest)).trans List.map_append.symm
end

theorem variables_mapHeads : ∀ fields : Fields (P ⊕ N),
    variables? (mapFieldHeads (Sum.map change id) fields) = variables? fields
  | .nil => rfl
  | .cons 0 (.idx i) rest => congrArg (Option.map (i :: ·)) (variables_mapHeads rest)
  | .cons (_ + 1) _ _ => rfl
  | .cons 0 (.node _ _) _ => rfl

theorem distinct_mapHeads (depth : Nat) (fields : Fields (P ⊕ N)) :
    distinct depth (mapFieldHeads (Sum.map change id) fields) = distinct depth fields := by
  unfold distinct
  rw [variables_mapHeads]

mutual
theorem rigid_mapHeads (depth : Nat) : ∀ tree : Term (P ⊕ N),
    rigid depth (mapHeads (Sum.map change id) tree) = (rigid depth tree).map (Sum.map change id)
  | .idx _ => rfl
  | .node (.inl p) fields => by
      change Sum.inl (change p) :: rigidFields depth (mapFieldHeads (Sum.map change id) fields) =
        Sum.inl (change p) :: (rigidFields depth fields).map (Sum.map change id)
      rw [rigidFields_mapHeads]
  | .node (.inr n) fields => by
      change (if distinct depth (mapFieldHeads (Sum.map change id) fields) then [Sum.inr n] else []) =
        (if distinct depth fields then [Sum.inr n] else []).map (Sum.map change id)
      rw [distinct_mapHeads]
      split <;> rfl

theorem rigidFields_mapHeads (depth : Nat) : ∀ fields : Fields (P ⊕ N),
    rigidFields depth (mapFieldHeads (Sum.map change id) fields) = (rigidFields depth fields).map (Sum.map change id)
  | .nil => rfl
  | .cons binders tree rest =>
      (congrArg₂ (· ++ ·) (rigid_mapHeads (depth + binders) tree) (rigidFields_mapHeads depth rest)).trans
        List.map_append.symm
end

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

/-! ## The sort parameters at an operation -/

namespace Mettapedia.GSLT.LanguageDef.Parametric

variable {H K : Sorts} {h : Extends H K} {V : Type} {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h cs ds)

theorem Inclusion.parameters_arguments {a : Scheme H Constructor} {b : Scheme K Constructor}
    (eq : b = a.weaken h Constructor.map) (τ : Parameter a.names → Ty H V) :
    (b.names.attach.flatMap fun x => (Inclusion.arguments eq τ x).parameters) =
      a.names.attach.flatMap fun x => (τ x).parameters := by
  subst eq
  rfl

theorem Inclusion.parameters_operator (o : Constructor.Operator cs V) : (f.operator o).parameters = o.parameters := by
  cases o with
  | declared o => exact Inclusion.parameters_arguments (f.entry o.index) o.arguments
  | _ => rfl

end Mettapedia.GSLT.LanguageDef.Parametric

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (headsFields headsFields_mapHeads rigidFields
  rigidFields_mapHeads)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (changeHead Head)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities)
open FamilyImports (RelationMap)
open RecordedProofs

variable {H K : Sorts} {h : Extends H K} {U : Type}

/-! ## The computation, step by step -/

section Steps
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} (f : Inclusion h cs ds)
  {rs : Schemes H Relation} {ts : Schemes K Relation} (g : RelationMap h rs ts) {A : Frame (Constructor.signature cs U)}

theorem ofHeads_moved {N : Type} (hs : List (Head (Constructor.signature cs U) ⊕ N)) :
    ofHeads (hs.map (Sum.map (changeHead (f.morphism U)) id)) = ofHeads hs := by
  have sorts : ((hs.map (Sum.map (changeHead (f.morphism U)) id)).flatMap
      (Sum.elim (fun p => p.2.val.parameters) fun _ => [])) =
        hs.flatMap (Sum.elim (fun p => p.2.val.parameters) fun _ => []) := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun head _ => ?_
    cases head with
    | inl p => exact f.parameters_operator p.2.val
    | inr n => rfl
  have terms : ((hs.map (Sum.map (changeHead (f.morphism U)) id)).filterMap (Sum.elim (fun _ => none) some)) =
      hs.filterMap (Sum.elim (fun _ => none) some) := by
    rw [List.filterMap_map]
    refine List.filterMap_congr fun head _ => ?_
    cases head <;> rfl
  exact congrArg₂ Known.mk sorts terms

variable {g} (heads : ∀ o : Occurrence rs U, (g.occurrence o).parameters = o.parameters)
include heads

theorem mentioned_moved (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    mentioned (carried f g bs j) = mentioned j := by
  refine congrArg₂ Known.add (congrArg (Known.mk · []) (heads j.head)) ?_
  refine (congrArg (fun fields => ofHeads (headsFields fields)) (skeleton_carried f g bs j)).trans ?_
  rw [headsFields_mapHeads]
  exact ofHeads_moved f _

theorem determined_moved (depth : Nat) (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    determined depth (carried f g bs j) = determined depth j := by
  refine congrArg₂ Known.add (congrArg (Known.mk · []) (heads j.head)) ?_
  refine (congrArg (fun fields => ofHeads (rigidFields depth fields)) (skeleton_carried f g bs j)).trans ?_
  rw [rigidFields_mapHeads]
  exact ofHeads_moved f _

omit heads in
variable (g) in
/-- A premise, read in the larger vocabulary. -/
abbrev movedPremise (p : HypotheticalPremise (arities cs rs U) A []) :
    HypotheticalPremise (arities ds ts U) (movedFrame f A) [] :=
  ⟨p.binders.map (Ty.weaken h), p.hypotheses.map (carried f g p.binders), carried f g p.binders p.judgment⟩

theorem inputs_moved (p : HypotheticalPremise (arities cs rs U) A []) : inputs (movedPremise f g p) = inputs p := by
  have base : ((p.binders.map (Ty.weaken h)).flatMap Ty.parameters) = p.binders.flatMap Ty.parameters := by
    rw [List.flatMap_map]
    exact List.flatMap_congr fun _ _ => rfl
  change (p.hypotheses.map (carried f g p.binders)).foldr (fun j K => (mentioned j).add K)
    ⟨(p.binders.map (Ty.weaken h)).flatMap Ty.parameters, []⟩ = _
  rw [List.foldr_map, base]
  exact congrArg (fun step => p.hypotheses.foldr step _)
    (funext fun j => funext fun K => congrArg (Known.add · K) (mentioned_moved f heads p.binders j))

variable [DecidableEq U] [DecidableEq A.Names]

omit heads [DecidableEq A.Names] in
theorem sortsOfTerms_moved (K : Known U A.Names) :
    sortsOfTerms (A := movedFrame f A) K = sortsOfTerms (A := A) K := by
  have scopes (n : A.Names) : (((movedFrame f A).arity n).1.all fun b => b.parameters.all (· ∈ K.sorts)) =
      (A.arity n).1.all fun b => b.parameters.all (· ∈ K.sorts) :=
    List.all_map
  refine congrArg (Known.add K) (congrArg (Known.mk · []) ?_)
  refine (congrArg (fun keep => (K.terms.filter keep).flatMap fun n => ((movedFrame f A).arity n).2.parameters)
    (funext scopes)).trans ?_
  exact List.flatMap_congr fun _ _ => rfl

omit heads [DecidableEq A.Names] in
theorem close_moved (K : Known U A.Names) : close (A := movedFrame f A) K = close (A := A) K :=
  congrArg (fun step => step^[K.terms.length] K) (funext (sortsOfTerms_moved f))

omit heads in
theorem require_moved (need : Known U A.Names) (stage : Stage U A.Names) :
    Stage.require (A := movedFrame f A) need stage = Stage.require (A := A) need stage := by
  simp only [Stage.require, close_moved f]

omit heads [DecidableEq A.Names] in
theorem learn_moved (found : Known U A.Names) (stage : Stage U A.Names) :
    Stage.learn (A := movedFrame f A) found stage = Stage.learn (A := A) found stage := by
  simp only [Stage.learn, close_moved f]

theorem visit_moved (stage : Stage U A.Names) (p : HypotheticalPremise (arities cs rs U) A []) :
    Stage.visit (A := movedFrame f A) stage (movedPremise f g p) = Stage.visit (A := A) stage p := by
  have asked : Stage.require (A := movedFrame f A) (inputs (movedPremise f g p)) stage =
      Stage.require (A := A) (inputs p) stage :=
    (congrArg (fun need => Stage.require (A := movedFrame f A) need stage) (inputs_moved f heads p)).trans
      (require_moved f _ _)
  have found : determined (movedPremise f g p).binders.length (movedPremise f g p).judgment =
      determined p.binders.length p.judgment := by
    change determined (p.binders.map (Ty.weaken h)).length _ = _
    rw [List.length_map]
    exact determined_moved f heads _ p.binders p.judgment
  refine (congrArg₂ (fun known stage => Stage.learn (A := movedFrame f A) known stage) found asked).trans ?_
  exact learn_moved f _ _

/-- **An inference records the same in the larger vocabulary.** -/
theorem record_moved (ps : List (HypotheticalPremise (arities cs rs U) A [])) (c : JudgmentAt (arities cs rs U) A [])
    (rest : Known U A.Names) :
    record (A := movedFrame f A) (ps.map (movedPremise f g)) (carried f g [] c) rest = record (A := A) ps c rest := by
  have visits (stage : Stage U A.Names) : (ps.map (movedPremise f g)).foldl (Stage.visit (A := movedFrame f A)) stage =
      ps.foldl (Stage.visit (A := A)) stage := by
    rw [List.foldl_map]
    exact congrArg (fun step => ps.foldl step stage) (funext fun stage => funext fun p => visit_moved f heads stage p)
  unfold record
  rw [visits, mentioned_moved f heads [] c, require_moved, require_moved]
end Steps

/-! ## Pages -/

section Pages
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor}
  (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds)) {decl tests : Schemes H Relation}
  (L : Page cs decl tests)

namespace Page

instance [decided : ∀ s, DecidableEq (L.Parameters s)] : ∀ s, DecidableEq ((L.along f).Parameters s) := decided

instance [decided : ∀ s, DecidableEq (L.frame s).Names] : ∀ s, DecidableEq ((L.along f).frame s).Names := decided

variable [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names)

omit [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names] in
theorem claims_along (s : L.Site) :
    (L.along f).claims s = (L.claims s).map (movedPremise f (both h decl tests)) := by
  refine List.map_map.trans (Eq.trans (List.map_congr_left fun a _ => ?_) List.map_map.symm)
  rfl

theorem record_along (s : L.Site) : record (A := movedFrame f (L.frame s)) ((L.along f).claims s)
    (carried f (both h decl tests) [] (L.conclusion s)) (rest s) = L.recorded rest s := by
  have heads (o : Occurrence (table decl tests) (L.Parameters s)) :
      ((both h decl tests).occurrence o).parameters = o.parameters := by
    obtain ⟨i | e, τ⟩ := o <;> rfl
  rw [claims_along]
  exact record_moved f heads (L.claims s) (L.conclusion s) (rest s)

/-- **What a proof has to record does not depend on the vocabulary.** -/
theorem recorded_along (s : (L.along f).Site) : (L.along f).recorded rest s = L.recorded rest s :=
  L.record_along f rest s

end Page
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
