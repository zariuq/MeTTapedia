module

public import Mettapedia.GSLT.Compilation.Correctness.FormationChoices
public import Mettapedia.GSLT.Compilation.Correctness.EquationFirings
public import Mettapedia.GSLT.Compilation.Correctness.GuardedFamilies

/-!
# Checked formations of ordinary equations

Read an equation once at the sorts of its two sides, validating its
written collection operators and every dependency occurrence. For
each enabled orientation, read the very guard frame and instruction
list of the compiled law. The local scope of an in-place premise
can depend on the direction in which a question is asked.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.EquationFormation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence
open ScopedEquationExecution (Orientation orientedRule)
open LbnfDecode (Decode)
open TypedOccurrenceReader (Reading Annotations positions specialize written)
open TypedOccurrences (Demand)
open ParametricDecode (heads)
open DeclaredApplications (Prepared)

variable {l : LanguageDef.Source}

/-- The whole premise tree, including nested iterations, is compared
at the active scope. This same comparison applies to a rewrite. -/
def aligned : List TypeExpr → ToTransform.Test → Demand → Bool
  | active,.solve _ p,d => aligned active p d
  | active,.step n ctx ..,.call bs a b =>
    bs.length == n && match ctx with
      | none => decide (active <:+ bs)
      | some (slots,t) => bs == slots ++ active && a == t && b == t
  | _,.relation _ args,.relation types => args.fields.length == types.length
  | _,.fresh _ _,.fresh => true
  | active,.each n _ _ p,.each scope _ d =>
    scope.length == n && decide (active <:+ scope ∨ scope <:+ active) &&
      aligned (TypedOccurrences.nested active scope) p d
  | _,_,_ => false

def agrees (tests : List ToTransform.Test) (demands : List Demand) : Bool :=
  tests.length == demands.length && (tests.zip demands).all (fun p => aligned [] p.1 p.2)

theorem agrees_iff {tests ds} :
    agrees tests ds ↔ List.Forall₂ (fun t d => aligned [] t d = true) tests ds := by
  induction tests generalizing ds with
  | nil => cases ds <;> simp [agrees]
  | cons t ts ih =>
    cases ds with
    | nil => simp [agrees]
    | cons d ds =>
      rw [List.forall₂_cons,← ih]
      simp only [agrees,beq_iff_eq,Bool.and_eq_true,List.length_cons,Nat.succ.injEq,
        List.zip_cons_cons,List.all_cons,and_left_comm]

def tests : EquationFirings.Reading → Option (List ToTransform.Test)
  | .disabled => none
  | .rule _ code => some code.tests
  | .scoped _ _ _ ts _ => some ts

def initial (r : RewriteRule) : EquationFirings.Reading → Frame
  | .scoped _ spec .. => EquationClosure.guardFrame .schematic r spec
  | _ => Inputs.schematic.start r

def atSide (q : Equation) (dir : Orientation) :=
  (EquationFirings.declareWith .schematic q).atSide dir

/-- A disabled orientation contributes no calls. It does not assert
that the converse of another successful equation instance is false. -/
structure Direction (q : Equation) (dir : Orientation) where
  demands : List Demand
  matched : match tests (atSide q dir) with
    | none => demands = []
    | some ts => ts.length = q.premises.length ∧ agrees ts demands

theorem Direction.covers {q dir} (d : Direction q dir) {ts}
    (used : tests (atSide q dir) = some ts) :
    ts.length = q.premises.length ∧
      List.Forall₂ (fun t goal => aligned [] t goal = true) ts d.demands := by
  have observed := d.matched
  rw [used] at observed
  exact ⟨observed.1,agrees_iff.mp observed.2⟩

/-- The order used for sort reconstruction. The original equation
remains the one supplied to both matchers. -/
def inOrder (first : Orientation) (q : Equation) : Equation :=
  ContextualApplications.asEquation (orientedRule q first) .forward

def relative : Orientation → Orientation → Orientation
  | .forward, side => side
  | .reverse, .forward => .reverse
  | .reverse, .reverse => .forward

@[simp] theorem relative_twice (first side : Orientation) :
    relative first (relative first side) = side := by cases first <;> cases side <;> rfl

theorem ordered_rule (first side : Orientation) (q : Equation) :
    orientedRule (inOrder first q) (relative first side) = orientedRule q side := by
  cases first <;> cases side <;> first | rfl |
    simp [inOrder,relative,ContextualApplications.asEquation,orientedRule,Function.comp_def]

private theorem raw_order (first : Orientation) (q : Equation) :
    EquationSemantics.readsRaw (inOrder first q) = EquationSemantics.readsRaw q := by
  cases first
  · rfl
  · cases h : q.bindings <;> simp [inOrder,ContextualApplications.asEquation,orientedRule,
      EquationSemantics.readsRaw,EquationSemantics.nullary,h,ScopedEquationExecution.exchangeBindings,
      Function.comp_def,ScopedEquationExecution.exchangeOccurrence,Bool.and_comm]

/-- Changing the sorting endpoint preserves both exact instructions,
including any disabled direction and the binder sites of its guard. -/
theorem ordered_matcher (first side : Orientation) (q : Equation) :
    atSide (inOrder first q) (relative first side) = atSide q side := by
  simp only [atSide,EquationFirings.atSide_declareWith,EquationFirings.orient,
    EquationClosure.usable,raw_order,ordered_rule]

abbrev Types (R : Reading l) := TypedOccurrenceReader.SortChoices (heads R.source.families)
abbrev Schema (R : Reading l) := ParametricDecode.Rule (Ty (heads R.source.families) (Parameter []))

def table (q : Equation) (dir : Orientation)
    (uses : TypedOccurrenceReader.Occurrences (orientedRule q .forward)) :
    CaptureContexts.Context :=
  let r := orientedRule q dir
  let side := match dir with | .forward => RulePatternSite.left | .reverse => .right
  let matched := uses.sites.filterMap fun v =>
    if v.occurrence.site == side then some (v.occurrence.name,v.scope) else none
  let names := match atSide q dir with
    | .scoped _ spec .. => spec.dependencies
    | _ => matched ++ r.bindings.toList.flatMap fun spec =>
        spec.dependencies.filter (fun p => ReferenceStep.hasPremiseUse spec p.1)
  (uses.sites.map fun x => (x.occurrence,x.scope)).foldl (CaptureContexts.receive r) names

variable (R : Reading l)

def direction (q : Equation) (dir : Orientation)
    (uses : TypedOccurrenceReader.Occurrences (orientedRule q .forward))
    (s : Schema R) (ts : Types R) : Decode (Direction q dir) := do
  let r := orientedRule q dir
  match seen : tests (atSide q dir) with
  | none => return ⟨[],by rw [seen]⟩
  | some instructions =>
    let ctx := table q dir uses
    let hs ← CaptureContexts.hypotheses _ (initial r (atSide q dir)) ctx r.premises s.hypotheses
    let (ps,_) ← TypedOccurrenceReader.reconstruct R.source.signature {s with hypotheses := hs} ts
    let demanded ← ps.mapM (TypedOccurrenceReader.Obligation.shape ctx)
    if size : instructions.length = q.premises.length then
      if agree : agrees instructions demanded then return ⟨demanded,by rw [seen]; exact ⟨size,agree⟩⟩
      else throw s!"a compiled premise of {q.name} and its formation have different scopes"
    else throw s!"the number of compiled premises of {q.name} differs from the declaration"

/-- The declarations for an individual check use the full signature
of the language, leaving all other source positions independent. -/
def declarations (s : Schema R) : ParametricDecode.Declarations (heads R.source.families) :=
  {R.source.signature with rules := [⟨[],.nil,s⟩]}

structure Choice (q : Equation) where
  annotations : Annotations l
  schema : Schema R
  site : FamilyFormation.Site (declarations R schema)
  occurrences : TypedOccurrenceReader.Occurrences (orientedRule q .forward)
  forward : Direction q .forward
  reverse : Direction q .reverse


/-- Compare carrier spellings before adding inferred binder arguments.
An inferred permutation of two local arguments can change the written
term of an application without changing any collection occurrence. -/
structure Origin where
  written : Equation
  projected : Equation

def sourceOf (w : Origin) : Option Prepared := do
  let law ← (ContextualApplications.lowerEquation w.written).toOption
  (DeclaredApplications.prepare (orientedRule law .forward)).toOption

def rawOf (w : Origin) : Option Prepared :=
  (DeclaredApplications.prepare (orientedRule w.projected .forward)).toOption

def retains (w : Origin) (a : Annotations l) : Bool :=
  match sourceOf w, rawOf w with
  | some src,some raw =>
    match CollectionViews.apply (l := l) raw a.collections with
    | .error _ => false
    | .ok chosen => CarrierChoices.selects (CoreReduction.bareLabels l) src raw chosen
  | _,_ => false

theorem retains_iff (w : Origin) (a : Annotations l) :
    retains w a ↔ ∃ src raw chosen,
      sourceOf w = some src ∧ rawOf w = some raw ∧
      CollectionViews.apply (l := l) raw a.collections = .ok chosen ∧
      CarrierChoices.Selection (CoreReduction.bareLabels l) src raw chosen := by
  unfold retains
  cases h : sourceOf w with
  | none => simp
  | some src =>
    cases raw : rawOf w with
    | none => simp
    | some p =>
      cases selected : CollectionViews.apply (l := l) p a.collections with
      | error msg => simp [selected]
      | ok v => simp [selected,CarrierChoices.selects_iff]

def prepare (w : Origin) (q : Equation) (a : Annotations l) : Decode (Schema R) := do
  let r := orientedRule q .forward
  let raw ← written r
  let expanded ← specialize l r a raw.val
  unless TypedSourceContexts.equationBody q == TypedSourceContexts.equationBody w.projected &&
      retains w a do throw s!"the written equation or a collection head changed at {q.name}"
  ParametricImports.preparedRule (heads R.source.families) expanded true

theorem prepared {w : Origin} {q : Equation} {a s} (ok : prepare R w q a = .ok s) :
    TypedSourceContexts.equationBody q = TypedSourceContexts.equationBody w.projected ∧
    retains w a ∧ ∃ raw chosen,
      DeclaredApplications.prepare (orientedRule q .forward) = .ok raw ∧
      specialize l (orientedRule q .forward) a raw = .ok chosen ∧
      ParametricImports.preparedRule (heads R.source.families) chosen true = .ok s := by
  unfold prepare at ok
  cases checked : written (orientedRule q .forward) with
  | error msg => simp only [checked,bind,Except.bind] at ok; contradiction
  | ok raw =>
    simp only [checked,bind,Except.bind] at ok
    cases selected : specialize l (orientedRule q .forward) a raw.val with
    | error msg => rw [selected] at ok; contradiction
    | ok chosen =>
      simp only [selected] at ok
      split at ok
      · rename_i retained
        obtain ⟨eq,kept⟩ := Bool.and_eq_true_iff.mp retained
        exact ⟨beq_iff_eq.mp eq,kept,_,_,raw.property,selected,ok⟩
      · contradiction

/-- A reading certifies one original law. The two orientations share
the same sort witness and carrier choices. -/
structure ReadingAt (w : Origin) (q : Equation) where
  choice : Choice R q
  exactSource : prepare R w q choice.annotations = .ok choice.schema

/-- Reindex the demands of the same formation to the written matcher. -/
def ReadingAt.atMatcher {R : Reading l} {w : Origin} {first : Orientation} {q : Equation}
    (r : ReadingAt R w (inOrder first q)) (side : Orientation) : Direction q side := by
  let both : (d : Orientation) → Direction (inOrder first q) d
    | .forward => r.choice.forward
    | .reverse => r.choice.reverse
  let d := both (relative first side)
  refine ⟨d.demands,?_⟩
  have matched := d.matched
  have same : (inOrder first q).premises = q.premises := by cases first <;> rfl
  rw [ordered_matcher,same] at matched
  exact matched

def atSorts (w : Origin) (q : Equation) (a : Annotations l) (ts : Types R) : Decode (ReadingAt R w q) := do
  let raw ← written (orientedRule q .forward)
  match ok : prepare R w q a with
  | .error msg => throw msg
  | .ok s =>
    let p ← SortInference.constraints R.source.signature s
    let d := declarations R s
    let i : FamilyFormation.Position d := ⟨0,Nat.zero_lt_succ _⟩
    match valid : FamilyFormation.validate d i ts with
    | .error msg => throw msg
    | .ok b =>
      let uses ← positions _ raw.val raw.property p ts (s.context.map Prod.fst)
      let up ← direction R q .forward uses s ts
      let down ← direction R q .reverse uses s ts
      if (tests (atSide q .forward)).isNone && (tests (atSide q .reverse)).isNone then
        throw s!"neither direction of {q.name} can be read"
      return ⟨⟨a,s,⟨i,ts,b,valid⟩,uses,up,down⟩,ok⟩

def menu (q : Equation) (n : Nat) : Decode (List (Annotations l)) := do
  let r := orientedRule q .forward
  let raw ← written r
  let choices := CollectionViews.options l raw.val
  let names := TypedSourceContexts.missing (FormationChoices.schema r)
  let all := FormationChoices.contexts (SortEnumeration.ordinary l.typeNames n) names
  let contexts := match R.extras r with
    | .error _ => all
    | .ok ctx => if ctx ∈ all then all else ctx :: all
  return contexts.flatMap fun extra => choices.map fun cs => ⟨extra,cs⟩

def proposals (w : Origin) (q : Equation) (n : Nat) (a : Annotations l) :
    Decode (List (Decode (ReadingAt R w q))) := do
  let s ← prepare R w q a
  let p ← SortInference.constraints R.source.signature s
  let available := SortEnumeration.sorts R.source.families [] n
  return (SortEnumeration.choices p available).map (atSorts R w q a)

def results {α : Type} (xs : List (Decode α)) : List α := xs.filterMap Except.toOption

/-- Report an open question at a finite level separately from a
successful formation. No incomplete search gives a negative judgment. -/
def inspect (w : Origin) (q : Equation) (n : Nat) : Decode (List (ReadingAt R w q)) := do
  let alternatives ← menu R q n
  let attempts := alternatives.map (proposals R w q n)
  let tried := (results attempts).flatten
  let seen := results tried
  if seen.isEmpty then
    match tried with
    | .error reason :: _ => throw reason
    | _ =>
      match attempts with
      | .error reason :: _ => throw reason
      | _ => throw s!"no formation at stage {n}"
  return seen

theorem witnessed {w : Origin} {q : Equation} (r : ReadingAt R w q) :
    FamilyFormation.Formed (declarations R r.choice.schema)
      r.choice.site.position r.choice.site.arguments r.choice.site.body :=
  (FamilyFormation.validate_iff ..).mp r.choice.site.checked

/-- Every checked sort assignment for this law and its premises solves
the sort equations of that same expanded declaration. -/
theorem solved {w : Origin} {q : Equation} {a ts result}
    (ok : atSorts R w q a ts = .ok result) :
    ∃ src s p, written (orientedRule q .forward) = .ok src ∧ prepare R w q a = .ok s ∧
      SortInference.constraints R.source.signature s = .ok p ∧ FamilyFormation.Solved p ts := by
  unfold atSorts at ok
  cases h : written (orientedRule q .forward) with
  | error msg => rw [h] at ok; contradiction
  | ok raw =>
    refine ⟨raw,?_⟩
    simp only [h,bind,Except.bind] at ok
    split at ok
    · contradiction
    · rename_i s prep
      cases sp : SortInference.constraints R.source.signature s with
      | error msg => rw [sp] at ok; contradiction
      | ok p =>
        refine ⟨s,p,rfl,prep,sp,?_⟩
        simp only [sp] at ok
        split at ok
        · contradiction
        · rename_i b validation
          obtain ⟨q,hq,saved⟩ := ((FamilyFormation.validate_iff ..).mp validation).sorts
          have same : q = p := Except.ok.inj (hq.symm.trans sp)
          subst q
          exact saved

theorem offered {w : Origin} {q : Equation} {a ts result}
    (ok : atSorts R w q a ts = .ok result) :
    ∃ n, ∀ m ≥ n, ∃ inputs, menu R q m = .ok inputs ∧ a ∈ inputs := by
  obtain ⟨raw,s,_,hr,p,_⟩ := solved R ok
  obtain ⟨_,_,r,_,found,marked,_⟩ := prepared R p
  obtain rfl := Except.ok.inj (raw.property.symm.trans found)
  obtain ⟨valid,candidates⟩ := FormationChoices.specialized marked
  obtain ⟨n,ctx⟩ := FormationChoices.contexts_eventually valid
  refine ⟨n,fun m le => ?_⟩
  unfold menu
  simp only [hr,bind,Except.bind,pure,Except.pure,Except.ok.injEq,exists_eq_left']
  refine List.mem_flatMap.mpr ⟨a.extra,?_,List.mem_map.mpr ⟨_,candidates,rfl⟩⟩
  split
  · exact ctx m le
  · split
    · exact ctx m le
    · exact List.mem_cons_of_mem _ (ctx m le)

/-- One finite level covers the assignment of formal sorts, the
selection of every collection and the remaining constructor variables. -/
theorem persists {w : Origin} {q : Equation} {a ts result}
    (ok : atSorts R w q a ts = .ok result) :
    ∃ n, ∀ m ≥ n, ∃ rs, inspect R w q m = .ok rs ∧ result ∈ rs := by
  obtain ⟨k,forms⟩ := offered R ok
  obtain ⟨_,s,p,_,prep,hp,valid⟩ := solved R ok
  obtain ⟨j,types⟩ := SortEnumeration.choices_eventually R.source.families [] valid
  refine ⟨max k j,fun m le => ?_⟩
  obtain ⟨inputs,menuOk,known⟩ := forms m (le_trans (le_max_left _ _) le)
  let attempts := inputs.map (proposals R w q m)
  let vals := (SortEnumeration.choices p (SortEnumeration.sorts R.source.families [] m)).map
    (atSorts R w q a)
  have ys : vals ∈ results attempts := by
    refine List.mem_filterMap.mpr ⟨proposals R w q m a,List.mem_map_of_mem known,?_⟩
    simp [proposals,prep,hp,bind,Except.bind,pure,Except.pure,vals,Except.toOption]
  have yes : result ∈ results (results attempts).flatten := by
    refine List.mem_filterMap.mpr ⟨.ok result,List.mem_flatten.mpr ⟨vals,ys,?_⟩,rfl⟩
    exact List.mem_map.mpr ⟨ts,types m (le_trans (le_max_right _ _) le),ok⟩
  have someValue : (results (results attempts).flatten).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem yes)
  refine ⟨_,?_,yes⟩
  simp only [inspect,menuOk,bind,Except.bind]
  split
  · rename_i empty
    exact (Bool.false_ne_true (someValue.symm.trans empty)).elim
  · rfl

end Mettapedia.GSLT.Compilation.Correctness.EquationFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.EquationFormation.persists
