module

public import Mettapedia.GSLT.Compilation.GuestWitnessRestriction
public import Mettapedia.GSLT.Compilation.EvaluationRootProfile
import all Mettapedia.GSLT.Compilation.EvaluationRootProfile

/-! # Recursive premises stay in the guest constructor alphabet

A congruence premise may call on an entire matched variable or construct
its input from variables already bound. Its returned bindings can supply
later premises and the result. The finite source checks allow arbitrary
proof depth and term depth. The external rows are inspected only at their
left heads; their premises and effects need no examination.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars liftBVars_zero)
open EvaluationMachineLowering.RootExecution
open EvaluationMachineLowering.Administration (possibleHead possibleHead_of_matchRule)
open private captured_ground substituted_ground from Mettapedia.GSLT.Compilation.EvaluationRootProfile

/-- A template constructs an object from the variables supplied so far. -/
def builds (a : Alphabet) (names : List String) (p : Pattern) :=
  ranked a true p && isMatchCorrectAux p && (freeVars p).all names.contains

/-- Each recursive call uses earlier bindings. Match its result before checking the next call. -/
def flow (a : Alphabet) (names : List String) : List Premise → Pattern → Bool
  | [],rhs => builds a names rhs
  | .congruence s t :: ps,rhs => builds a names s && isMatchCorrectAux t && flow a (names ++ freeVars t) ps rhs
  | _::_,_ => false

def ruleClosed (a : Alphabet) (r : RewriteRule) :=
  r.bindings.isNone && isMatchCorrectAux r.left && flow a (freeVars r.left) r.premises r.right

def disjointHead (a : Alphabet) (r : RewriteRule) :=
  a.all (fun e => !(possibleHead e.1 r.left))

private def Bound (a : Alphabet) (b : Bindings) (names : List String) :=
  ∀ x ∈ names, Ground a (applyBindings b (.fvar x))

private theorem retained {a : Alphabet} {b c : Bindings} {names : List String}
    (ok : Bound a b names) (larger : BindingsExtends b c) : Bound a c names := by
  intro x hx
  have prev := ok x hx
  cases h : b.find? (·.1 == x) with
  | none => simp [applyBindings,h,Ground,ranked] at prev
  | some e =>
    obtain ⟨y,v⟩ := e
    have same : y = x := by simpa using List.find?_some h
    subst y
    simpa [applyBindings,larger x v h] using (show Ground a v by simpa [applyBindings,h] using prev)

private theorem build_ground {a : Alphabet} {names : List String} {p : Pattern} {b : Bindings}
    (ok : builds a names p = true) (bound : Bound a b names) : Ground a (applyBindings b p) := by
  obtain ⟨⟨shape,_⟩,vars⟩ := (by simpa only [builds,Bool.and_eq_true] using ok : _ ∧ _)
  exact substituted_ground b p shape (fun x mem => bound x (List.contains_iff_mem.mp (List.all_eq_true.mp vars _ mem)))

/-- A call's input, read at sites that bind every metavariable outside every binder, is its plain instance. -/
private theorem input_at_capture (sites : Pattern) (b : Bindings) (s t : Pattern) (simple : isMatchCorrectAux s = true)
    (rooted : ∀ name depth, captureDepth name 0 sites = some depth → depth = 0) :
    applyBindingsMoved? sites b (stepDepth sites (.congruence s t)) s = some (applyBindings b s) :=
  instantiate_source sites b (premise := .congruence s t) (by
    cases s with
    | fvar => rfl
    | _ => exact Bool.and_eq_true_iff.mpr ⟨notDeeper_of_binderFree sites _ (binderFree_of_isMatchCorrectAux _ simple),
        keepsCaptures_of_captureDepth_zero rooted _⟩) rfl

private abbrev Runner := Pattern → List (Witness × Pattern)

/-- A sequence of premises has the same ordered evidence against either recursive
runner. Its substitution constructs a guest result even after several nested calls. -/
private theorem premises {a : Alphabet} {first second : Runner} (env : RelationEnv) (guest combined : LanguageDef.Source)
    (agree : ∀ s, Ground a s → second s = first s)
    (stays : ∀ s, Ground a s → ∀ e ∈ first s, Ground a e.2)
    (sites : Pattern) (rooted : ∀ name depth, captureDepth name 0 sites = some depth → depth = 0) :
    ∀ (ps : List Premise) (rhs : Pattern) (names : List String) (b : Bindings),
    flow a names ps rhs = true → Bound a b names →
    premisesAtUsing env combined second sites b ps = premisesAtUsing env guest first sites b ps ∧
      ∀ e ∈ premisesAtUsing env guest first sites b ps, Ground a (applyBindings e.2 rhs) := by
  intro ps
  induction ps with
  | nil =>
    intro rhs names b ok known
    exact ⟨rfl,by intro e h; cases List.mem_singleton.mp h; exact build_ground ok known⟩
  | cons p ps ih =>
    intro rhs names b ok known
    cases p <;> try contradiction
    case congruence source target =>
      obtain ⟨⟨usable,pat⟩,later⟩ := (by simpa only [flow,Bool.and_eq_true] using ok : _ ∧ _)
      have sourceShape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp usable).1).2
      have obj := build_ground usable known
      have input := input_at_capture sites b source target sourceShape rooted
      have equal : premiseAtUsing env combined second sites b (.congruence source target) =
          premiseAtUsing env guest first sites b (.congruence source target) := by
        simp [premiseAtUsing,isBase,stepEndpoints,input,agree _ obj]
      have next (e) (mem : e ∈ premiseAtUsing env guest first sites b (.congruence source target)) :
          Bound a e.2 (names ++ freeVars target) := by
        have unfolded : premiseAtUsing env guest first sites b (.congruence source target) =
            (first (applyBindings b source)).flatMap (fun step => (matchPattern target step.2).filterMap fun matched =>
              (mergeBindings b matched).map fun result => (.premiseStep step.1 step.2 matched result, result)) := by
          simp [premiseAtUsing, isBase, stepEndpoints, input]
        rw [unfolded] at mem
        obtain ⟨step,stepped,matchesAt⟩ := List.mem_flatMap.mp mem
        obtain ⟨delta,matched,returned⟩ := List.mem_filterMap.mp matchesAt
        cases merged : mergeBindings b delta with
        | none => simp [merged] at returned
        | some final =>
          obtain rfl := Option.some.inj (by simpa only [merged,Option.map_some] using returned)
          have targetObj := stays _ obj step stepped
          rw [← matchPattern_correct matched pat] at targetObj
          have newKnown := captured_ground delta target pat targetObj
          intro x hx
          rcases List.mem_append.mp hx with old | newName
          · exact retained known (fun _ _ h => mergeBindings_subsumed_left merged h) x old
          · exact retained newKnown (fun _ _ h => mergeBindings_subsumed_right merged h) x newName
      simp only [premisesAtUsing,equal]
      constructor
      · apply List.flatMap_congr
        intro e h
        rw [(ih _ _ _ later (next e h)).1]
      · intro e h
        obtain ⟨part,hpart,tail,htail,rfl⟩ := (by simpa only [List.mem_flatMap,List.mem_map] using h : ∃ _, _ ∧ ∃ _, _ ∧ _)
        exact (ih _ _ _ later (next part hpart)).2 tail htail

/-- A binding site that binds each of its metavariables outside every binder. -/
private def Flat (site : Pattern) : Prop :=
  ∀ name depth, captureDepth name 0 site = some depth → depth = 0

private theorem flatList {name : String} :
    ∀ {sites : List Pattern} {depth : Nat}, (∀ site ∈ sites, Flat site) →
      captureDepthList name 0 sites = some depth → depth = 0
  | [], _, _, found => by simp [captureDepthList] at found
  | site :: sites, depth, flat, found => by
      simp only [captureDepthList] at found
      split at found
      · rename_i k here
        cases found
        exact flat site (by simp) name _ here
      · exact flatList (fun other member => flat other (by simp [member])) found

/-- The sites a closed guest rule's premises add bind outside every binder too. -/
private theorem flat_premiseSites {a : Alphabet} :
    ∀ (premises : List Premise) (names : List String) (right : Pattern) (sites : List Pattern),
      flow a names premises right = true → (∀ site ∈ sites, Flat site) →
      ∀ site ∈ premises.foldl (fun sites premise => sites ++ premiseSites sites premise) sites, Flat site
  | [], _, _, _, _, flat => flat
  | .congruence source target :: premises, names, right, sites, flows, flat => by
      simp only [flow, Bool.and_eq_true] at flows
      obtain ⟨⟨_, correct⟩, rest⟩ := flows
      apply flat_premiseSites premises _ right _ rest
      intro site member
      simp only [List.mem_append, premiseSites, List.mem_singleton] at member
      rcases member with old | rfl
      · exact flat site old
      · have outside : stepDepth (.apply "" sites) (.congruence source target) = 0 := by
          simp only [stepDepth]
          cases source with
          | fvar x =>
              simp only [inPlaceDepth, captureDepth]
              cases found : captureDepthList x 0 sites with
              | none => rfl
              | some depth => simpa using flatList flat found
          | _ => rfl
        intro name depth found
        simp only [outside, captureDepth, Nat.add_zero] at found
        exact captureDepth_of_binderFree name 0 target (binderFree_of_isMatchCorrectAux _ correct) depth found
  | .freshness _ :: _, _, _, _, flows, _ => by simp [flow] at flows
  | .scopedStep _ :: _, _, _, _, flows, _ => by simp [flow] at flows
  | .relationQuery _ _ :: _, _, _, _, flows, _ => by simp [flow] at flows
  | .forAll _ _ _ :: _, _, _, _, flows, _ => by simp [flow] at flows

/-- **A closed guest rule binds every metavariable outside every binder.** -/
private theorem captureDepth_zero_of_closed {a : Alphabet} {r : RewriteRule} (valid : ruleClosed a r = true)
    (name : String) {depth : Nat} (found : captureDepth name 0 (captureSites r) = some depth) : depth = 0 := by
  obtain ⟨⟨_, pat⟩, safe⟩ := (by simpa only [ruleClosed, Bool.and_eq_true] using valid : _ ∧ _)
  simp only [captureSites, captureSitesOf, captureDepth] at found
  exact flatList (flat_premiseSites r.premises _ r.right [r.left] safe (by
    intro site member
    simp only [List.mem_singleton] at member
    subst member
    exact fun name depth found =>
      captureDepth_of_binderFree name 0 _ (binderFree_of_isMatchCorrectAux _ pat) depth found)) found

private def outcomes (env : RelationEnv) (lang : LanguageDef.Source) (run : Runner) (i : Nat) (r : RewriteRule) (s : Pattern) :=
  (matchRule r s).flatMap fun b =>
    (premisesAtUsing env lang run (captureSites r) b r.premises).filterMap fun e =>
      (ruleReduct? r e.2).map (fun t => (Witness.rule i b e.1,t))

private theorem closed_row {a : Alphabet} {first second : Runner} (env : RelationEnv) (guest combined : LanguageDef.Source)
    (agree : ∀ s, Ground a s → second s = first s) (stays : ∀ s, Ground a s → ∀ e ∈ first s, Ground a e.2)
    (i : Nat) (r : RewriteRule) (valid : ruleClosed a r = true) (s : Pattern) (ground : Ground a s) :
    outcomes env combined second i r s = outcomes env guest first i r s ∧
      ∀ e ∈ outcomes env guest first i r s, Ground a e.2 := by
  obtain ⟨⟨plain,pat⟩,safe⟩ := (by simpa only [ruleClosed,Bool.and_eq_true,Option.isNone_iff_eq_none] using valid : _ ∧ _)
  have exactMatch := matchRule_eq_matchPattern (leftByCapture_of_binderFree plain (binderFree_of_isMatchCorrectAux _ pat)) s
  have run (b : Bindings) (matched : b ∈ matchRule r s) :=
    premises env guest combined agree stays (captureSites r) (fun name _ found => captureDepth_zero_of_closed valid name found)
      r.premises r.right (freeVars r.left) b safe
      (captured_ground b r.left pat ((matchPattern_correct (exactMatch ▸ matched) pat).symm ▸ ground))
  have right (ps : List Premise) : ∀ names, flow a names ps r.right = true → isMatchCorrectAux r.right = true := by
    induction ps with
    | nil => intro vars h; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    | cons hd tl ih =>
      intro vars h
      cases hd <;> simp only [flow,Bool.and_eq_true,Bool.false_eq_true] at h
      case congruence => exact ih _ h.2
  have build (b : Bindings) : ruleReduct? r b = some (applyBindings b r.right) := by
    rw [ruleReduct?_of_undeclared plain (keepsCaptures_of_captureDepth_zero
        (fun name _ found => captureDepth_zero_of_closed valid name found) r.right),
      applyBindingsScoped_zero_of_binderFree _ _ _ (binderFree_of_isMatchCorrectAux _ (right _ _ safe))]
  constructor
  · apply List.flatMap_congr
    intro b hb
    rw [(run b hb).1]
  · intro e mem
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨ps,hps,returned⟩ := List.mem_filterMap.mp h
    rw [build] at returned
    cases Option.some.inj returned
    exact (run b hb).2 ps hps

/-- Read off the actual prefix, then inspect every remaining rule for interference
at a guest root. The test compares whole rows, including their premises. -/
def check (a : Alphabet) (guest combined : LanguageDef.Source) : Bool :=
  decide (guest.rewrites <+: combined.rewrites) && guest.rewrites.all (ruleClosed a) &&
    (combined.rewrites.drop guest.rewrites.length).all (disjointHead a)

theorem steps {a : Alphabet} {guest combined : LanguageDef.Source} (ok : check a guest combined = true)
    (env : RelationEnv) (fuel : Nat) : ∀ s, Ground a s →
      stepsAt env combined fuel s = stepsAt env guest fuel s ∧
        ∀ e ∈ stepsAt env guest fuel s, Ground a e.2 := by
  obtain ⟨⟨pre,rules⟩,extra⟩ := (by simpa only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using ok : _ ∧ _)
  obtain ⟨suffix,ht⟩ := pre
  have table := ht.symm
  rw [table,List.drop_left] at extra
  induction fuel with
  | zero => intro s _; exact ⟨rfl,by simp [stepsAt]⟩
  | succ fuel ih =>
    intro s grounded
    let block (lang : LanguageDef.Source) (i : Nat) := (lang.rewrites[i]?).elim [] (fun r => outcomes env lang (stepsAt env lang fuel) i r s)
    have read (lang : LanguageDef.Source) : stepsAt env lang (fuel+1) s = (List.range lang.rewrites.length).flatMap (block lang) := by
      rw [stepsAt]
      apply List.flatMap_congr
      intro i _
      cases h : lang.rewrites[i]? <;> simp [block,h,outcomes]
    rw [read,read]
    have left (i) (hi : i ∈ List.range guest.rewrites.length) :
        block combined i = block guest i ∧ ∀ e ∈ block guest i, Ground a e.2 := by
      let r := guest.rewrites[i]'(List.mem_range.mp hi)
      have atGuest : guest.rewrites[i]? = some r := List.getElem?_eq_getElem (List.mem_range.mp hi)
      have atCombined : combined.rewrites[i]? = some r := by simpa only [table,List.getElem?_append_left (List.mem_range.mp hi)] using atGuest
      simpa only [block,atGuest,atCombined,Option.elim_some] using
        closed_row env guest combined (fun x hx => (ih x hx).1) (fun x hx => (ih x hx).2) i r
          (rules r (List.mem_of_getElem? atGuest)) s grounded
    have noExtra (j) (hj : j ∈ List.range suffix.length) : block combined (guest.rewrites.length+j) = [] := by
      let r := suffix[j]'(List.mem_range.mp hj)
      have atSuffix : suffix[j]? = some r := List.getElem?_eq_getElem (List.mem_range.mp hj)
      have atCombined : combined.rewrites[guest.rewrites.length+j]? = some r := by
        simpa [table,List.getElem?_append_right] using atSuffix
      have empty : matchRule r s = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hit
        obtain ⟨head,xs,rfl,registered⟩ := ground_root grounded
        have rejected := List.all_eq_true.mp (extra r (List.mem_of_getElem? atSuffix)) (head,xs.length) registered
        simp [possibleHead_of_matchRule hit] at rejected
      simp [block,atCombined,outcomes,empty]
    constructor
    · rw [show combined.rewrites.length = guest.rewrites.length + suffix.length by simp [table],List.range_add,List.flatMap_append,List.flatMap_map]
      rw [List.flatMap_eq_nil_iff.mpr (fun x h => noExtra x h),List.append_nil]
      exact List.flatMap_congr (fun i h => (left i h).1)
    · intro e mem
      obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp mem
      exact (left i hi).2 e he

/-- No target witness from a guest object can contain a control rule, even at
an inner recursive premise. Its exact source witness and ground result persist. -/
theorem witnesses {a : Alphabet} {guest combined : LanguageDef.Source} (ok : check a guest combined = true)
    (env : RelationEnv) {s t : Pattern} (ground : Ground a s) {w : Witness} :
    Fixed.StepValid env combined s w t ↔ Fixed.StepValid env guest s w t := by
  constructor <;> intro valid
  · have mem := mem_stepsAt_of_stepValid env combined valid le_rfl
    rw [(steps ok env _ s ground).1] at mem
    exact stepValid_of_mem_stepsAt env guest mem
  · have mem := mem_stepsAt_of_stepValid env guest valid le_rfl
    rw [← (steps ok env _ s ground).1] at mem
    exact stepValid_of_mem_stepsAt env combined mem

theorem guest_only {a : Alphabet} {guest combined : LanguageDef.Source} (ok : check a guest combined = true)
    (env : RelationEnv) {s t : Pattern} (ground : Ground a s) {w : Witness} (v : Fixed.StepValid env combined s w t) :
    insideRows guest.rewrites.length w = true := by
  obtain ⟨suffix,ht⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact ((guest_witness_iff ht.symm w).mp ((witnesses ok env ground).mp v)).2

theorem move {a : Alphabet} {guest combined : LanguageDef.Source} (ok : check a guest combined = true)
    (env : RelationEnv) {s t : Pattern} (ground : Ground a s) :
    Fixed.Step env combined s t ↔ Fixed.Step env guest s t := exists_congr fun _ => witnesses ok env ground

theorem preserves {a : Alphabet} {guest combined : LanguageDef.Source} (ok : check a guest combined = true)
    (env : RelationEnv) {s t : Pattern} (ground : Ground a s) (h : Fixed.Step env guest s t) : Ground a t := by
  obtain ⟨w,h⟩ := h
  exact (steps ok env w.depth s ground).2 (w,t) (mem_stepsAt_of_stepValid env guest h le_rfl)

theorem paths {a : Alphabet} {guest combined : LanguageDef.Source} (ok : check a guest combined = true)
    (env : RelationEnv) {s t : Pattern} (ground : Ground a s) :
    Relation.ReflTransGen (Fixed.Step env combined) s t ↔ Relation.ReflTransGen (Fixed.Step env guest) s t := by
  constructor <;> intro path
  · suffices h : Relation.ReflTransGen (Fixed.Step env guest) s t ∧ Ground a t from h.1
    induction path with
    | refl => exact ⟨.refl,ground⟩
    | tail _ h ih =>
      have actual := (move ok env ih.2).mp h
      exact ⟨ih.1.tail actual,preserves ok env ih.2 actual⟩
  · suffices h : Relation.ReflTransGen (Fixed.Step env combined) s t ∧ Ground a t from h.1
    induction path with
    | refl => exact ⟨.refl,ground⟩
    | tail _ h ih => exact ⟨ih.1.tail ((move ok env ih.2).mpr h),preserves ok env ih.2 h⟩

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation
