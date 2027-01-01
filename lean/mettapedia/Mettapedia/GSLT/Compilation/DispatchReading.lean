module

public import Mettapedia.GSLT.Compilation.RecursiveGuestIsolation
public import Mettapedia.OSLF.MeTTaIL.CanonicalCongruence
import all Mettapedia.GSLT.Compilation.RecursiveGuestIsolation
import all Mettapedia.GSLT.Compilation.EvaluationRootProfile

/-!
# Two readings of a ranked dispatch service

The isolation check permits several recursive premises. Each request
uses names already bound, including those in earlier replies. On a
ground guest tree the actual matches are canonical, even when a pattern
repeats a variable. Thus every intermediate binding and every selected
child witness can be kept when changing the input convention.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation

open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep
open Substitution (freeVars)
open EvaluationMachineLowering.RootExecution
open private Flat flatList captureDepth_zero_of_closed Bound retained build_ground input_at_capture
  from Mettapedia.GSLT.Compilation.RecursiveGuestIsolation
open private captured_ground from Mettapedia.GSLT.Compilation.EvaluationRootProfile

variable {a : Alphabet} {r : RewriteRule} {s t : Pattern}

private theorem canonical {p : Pattern} (ground : Ground a p) : p.hasCanonicalBinderMetadata := by
  induction p using Pattern.inductionOn with
  | happly op xs ih =>
    exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff xs).mpr
      (fun child mem => ih child mem (ground_children ground child mem))
  | _ => simp [Ground,ranked] at ground

private theorem zero {sites : Pattern} (flat : Flat sites) :
    stepDepth sites (.congruence s t) = 0 := by
  cases s <;> try rfl
  case fvar x =>
    simp only [stepDepth,inPlaceDepth]
    cases h : captureDepth x 0 sites with
    | none => rfl
    | some k => exact flat _ _ h

private theorem flatRequests {ps : List Premise} {names : List String} {rhs : Pattern}
    (ok : flow a names ps rhs) {before : List Pattern} (prior : ∀ p ∈ before, Flat p) :
    ∀ p ∈ ps.foldl (fun seen q => seen ++ Inputs.inputSites q ++ premiseSites seen q) before,
      Flat p := by
  induction ps generalizing names before with
  | nil => exact prior
  | cons q ps ih =>
    cases q <;> try contradiction
    case congruence x y =>
      obtain ⟨⟨_,target⟩,more⟩ := (by simpa only [flow,Bool.and_eq_true] using ok : _ ∧ _)
      refine ih more ?_
      intro p mem
      rcases List.mem_append.mp mem with early | here
      · rcases List.mem_append.mp early with old | added
        · exact prior _ old
        · obtain ⟨name,_,rfl⟩ := List.mem_map.mp added
          intro key amount h
          simp [captureDepth] at h
          exact h.2.symm
      · obtain rfl := List.mem_singleton.mp here
        have flat : Flat (.apply "" before) := fun _ _ h => flatList prior h
        intro key amount h
        simp only [zero flat, captureDepth,Nat.add_zero] at h
        exact captureDepth_of_binderFree _ 0 _ (binderFree_of_isMatchCorrectAux _ target) _ h

private theorem flatSites (ok : ruleClosed a r) (i : Inputs) : Flat (i.sites r) := by
  cases i with
  | literal => exact fun name _ h => captureDepth_zero_of_closed ok name h
  | schematic =>
    obtain ⟨⟨plain,pat⟩,safe⟩ := (by
      simpa only [ruleClosed,Bool.and_eq_true,Option.isNone_iff_eq_none] using ok : _ ∧ _)
    intro name d h
    simp only [Inputs.sites,Inputs.sitesOf,dependencySites,plain,ite_self,captureDepth] at h
    refine flatList (flatRequests safe ?_) h
    intro x member
    obtain rfl := List.mem_singleton.mp member
    exact fun _ _ seen =>
      captureDepth_of_binderFree _ _ _ (binderFree_of_isMatchCorrectAux _ pat) _ seen

private theorem written (ok : ruleClosed a r) (i : Inputs) (b : Bindings) :
    ruleReduct? r b i = some (applyBindings b r.right) := by
  have result {ps : List Premise} {names : List String} (safe : flow a names ps r.right) :
      isMatchCorrectAux r.right := by
    induction ps generalizing names with
    | nil => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).2
    | cons hd tl ih =>
      cases hd <;> try contradiction
      exact ih (Bool.and_eq_true_iff.mp safe).2
  obtain ⟨⟨plain,_⟩,safe⟩ := (by
    simpa only [ruleClosed,Bool.and_eq_true,Option.isNone_iff_eq_none] using ok : _ ∧ _)
  have read : ruleReduct? r b i = applyBindingsMoved? (i.sites r) b 0 r.right := by
    cases i <;> simp [ruleReduct?,Inputs.sites,plain]
  rw [read,applyBindingsMoved?_of_keepsCaptures
       (keepsCaptures_of_captureDepth_zero (flatSites ok i) _),
      applyBindingsScoped_zero_of_binderFree _ _ _ (binderFree_of_isMatchCorrectAux _ (result safe))]

private theorem supplied {names : List String} {b : Bindings}
    (ok : builds a names s) (held : Bound a b names) : Inputs.missing b s = [] := by
  have same {p : Pattern} (valid : isMatchCorrectAux p) : freeVars p = p.freeFvarNames := by
    induction p using Pattern.inductionOn with
    | hfvar | hbvar => simp [freeVars,Pattern.freeFvarNames]
    | happly _ xs children =>
      simp only [freeVars,Pattern.freeFvarNames,Pattern.freeFvarNamesList_eq_flatMap]
      exact List.flatMap_congr fun p m => children _ m ((isMatchCorrectListAux_iff_forall _).mp valid _ m)
    | _ => contradiction
  obtain ⟨⟨_,pat⟩,names⟩ := (by simpa only [builds,Bool.and_eq_true] using ok : _ ∧ _)
  rw [same pat] at names
  have all : ∀ x ∈ s.freeFvarNames, (b.lookup x).isNone = false := by
    intro x member
    have tree := held x (List.contains_iff_mem.mp (List.all_eq_true.mp names _ member))
    cases h : b.find? (·.1 == x) with
    | none => simp [applyBindings,h,Ground,ranked] at tree
    | some e => simp [Bindings.lookup,h]
  rw [Inputs.missing,List.filter_eq_nil_iff.mpr (fun x mem => by simp [all x mem])]
  rfl

private theorem atRoot {v : Pattern} {x : String} {d n : Nat}
    (pat : isMatchCorrectAux t) (hit : Fixed.Capture n t s x d v) : d = n := by
  induction hit with
  | here => rfl
  | argument m _ _ ih => exact ih ((isMatchCorrectListAux_iff_forall _).mp pat _ m)
  | _ => contradiction

private theorem output {sites : Pattern} (flat : Flat sites) (i : Inputs) (pat : isMatchCorrectAux t)
    {v : Pattern} (ground : Ground a v) (entered : Option Bindings) :
    i.outputs ⟨sites,none,0⟩ (i.level ⟨sites,none,0⟩ (.congruence s t)) t v entered =
      matchPattern t v := by
  cases i with
  | literal => rfl
  | schematic =>
    apply Fixed.outputs _ _ (canonical ground)
    intro x d u cap
    rw [atRoot pat cap]
    left
    change stepDepth sites (.congruence s t) = _
    rw [zero flat]
    cases h : captureDepth x 0 sites with
    | none => rfl
    | some k => exact (flat _ _ h).symm

private theorem request {sites : Pattern} (flat : Flat sites) (i : Inputs) (pat : isMatchCorrectAux s)
    {b : Bindings} (filled : Inputs.missing b s = []) (final : Bindings) :
    i.request? ⟨sites,none,0⟩ b (i.level ⟨sites,none,0⟩ (.congruence s t)) s final =
      some (applyBindings b s) := by
  have sent := input_at_capture sites b s t pat (fun _ _ h => flat _ _ h)
  cases i with
  | literal => exact sent
  | schematic =>
    rw [Inputs.request?,Fixed.supplied filled]
    exact sent

private theorem combine (i : Inputs) {b delta : Bindings} (filled : Inputs.missing b s = [])
    (before : Canonical.Values b) (after : Canonical.Values delta) (final : Bindings) :
    i.resolve? b s delta final = mergeBindings b delta := by
  cases i with
  | literal => rfl
  | schematic =>
    rw [Inputs.resolve?,Fixed.supplied filled]
    exact (Canonical.merge before after).1

private theorem joined {b delta c : Bindings} {names : List String} (prior : Bound a b names)
    (pat : isMatchCorrectAux t) {v : Pattern} (ground : Ground a v) (hit : delta ∈ matchPattern t v)
    (merged : mergeBindings b delta = some c) : Bound a c (names ++ freeVars t) := by
  have reply := captured_ground delta t pat ((matchPattern_correct hit pat).symm ▸ ground)
  intro x mem
  rcases List.mem_append.mp mem with old | newName
  · exact retained prior (fun _ _ h => mergeBindings_subsumed_left merged h) x old
  · exact retained reply (fun _ _ h => mergeBindings_subsumed_right merged h) x newName

private theorem frame (plain : r.bindings = none) (i : Inputs) :
    i.start r = ⟨i.sites r,none,0⟩ := by cases i <;> simp [Inputs.start,Address.start,plain,Inputs.sites]

private theorem next (p : Pattern) (i : Inputs) : i.next ⟨p,none,0⟩ = ⟨p,none,0⟩ := by cases i <;> rfl

variable {l : LanguageDef.Source} {env : Engine.RelationEnv} {i : Inputs}
  (closed : l.rewrites.all (ruleClosed a)) (j : Inputs)

mutual
private theorem moveGround (closed : l.rewrites.all (ruleClosed a)) (j : Inputs)
    {s t : Pattern} (ground : Ground a s) (w : Witness) (valid : i.StepValid env l s w t) :
    Ground a t ∧ j.StepValid env l s w t := by
  cases valid with
  | @rule _ _ k r b last ws chosen hit ps out =>
    have ok := List.all_eq_true.mp closed r (List.mem_of_getElem? chosen)
    obtain ⟨⟨plain,pat⟩,safe⟩ := (by
      simpa only [ruleClosed,Bool.and_eq_true,Option.isNone_iff_eq_none] using ok : _ ∧ _)
    have capture := leftByCapture_of_binderFree plain (binderFree_of_isMatchCorrectAux _ pat)
    have same := MatchedOccurrences.identical (s := s) (r := r) (.inr capture) (.inl (canonical ground))
    rw [same] at hit
    have clean := LinearCongruence.canonical_match capture (canonical ground) hit
    have raw := (matchRule_eq_matchPattern capture s) ▸ hit
    have bound := captured_ground b r.left pat ((matchPattern_correct raw pat).symm ▸ ground)
    rw [frame plain] at ps
    obtain ⟨result,other⟩ := moveCalls closed j (flatSites ok i) (flatSites ok j) safe bound clean ws ps
    rw [written ok i,Option.some.injEq] at out
    subst t
    exact ⟨result,.rule chosen (by rwa [same]) (by rwa [frame plain]) (written ok j last)⟩
termination_by structural w

private theorem moveCalls (closed : l.rewrites.all (ruleClosed a)) (j : Inputs)
    {first second rhs : Pattern} (src : Flat first) (dst : Flat second)
    {ps : List Premise} {names : List String} {b final : Bindings}
    (safe : flow a names ps rhs) (bound : Bound a b names) (clean : Canonical.Values b)
    (ws : List Witness) (valid : i.PremisesValid env l ⟨first,none,0⟩ b ps ws final) :
    Ground a (applyBindings final rhs) ∧ j.PremisesValid env l ⟨second,none,0⟩ b ps ws final := by
  cases valid with
  | nil => exact ⟨build_ground safe bound,.nil _⟩
  | @cons _ _ mid _ p ps one rest premise tail =>
    cases p <;> try contradiction
    case congruence s t =>
      obtain ⟨⟨build,pat⟩,more⟩ := (by simpa only [flow,Bool.and_eq_true] using safe : _ ∧ _)
      have shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp build).1).2
      have given := supplied build bound
      cases premise with
      | base kind => contradiction
      | @step _ _ delta _ _ _ _ _ v sub ends ask child got merged =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ends)
        have eq := Option.some.inj ((request src i shape given mid).symm.trans ask)
        subst eq
        obtain ⟨reply,checked⟩ := moveGround closed j (build_ground build bound) sub child
        rw [output src i pat reply] at got
        have extra : Canonical.Values delta := by
          apply (Canonical.matching Canonical.identity [] 0 _ v (canonical reply)).values
          rwa [matchPatternReading_identity]
        rw [combine i given clean extra] at merged
        have extended := joined bound pat reply got merged
        have clean' := (Canonical.merge clean extra).2 mid merged
        rw [next] at tail
        obtain ⟨result,other⟩ := moveCalls closed j src dst more extended clean' rest tail
        exact ⟨result,.cons (.step rfl (request dst j shape given mid) checked
          (by rwa [output dst j pat reply]) (by rwa [combine j given clean extra]))
          (by rwa [next])⟩
termination_by structural ws
end

/-- All calls made by an isolated service have determined inputs.
Every choice of rule, premise and returned value is preserved. -/
theorem witness_iff (closed : l.rewrites.all (ruleClosed a)) (env : Engine.RelationEnv)
    (ground : Ground a s) {w : Witness} :
    Fixed.StepValid env l s w t ↔ StepValid env l s w t :=
  ⟨fun h => (moveGround closed .schematic ground w h).2,
   fun h => (moveGround closed .literal ground w h).2⟩

theorem step_iff (closed : l.rewrites.all (ruleClosed a)) (env : Engine.RelationEnv)
    (ground : Ground a s) :
    Fixed.Step env l s t ↔ Step env l s t :=
  exists_congr fun _ => witness_iff closed env ground

#print axioms witness_iff
#print axioms step_iff

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation
