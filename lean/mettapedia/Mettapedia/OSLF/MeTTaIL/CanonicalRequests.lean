module

public import Mettapedia.OSLF.MeTTaIL.DeterminedRequests
public import Mettapedia.OSLF.MeTTaIL.CanonicalCongruence
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseCanonicalProjection

/-!
# Determined requests with repeated variables

When all calls are supplied and their answers bind no new variable, the
caller keeps the original bindings. On canonical inputs even a repeated
head variable can be tested literally. This includes recursive requests
inside a quantified premise. The proof transports each witness unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.Canonical

open Syntax Match

variable {bs : Bindings} {sites : Pattern} {d : Nat}

theorem lookup (clean : Values bs) {x : String} {t : Pattern}
    (found : bs.lookup x = some t) : t.hasCanonicalBinderMetadata := by
  unfold Bindings.lookup at found
  cases h : bs.find? (·.1 == x) with
  | none => simp [h] at found
  | some entry =>
    have val := clean _ (List.mem_of_find?_eq_some h)
    rcases entry with ⟨_,v⟩
    simp [h] at found
    subst t
    exact val

theorem member (clean : Values bs) (x : String) {t : Pattern} (canon : t.hasCanonicalBinderMetadata) :
    Values (bindParameter bs x t) :=
  cons.mpr ⟨canon,fun e m => clean e (List.mem_filter.mp m).1⟩

private theorem movedList (c d : Nat) {xs ys : List Pattern}
    (clean : Pattern.hasCanonicalBinderMetadataList xs)
    (moved : xs.mapM (moveBVars c d) = some ys) : Pattern.hasCanonicalBinderMetadataList ys := by
  induction xs generalizing ys with
  | nil => cases moved; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at moved
    obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp moved
    obtain ⟨zs,hzs,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    obtain ⟨hx,hxs⟩ := Bool.and_eq_true_iff.mp clean
    exact Bool.and_eq_true_iff.mpr ⟨move hx hy,ih hxs hzs⟩

private theorem splice (clean : Values bs) {k : CollType} {tail : Option String}
    {out : List Pattern × Option String} (ok : restSpliceMoved? sites bs d k tail = some out) :
    Pattern.hasCanonicalBinderMetadataList out.1 := by
  cases tail with
  | none => cases ok; rfl
  | some x =>
    rw [restSpliceMoved?] at ok
    split at ok
    · rename_i _ _ _ found
      have canon := clean _ (List.mem_of_find?_eq_some found)
      split at ok
      · split at ok
        · obtain ⟨ys,hys,e⟩ := Option.map_eq_some_iff.mp ok
          cases e
          exact movedList _ _ canon hys
        · cases ok
          exact canon
      · cases ok; rfl
    · cases ok; rfl

mutual

theorem apply {d : Nat} (clean : Values bs) {p t : Pattern} (canon : p.hasCanonicalBinderMetadata)
    (ok : applyBindingsMoved? sites bs d p = some t) : t.hasCanonicalBinderMetadata := by
  cases p with
  | bvar => cases ok; rfl
  | fvar x =>
    rw [applyBindingsMoved?] at ok
    split at ok
    · rename_i _ _ h
      have v := clean _ (List.mem_of_find?_eq_some h)
      split at ok
      · exact move v ok
      · cases ok
        exact v
    · cases ok; rfl
  | apply =>
    rw [applyBindingsMoved?] at ok
    obtain ⟨ys,hys,e⟩ := Option.map_eq_some_iff.mp ok
    cases e
    exact applyList clean canon hys
  | lambda | multiLambda =>
    rw [applyBindingsMoved?] at ok
    obtain ⟨u,hu,e⟩ := Option.map_eq_some_iff.mp ok
    cases e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp canon
    exact Bool.and_eq_true_iff.mpr ⟨a,apply clean b hu⟩
  | subst =>
    rw [applyBindingsMoved?] at ok
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,hu,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp canon
    exact GeneralPremise.instantiateBVarAt_canonical 0 (apply clean a hu) (apply clean b hr)
  | collection =>
    rw [applyBindingsMoved?] at ok
    obtain ⟨ys,hys,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨out,hout,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    apply (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mpr
    intro x hx
    rcases List.mem_append.mp hx with first | rest
    · exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp (applyList clean canon hys) x first
    · exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp (splice clean hout) x rest
termination_by structural p

theorem applyList {d : Nat} (clean : Values bs) {ps ts : List Pattern} (canon : Pattern.hasCanonicalBinderMetadataList ps)
    (ok : applyBindingsMovedList? sites bs d ps = some ts) : Pattern.hasCanonicalBinderMetadataList ts := by
  cases ps with
  | nil => cases ok; rfl
  | cons p ps =>
    rw [applyBindingsMovedList?_cons] at ok
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,hys,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp canon
    exact Bool.and_eq_true_iff.mpr ⟨apply clean a ht,applyList clean b hys⟩
termination_by structural ps
end

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.Canonical

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.CanonicalRequests

open Syntax Match Engine BindingSupply RuleComparison
open DeterminedRequests (ready localKeys call localSites)

/-- The same call and response test as for determined requests, with the
additional check that instantiating the request keeps its labels canonical. -/
def test : Pattern → Test
  | sites, f, keys, .forAll c x p =>
      test (bodySites sites c x) (Inputs.schematic.localSites f c x p) (localKeys keys x) p
  | sites, f, keys, p => match stepEndpoints p with
    | none => false
    | some (s,_) => s.hasCanonicalBinderMetadata && ready sites f keys p
termination_by structural _ _ _ p => p

def supported (r : RewriteRule) : Bool :=
  leftByCapture r && r.bindings.isNone &&
    coincidentDepths (captureSites r) (Inputs.schematic.sites r) &&
    check (test (captureSites r)) (Inputs.schematic.start r) (initial r) r.premises

private theorem asked {sites f keys p s t} (ok : test sites f keys p)
    (ends : stepEndpoints p = some (s,t)) :
    s.hasCanonicalBinderMetadata ∧ ready sites f keys p ∧ after keys p = keys := by
  cases p <;> cases ends
  all_goals
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨a,b,rfl⟩

variable {l : LanguageDef.Source} {env : RelationEnv} {i : Inputs}
  (rules : l.rewrites.all supported) (j : Inputs)

mutual

theorem transfer (rules : l.rewrites.all supported) {s t : Pattern} (canon : s.hasCanonicalBinderMetadata) (w : Witness)
    (valid : i.StepValid env l s w t) : j.StepValid env l s w t := by
  cases valid with
  | @rule _ _ k r a b proofs found hit ps reduced =>
    have ok := List.all_eq_true.mp rules r (List.mem_of_getElem? found)
    simp only [supported,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨plain,raw⟩,depths⟩,requests⟩ := ok
    have read (m : Inputs) : m.matchLeft r s = matchRule r s := by
      cases m with
      | literal => rfl
      | schematic => exact Fixed.left (.inr plain) canon
    rw [read] at hit
    have vals := LinearCongruence.canonical_match plain canon hit
    have held := BindingSupply.matched (r := r) ((matchRule_eq_matchPattern plain s) ▸ hit)
    have eq := Fixed.reduct (r := r) (bs := b) (sameDepths depths)
      (by intro spec h; rw [raw] at h; contradiction)
    have result : ruleReduct? r b i = ruleReduct? r b j := by
      cases i <;> cases j <;> simp only [eq]
    rw [start] at ps
    obtain ⟨_,out⟩ := transferList rules held vals requests proofs ps
    exact .rule (witnesses := proofs) (initial := a) found (by rwa [read])
      (by rwa [start]) (result.symm.trans reduced)
termination_by structural w

theorem transferList (rules : l.rewrites.all supported) {sites : Pattern} {keys : List Slot} {f : Frame} {bs result : Bindings}
    {ps : List Premise} (held : Satisfies bs keys) (clean : Canonical.Values bs)
    (ok : check (test sites) f keys ps) (ws : List Witness)
    (valid : i.PremisesValid env l (location i sites f) bs ps ws result) :
    result = bs ∧ j.PremisesValid env l (location j sites f) bs ps ws result := by
  cases valid with
  | nil => exact ⟨rfl,.nil _⟩
  | @cons _ _ mid _ p ps first rest child tail =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rfl,same,answer⟩ := transferOne rules held clean one first child
    rw [next] at tail
    rw [same] at more
    obtain ⟨eq,others⟩ := transferList rules held clean more rest tail
    exact ⟨eq,.cons answer (by rw [next]; exact others)⟩
termination_by structural ws

theorem transferOne (rules : l.rewrites.all supported) {sites : Pattern} {keys : List Slot} {f : Frame} {bs result : Bindings}
    {p : Premise} (held : Satisfies bs keys) (clean : Canonical.Values bs)
    (ok : test sites f keys p) (w : Witness)
    (valid : i.PremiseValid env l (location i sites f) bs p w result) :
    result = bs ∧ after keys p = keys ∧ j.PremiseValid env l (location j sites f) bs p w result := by
  cases valid with
  | base h _ => cases p <;> simp [isBase,test,stepEndpoints] at h ok
  | @step _ _ matched _ _ _ _ _ v sub ends ask child got merged =>
    obtain ⟨cleanSource,checked,same⟩ := asked ok ends
    obtain ⟨here,reply,empty,bind⟩ := call i result v ends checked held
    rw [reply] at got
    cases empty _ got
    rw [bind] at merged
    cases merged
    obtain ⟨there,answer,_,done⟩ := call j bs v ends checked held
    have read := here.symm.trans ask
    have canon := Canonical.apply clean cleanSource read
    exact ⟨rfl,same,.step ends (there.trans read) (transfer rules canon sub child) (by rwa [answer]) done⟩
  | @forAll _ _ c x body _ _ bodies values each =>
    have canon := (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp (Canonical.lookup clean values)
    rw [localSites] at each
    refine ⟨rfl,rfl,.forAll values ?_⟩
    rw [localSites]
    exact transferEach rules held clean canon ok bodies each
termination_by structural w

theorem transferEach (rules : l.rewrites.all supported) {sites : Pattern} {keys : List Slot} {f : Frame} {bs : Bindings}
    {p : Premise} {x : String} {elements : List Pattern} (held : Satisfies bs keys)
    (clean : Canonical.Values bs) (canon : ∀ t ∈ elements, Pattern.hasCanonicalBinderMetadata t)
    (ok : test sites f (localKeys keys x) p) (ws : List Witness)
    (valid : i.ForAllValid env l (location i sites f) bs x p elements ws) :
    j.ForAllValid env l (location j sites f) bs x p elements ws := by
  cases valid with
  | nil => exact .nil
  | @cons _ _ _ _ _ _ _ head tail first rest =>
    exact .cons (transferOne rules held.member (Canonical.member clean x (canon _ List.mem_cons_self)) ok head first).2.2
      (transferEach rules held clean (fun t h => canon t (List.mem_cons_of_mem _ h)) ok tail rest)
termination_by structural ws
end

include rules in
theorem witness_iff {s t : Pattern} {w : Witness} (canon : s.hasCanonicalBinderMetadata) :
    Fixed.StepValid env l s w t ↔ StepValid env l s w t :=
  ⟨transfer .schematic rules canon w, transfer .literal rules canon w⟩

include rules in
theorem step_iff {s t : Pattern} (canon : s.hasCanonicalBinderMetadata) :
    Fixed.Step env l s t ↔ Step env l s t :=
  exists_congr fun _ => witness_iff rules canon

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.CanonicalRequests
