module

public import Mettapedia.OSLF.MeTTaIL.NewReplies
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepRuleViews

/-!
# Scoped calls with supplied inputs and fresh outputs at the root

A request can mention values bound by the caller or any earlier
answer. If each reply position introduces a new variable exactly once
at the root, the schematic matcher returns the same extension as an
ordinary structural match. No condition is placed on binder names in
the values carried between calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.RootCalls

open Syntax Match Engine CaptureBindingSpec
open RootQueries (frame)

def Ready (bs : Bindings) (s t : Pattern) : Bool :=
  (Inputs.missing bs s).isEmpty &&
    t.freeFvarNames.all (fun x => (bs.lookup x).isNone) &&
    decide t.freeFvarNames.Nodup &&
    (spineOccurrences (fun _ => 0) .right [] 0 t).all fun o => o.depth == 0

def Rooted (sites : Pattern) : Prop :=
  ∀ x d, captureDepth x 0 sites = some d → d = 0

/-- A request supplies name sites at the caller's root. The result then
occupies exactly the level selected by the step. No dependency telescope
means no additional site can override those first occurrences. -/
theorem schematic {r : RewriteRule} (plain : r.bindings = none)
    (left : binderFree r.left) (outputs : r.premises.all addsRootSites) :
    Rooted (Inputs.schematic.sites r) := by
  have grow : ∀ (ps : List Premise) (sites : List Pattern),
      (∀ s ∈ sites, Rooted s) → ps.all addsRootSites →
      ∀ s ∈ ps.foldl (fun seen p => seen ++ Inputs.inputSites p ++ premiseSites seen p) sites, Rooted s := by
    intro ps
    induction ps with
    | nil => intro sites root _; exact root
    | cons p ps ih =>
      intro sites root all
      obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp all
      refine ih _ (fun site member => ?_) rest
      rcases List.mem_append.mp member with input | answer
      · rcases List.mem_append.mp input with before | added
        · exact root _ before
        · unfold Inputs.inputSites at added
          split at added
          · cases added
          · obtain ⟨x,_,rfl⟩ := List.mem_map.mp added
            exact fun name => captureDepth_of_binderFree name 0 (.fvar x) rfl
      · exact premiseSites_root root step site answer
  have deps : dependencySites r = [] := by simp [dependencySites,plain]
  intro name depth captured
  simp only [Inputs.sites,deps,Inputs.sitesOf,captureDepth] at captured
  obtain ⟨site,inside,there⟩ := captureDepthList_some_mem captured
  exact grow r.premises [r.left] (fun p h => by
    obtain rfl := List.mem_singleton.mp h
    exact fun name => captureDepth_of_binderFree name 0 _ left) outputs site inside name depth there

#print axioms schematic

/-- A root call with no address retains the very same frame for the next premise. -/
theorem cons (environment : RelationEnv) (language : LanguageDef.Source)
    (sites : Pattern) (initial final : Bindings) (p : Premise) (ps : List Premise) :
    (∃ ws, PremisesValid environment language (frame sites) initial (p :: ps) ws final) ↔
      ∃ middle, (∃ w, PremiseValid environment language (frame sites) initial p w middle) ∧
        ∃ ws, PremisesValid environment language (frame sites) middle ps ws final :=
  premises_cons_iff environment language (frame sites) initial final p ps

theorem zero {sites : Pattern} (root : Rooted sites) (x : String) :
    (captureDepth x 0 sites).getD 0 = 0 := by
  cases h : captureDepth x 0 sites with
  | none => rfl
  | some d => exact root x d h

theorem movement {sites : Pattern} (root : Rooted sites) {bs : Bindings} {s t : Pattern}
    (ok : Ready bs s t) : NewReplies.returns (frame sites) 0 t := by
  obtain ⟨⟨_,nd⟩,atRoot⟩ := by simpa only [Ready,Bool.and_eq_true] using ok
  refine Bool.and_eq_true_iff.mpr ⟨nd,List.all_eq_true.mpr (fun o m => ?_)⟩
  have depth : o.depth = 0 := beq_iff_eq.mp (List.all_eq_true.mp atRoot o m)
  simp [frame,Frame.backward,atUse,depth,zero root,NewReplies.atOrigin]

theorem call (environment : RelationEnv) (language : LanguageDef.Source)
    (sites : Pattern) (initial final : Bindings) (source target : Pattern)
    (root : Rooted sites) (ok : Ready initial source target) :
    (∃ w, PremiseValid environment language (frame sites) initial
      (.congruence source target) w final) ↔
      ∃ candidate matched,
        Step environment language (applyBindingsScoped sites initial 0 source) candidate ∧
        matched ∈ matchPattern target candidate ∧ mergeBindings initial matched = some final := by
  have valid := movement root ok
  simp only [Ready,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,Option.isNone_iff_eq_none] at ok
  have depth : Inputs.schematic.level (frame sites) (.congruence source target) = 0 := by
    cases source <;> simp [Inputs.level,frame,stepDepth,inPlaceDepth,zero root]
  have supplied : DeterminedRequests.suppliedAt (frame sites) sites 0 source := by
    simp [DeterminedRequests.suppliedAt,frame,coincidentDepths]
  obtain ⟨send,reply,done⟩ := NewReplies.call (frame sites) ok.1.1.1 supplied valid ok.1.1.2 final
  have moved := send.trans (applyBindingsMoved?_of_keepsCaptures
    (keepsCaptures_of_captureDepth_zero root source) initial)
  rw [congruence_iff,depth]
  constructor
  · rintro ⟨u,v,b,ask,used,found,merged⟩
    obtain rfl := Option.some.inj (ask.symm.trans moved)
    rw [reply] at found
    exact ⟨v,b,used,found,(done v b found).symm.trans merged⟩
  · rintro ⟨v,b,used,found,merged⟩
    exact ⟨_,v,b,moved,used,by rwa [reply],(done v b found).trans merged⟩

#print axioms call

theorem members {env : RelationEnv} {l : LanguageDef.Source} {f : Frame}
    {bs : Bindings} {param : String} {body : Premise} {vs : List Pattern} {ws : List Witness} :
    ForAllValid env l f bs param body vs ws ↔
      List.Forall₂ (fun v w => ∃ out, PremiseValid env l f (bindParameter bs param v) body w out) vs ws := by
  constructor
  · intro ok
    induction vs generalizing ws with
    | nil => cases ok;exact .nil
    | cons v vs ih =>
      cases ok with
      | cons h t => exact .cons ⟨_,h⟩ (ih t)
  · intro pairs
    induction pairs with
    | nil => exact .nil
    | cons h _ tail =>
      obtain ⟨_,ok⟩ := h
      exact .cons ok tail

private theorem occurrence {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (pairs : List.Forall₂ R xs ys) {x : α} (atSource : x ∈ xs) : ∃ y, R x y := by
  induction pairs with
  | nil => cases atSource
  | cons h _ ih =>
    rcases List.mem_cons.mp atSource with rfl | m
    · exact ⟨_,h⟩
    · exact ih m

theorem each {env : RelationEnv} {l : LanguageDef.Source} {f : Frame}
    {bs out : Bindings} {xs param : String} {body : Premise}
    {k : CollType} {vs : List Pattern}
    (stored : bs.lookup xs = some (.collection k vs none)) :
    (∃ ws, PremisesValid env l f bs [.forAll xs param body] ws out) ↔
      out = bs ∧ ∀ v ∈ vs, ∃ w result, PremiseValid env l (Inputs.schematic.localSites f xs param body)
        (bindParameter bs param v) body w result := by
  rw [premises_cons_iff]
  constructor
  · rintro ⟨z,⟨w,ok⟩,remaining⟩
    obtain rfl := (premises_nil_iff ..).mp remaining
    cases ok with
    | base h => cases h
    | step ends => cases ends
    | forAll read all =>
      cases Option.some.inj (read.symm.trans stored)
      refine ⟨rfl,?_⟩
      intro v mem
      exact occurrence (members.mp all) mem
  · rintro ⟨eq,yes⟩
    subst out
    refine ⟨bs,?_,[],.nil _⟩
    have parts : ∃ ws, ForAllValid env l (Inputs.schematic.localSites f xs param body)
        bs param body vs ws := by
      clear stored
      induction vs with
      | nil => exact ⟨[],.nil⟩
      | cons x tail ih =>
        obtain ⟨w,r,h⟩ := yes x List.mem_cons_self
        obtain ⟨ws,ok⟩ := ih (fun z hz => yes z (List.mem_cons_of_mem _ hz))
        exact ⟨w :: ws,.cons h ok⟩
    obtain ⟨ws,all⟩ := parts
    exact ⟨.forAll ws,.forAll stored all⟩

theorem selected (env : RelationEnv) {l : LanguageDef.Source} {r : RewriteRule} {index : Nat}
    {s t : Pattern} {bs : Bindings} {xs param : String} {body : Premise} {k : CollType}
    {vs : List Pattern}
    (found : l.rewrites[index]? = some r)
    (only : ∀ (i : Nat) q, l.rewrites[i]? = some q → ∀ b ∈ Inputs.schematic.matchLeft q s, q = r)
    (matchesOne : Inputs.schematic.matchLeft r s = [bs])
    (premises : r.premises = [.forAll xs param body])
    (stored : bs.lookup xs = some (.collection k vs none))
    (result : ruleReduct? r bs .schematic = some t) (u : Pattern) :
    Step env l s u ↔ u = t ∧
      ∀ v ∈ vs, ∃ w out, PremiseValid env l
        (Inputs.schematic.localSites (Inputs.schematic.start r) xs param body)
        (bindParameter bs param v) body w out := by
  rw [step_rule_iff]
  constructor
  · rintro ⟨i,q,read,b,inside,z,children,reduced⟩
    obtain rfl := only i q read b inside
    rw [matchesOne,List.mem_singleton] at inside
    subst b
    rw [premises] at children
    obtain ⟨rfl,used⟩ := (each stored).mp children
    exact ⟨Option.some.inj (reduced.symm.trans result),used⟩
  · rintro ⟨rfl,used⟩
    exact ⟨_,_,found,bs,by rw [matchesOne];simp,bs,
      by rw [premises];exact (each stored).mpr ⟨rfl,used⟩,result⟩

#print axioms selected

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.RootCalls
