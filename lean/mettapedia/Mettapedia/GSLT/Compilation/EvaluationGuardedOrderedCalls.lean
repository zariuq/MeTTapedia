module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedRootMenu
import all Mettapedia.GSLT.Compilation.EvaluationGuardedRootMenu
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
import Mettapedia.OSLF.MeTTaIL.StructuredQueries

/-! # Ordered schematic calls on the installed guest alphabet

A constructor clause supplies every question before the call. The reply
can compare only names occurring in its target, so canonical spelling is
needed only at those positions. A fresh continuation can pass through the
whole computation with its original binder annotations.

The comparison is at the level of lists. Each matching occurrence, every
child witness and every intermediate assignment remains in place.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep
open GeneralFirstOrderProjection (FirstOrder raw_matching_names_recursive)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar)
open Correctness
open Correctness.PresentedCalls (code explore replies unchanged Stepper Replies)
open ScopedPremiseCorrespondence hiding replies
open ScopedPremiseCorrespondence.ToTransform (Image)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers)
open EvaluationPremiseMachine (Request resume)
open EvaluationMachineLowering
open EvaluationMachineLowering.RootExecution (Ground)
open Installation (combined alphabet)
open private Root Arm.root Arm.result Arm.presents.read request_known outputs_at next_root
  names_eq covers_match from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins
open private Prefix.inside Prefix.rows canonical subterm
  from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
open private flatMap_kept from Mettapedia.GSLT.Compilation.EvaluationGuardedRootMenu

/-- All branches started by one physical rule at its original index. -/
def scopedRow (ask : Replies) (s : Pattern) (i : Nat) (r : RewriteRule) :=
  (Inputs.schematic.matchLeft r s).flatMap fun b =>
    PresentedCalls.outputs ask (RequestInputs.enter .schematic r i b)

abbrev readAt (env : Engine.RelationEnv) (l : LanguageDef.Source) (n : Nat) :=
  replies (code env l) unchanged [] n (explore (code env l) unchanged [] n)

private theorem round_indices (env : Engine.RelationEnv) (l : LanguageDef.Source) (ask : Replies) (s : Pattern) :
    PresentedCalls.round (code env l) ask s = (List.range l.rewrites.length).flatMap fun i =>
      l.rewrites[i]?.elim [] (scopedRow ask s i) := by
  have indices : (List.finRange l.rewrites.length).map Fin.val = List.range l.rewrites.length := by
    apply List.ext_getElem (by simp)
    intros
    simp
  rw [←indices, List.flatMap_map, PresentedCalls.round, PresentedCalls.starts, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  rw [List.getElem?_eq_getElem i.isLt, Option.elim_some, List.flatMap_map]
  simp only [PresentedCalls.code, RequestInputs.rule_at, RequestInputs.start, scopedRow]
  rw [RequestInputs.encode, ScopedPatterns.entry_exact]
  rfl

/-- Filtering the outer scan does not filter its recursive calls. -/
theorem explore_select (env : Engine.RelationEnv) (l : LanguageDef.Source) (n : Nat) (s : Pattern)
    (test : RewriteRule → Bool)
    (keeps : ∀ r b, b ∈ Inputs.schematic.matchLeft r s → test r = true) :
    explore (code env l) unchanged [] (n+1) s =
      (l.rewrites.zipIdx.filter (fun row => test row.1)).flatMap
        (fun row => scopedRow (readAt env l n) s row.2 row.1) := by
  have indices : l.rewrites.zipIdx.map Prod.snd = List.range l.rewrites.length := by
    rw [List.zipIdx_map_snd, List.range_eq_range']
  rw [explore, round_indices, ←indices, List.flatMap_map, ←flatMap_kept]
  · apply List.flatMap_congr
    rintro ⟨r,i⟩ found
    rw [List.mk_mem_zipIdx_iff_getElem?.mp found]
    rfl
  · rintro ⟨r,i⟩ dropped
    apply List.flatMap_eq_nil_iff.mpr
    intro b hit
    simp [keeps r b hit] at dropped

/-- The caller may also hold a continuation of arbitrary syntax. Only
the keys a reply can revisit need the canonical spelling condition. -/
private def CanonicalOn (bs : Bindings) (keys : List String) : Prop :=
  ∀ p ∈ bs, p.1 ∈ keys → p.2.hasCanonicalBinderMetadata

private theorem combine {bs extra : Bindings} {keys : List String}
    (prior : CanonicalOn bs keys) (clean : Canonical.Values extra)
    (used : ∀ p ∈ extra, p.1 ∈ keys) :
    Inputs.schematic.combine bs extra = mergeBindings bs extra ∧
      ∀ final, mergeBindings bs extra = some final → CanonicalOn final keys := by
  induction extra generalizing bs with
  | nil => exact ⟨rfl,fun _ h => Option.some.inj h ▸ prior⟩
  | cons p tail ih =>
    obtain ⟨x,v⟩ := p
    obtain ⟨now,later⟩ := Canonical.cons.mp clean
    have remaining := fun p m => used p (List.mem_cons_of_mem _ m)
    simp only [Inputs.combine, Inputs.equality, mergeBindings, mergeBindingsWith, List.foldlM_cons]
    cases found : bs.find? (·.1 == x) with
    | none =>
      apply ih _ later remaining
      intro p m
      rcases List.mem_cons.mp m with rfl | m
      · exact fun _ => now
      · exact prior p m
    | some p =>
      have key : p.1 = x := by simpa using List.find?_some found
      have old := prior p (List.mem_of_find?_eq_some found) (key.symm ▸ used _ List.mem_cons_self)
      have same : Frame.agrees p.2 v = (p.2 == v) := by
        rw [Frame.agrees,Pattern.eraseBinderMetadata_eq_self_of_canonical old,
          Pattern.eraseBinderMetadata_eq_self_of_canonical now]
      obtain ⟨y,u⟩ := p
      simp only [same]
      cases test : u == v with
      | false => exact ⟨rfl,fun _ h => by contradiction⟩
      | true => exact ih prior later remaining

private def Agrees (left right : Stepper) (s : Pattern) : Prop :=
  left s = right s ∧ ∀ e ∈ right s, e.2.hasCanonicalBinderMetadata

private def Ready (left right : Stepper) (bs : Bindings) (q : Request) : Prop :=
  ∃ x, bs.find? (·.1 == q.input) = some (q.input,x) ∧ Agrees left right x

private theorem invoke (ask : Replies) (q : Question) (next : Response → Continuation) :
    PresentedCalls.outputs ask (.invoke q next) =
      (ask q).flatMap (fun r => PresentedCalls.outputs ask (next r)) := by
  simp only [PresentedCalls.outputs,bodyAnswers,List.filterMap_flatMap]

/-- The interpreter runs the continuation once for every successful
prefix of replies, with exactly the bindings produced by that prefix. -/
private theorem ordered_ports {size : Nat} (image : Image size) (n : Nat) (left right : Stepper)
    {f : Frame} (root : Root f) (qs : List Request) (bs : Bindings)
    (shapes : ∀ q ∈ qs, FirstOrder q.target) (clean : CanonicalOn bs (outputs qs))
    (ready : ∀ q ∈ qs, Ready left right bs q) (finish : List Witness → Bindings → Continuation) :
    let ask := replies image unchanged [] n left
    PresentedCalls.outputs ask (RequestInputs.readPorts .schematic f (qs.map Request.premise) bs finish) =
      (resume right bs qs).flatMap (fun entry => PresentedCalls.outputs ask (finish entry.1 entry.2)) := by
  induction qs generalizing bs finish with
  | nil => simp only [List.map_nil, RequestInputs.readPorts, resume, List.flatMap_singleton]
  | cons q qs ih =>
    obtain ⟨x,found,agree,answers⟩ := ready q List.mem_cons_self
    have filled : Inputs.missing bs (.fvar q.input) = [] := by
      simp [Inputs.missing,Pattern.freeFvarNames,Bindings.lookup,found]
    have moved := request_known root .schematic bs filled
    simp only [Inputs.request?,Fixed.supplied filled,Option.bind_eq_bind,Option.bind_some,Request.premise] at moved
    have shape := shapes q List.mem_cons_self
    simp only [List.map_cons, RequestInputs.readPorts, next_root root, Request.premise,
      RequestInputs.readPort, RequestInputs.ask, stepEndpoints, RequestInputs.choose, inspect,
      invoke, replies, PresentedCalls.proposals, filled, List.isEmpty_nil, ↓reduceIte,
      List.map_nil, List.flatMap_singleton, RequestInputs.send, moved, unchanged, List.flatMap_assoc,
      answer, resume, EvaluationPremiseMachine.replies,
      applyBindings, found, agree]
    apply List.flatMap_congr
    rintro ⟨w,v⟩ selected
    have result := answers (w,v) selected
    have read := outputs_at root .schematic q shape result (some bs)
    rw [Request.premise] at read
    simp only [onReply, inspect, invoke, replies, ScopedPatterns.reply_entered,
      ScopedPatterns.ReturnPattern.mode_ready, ScopedPatterns.reply_mode,
      List.flatMap_map, List.filterMap_eq_flatMap_toList, List.flatMap_assoc, read]
    apply List.flatMap_congr
    intro m hit
    have keys : ∀ p ∈ m, p.1 ∈ outputs (q :: qs) := by
      intro p member
      apply List.mem_append_left
      change p.1 ∈ Substitution.freeVars q.target
      rw [names_eq shape]
      exact (raw_matching_names_recursive (matchPattern_sound hit) _).mp (List.mem_map_of_mem member)
    obtain ⟨same,good⟩ := combine clean (StructuredQueries.capture result hit) keys
    rw [same]
    cases merged : mergeBindings bs m with
    | none => rfl
    | some mid =>
      simp only [Option.map_some,Option.toList_some,List.flatMap_singleton]
      apply ih mid (fun r mem => shapes r (List.mem_cons_of_mem _ mem))
      · exact fun p m key => good mid merged p m (List.mem_append_right _ key)
      · intro r mem
        obtain ⟨v,hv,ok⟩ := ready r (List.mem_cons_of_mem _ mem)
        exact ⟨v,mergeBindings_subsumed_left merged hv,ok⟩

private theorem presented {a : Arm} {r : RewriteRule} (h : a.presents r)
    (ask : Replies) (s : Pattern) (i : Nat) :
    scopedRow ask s i r = scopedRow ask s i a.rule := by
  obtain ⟨entry,frame,_⟩ := h.read .schematic s []
  simp only [scopedRow,entry,RequestInputs.enter,frame,h.2.2.2,fun b => (h.read .schematic s b).2.2]

private theorem arm_word {size : Nat} (image : Image size) (n : Nat) (left right : Stepper)
    (env : Engine.RelationEnv) (l : LanguageDef.Source) (a : Arm) (t : Pattern) (i : Nat)
    (matches_ : Inputs.schematic.matchLeft a.rule t = matchRule a.rule t)
    (matched : ∀ b ∈ matchPattern a.rule.left t, CanonicalOn b (outputs a.qs) ∧
      ∀ q ∈ a.qs, Agrees left right (lookupOrFvar b q.input)) :
    scopedRow (replies image unchanged [] n left) t i a.rule = rowAnswers env l right t i a.rule := by
  rw [scopedRow, matches_, rowAnswers, matchRule_eq_matchPattern a.capture]
  apply List.flatMap_congr
  intro b hit
  obtain ⟨clean,calls⟩ := matched b hit
  have ready : ∀ q ∈ a.qs, Ready left right b q := by
    intro q found
    obtain ⟨x,hx⟩ := covers_match a.firstOrder hit _ (a.moded q found)
    exact ⟨x,hx,by simpa only [lookupOrFvar,applyBindings,hx] using calls q found⟩
  rw [RequestInputs.enter,← (EvaluationPremiseMachine.request_fields a.requests).1,
    ordered_ports image n left right (a.root .schematic) _ _ a.targets clean ready,
    ← EvaluationPremiseMachine.resume_eq]
  simp only [List.filterMap_eq_flatMap_toList,Arm.result,PresentedCalls.outputs,answer,
    bodyAnswers,Option.map_some,Option.toList_some,List.flatMap_singleton]

private theorem captured_ground {l : LanguageDef.Source} {a : Arm} {b : Bindings} {t : Pattern} {q : Request}
    (ground : Ground (alphabet l) t) (hit : b ∈ matchPattern a.rule.left t) (needed : q ∈ a.qs) :
    Ground (alphabet l) (lookupOrFvar b q.input) := by
  have below := a.proper b needed
  rw [matchPattern_correct hit a.firstOrder.isMatchCorrect] at below
  exact subterm below.to_reflTransGen ground

/-- No machine row outside the retained prefix can start at a guest
constructor. All requests within that prefix are proper guest subterms. -/
private theorem guest_word {l packet} (s : Installation.Prefix l packet) (p : Program l)
    (env : Engine.RelationEnv) (n : Nat) {t : Pattern} (ground : Ground (alphabet l) t) :
    Agrees (explore (code env (combined l packet)) unchanged [] n) (stepsAt env l n) t := by
  let full := combined l packet
  have bound : l.rewrites.length ≤ full.rewrites.length := by
    have length := congrArg List.length s.cores
    rw [List.length_map,List.length_map] at length
    rw [←length]
    exact List.length_take_le' _ _
  induction n generalizing t with
  | zero => exact ⟨rfl,by simp [stepsAt]⟩
  | succ n ih =>
    have clean := canonical ground
    refine ⟨?_,?_⟩
    · let ask := readAt env full n
      let action := fun i => full.rewrites[i]?.elim [] (scopedRow ask t i)
      have rest (i : Nat) (later : l.rewrites.length ≤ i) : action i = [] := by
        unfold action
        cases row : full.rewrites[i]? with
        | none => rfl
        | some r =>
          apply List.flatMap_eq_nil_iff.mpr
          intro b hit
          exact (Nat.not_lt_of_ge later (s.inside ground row hit)).elim
      rw [explore,round_indices,stepsAt]
      change (List.range full.rewrites.length).flatMap action = _
      rw [← Nat.add_sub_of_le bound, List.range_add, List.flatMap_append,List.flatMap_map,
        List.flatMap_eq_nil_iff.mpr (fun i _ => rest (l.rewrites.length + i) (Nat.le_add_right ..)),
        List.append_nil]
      apply List.flatMap_congr
      intro i member
      obtain ⟨a,r,source,physical,same⟩ := s.rows p (List.mem_range.mp member)
      unfold action
      rw [source,show full.rewrites[i]? = some r from physical,Option.elim_some,presented same]
      apply arm_word _ n _ _ env l a t i (Fixed.left (.inr a.capture) clean)
      intro b hit
      exact ⟨fun pair inside _ => StructuredQueries.capture clean hit pair inside,
        fun _ needed => ih (captured_ground ground hit needed)⟩
    · rintro ⟨w,u⟩ returned
      exact (p.transport .literal clean (stepValid_of_mem_stepsAt env l returned)).1

private theorem installed_word {p mode packet} (s : Installation.Installed p mode packet)
    (env : Engine.RelationEnv) (n : Nat) {t : Pattern} (ground : Ground (alphabet p.presentation) t) :
    let l := combined p.presentation packet
    Agrees (explore (code env l) unchanged [] n) (stepsAt env l n) t := by
  dsimp only [Agrees]
  rw [s.orderedChildren env n t ground]
  exact guest_word s.prefix_ s.service.program env n ground

/-- At every depth the entire word of the schematic scan on a guest
subject equals the fixed-input scan in the installed table. -/
theorem ordered_guest {p mode packet} (s : Installation.Installed p mode packet)
    (env : Engine.RelationEnv) (n : Nat) {t : Pattern} (ground : Ground (alphabet p.presentation) t) :
    let l := combined p.presentation packet
    explore (code env l) unchanged [] n t = stepsAt env l n t :=
  (installed_word s env n ground).1

/-- Only the guest part of a wrapped subject is compared. -/
private theorem match_fresh (stage : String) (lhs t outer : Pattern) (k : String)
    (clean : t.hasCanonicalBinderMetadata) (fresh : k ∉ lhs.freeFvarNames) :
    matchPatternReading Frame.agrees identityReading [] 0 (Installation.wrap stage lhs k)
      (.apply stage [t,outer]) = matchPattern (Installation.wrap stage lhs k) (.apply stage [t,outer]) := by
  have inside := (Canonical.matching Canonical.identity [0] 0 lhs t clean).agree.trans
    (matchPatternReading_identity _ _ _ _)
  rw [Installation.wrap,ScopedContraction.match_outer _ _ _ _ _ fresh,List.map_eq_flatMap]
  simp only [matchPatternReading,beq_self_eq_true,
    matchArgsReading,List.nil_append,inside,readBinding,identityReading,Option.map_some,Option.toList_some]
  apply List.flatMap_congr
  intro b hit
  have absent : b.find? (·.1 == k) = none := by
    apply List.find?_eq_none.mpr
    intro p member
    have name := (raw_matching_names_recursive (matchPattern_sound hit) p.1).mp (List.mem_map_of_mem member)
    exact fun h => fresh ((show p.1 = k from eq_of_beq h) ▸ name)
  simp [mergeBindingsWith,absent]

/-- At the root the continuation is not assumed to be a guest object.
The fresh slot belongs neither to a child input nor to its output. -/
theorem ordered_hit {p mode packet} (s : Installation.Installed p mode packet)
    {stage sort : String} {r w : RewriteRule} (hit : Installation.hit stage sort r w = true)
    (t outer : Pattern) (typed : ConstructorEquality.Object (ConstructorEquality.Wire.signature p.presentation) sort t)
    (env : Engine.RelationEnv) (n i : Nat) :
    let l := combined p.presentation packet
    scopedRow (readAt env l n) (.apply stage [t,outer]) i w =
      rowAnswers env l (stepsAt env l n) (.apply stage [t,outer]) i w := by
  intro l
  obtain ⟨a,u,k,_,found,checked⟩ := Installation.hit_checked hit
  obtain ⟨_,qs,_,lhs,_,fresh,_⟩ := checked
  simp only [List.mem_append,not_or] at fresh
  have freshLeft : k ∉ a.rule.left.freeFvarNames := names_eq a.firstOrder ▸ fresh.1.1.1.1
  have ground := Installation.typed_ground typed
  have clean := canonical ground
  rw [←arm_rule found]
  refine arm_word _ n _ _ env l u (.apply stage [t,outer]) i ?_ ?_
  · rw [Fixed.at_capture u.capture _ .schematic,matchRule_eq_matchPattern u.capture,lhs]
    exact match_fresh _ _ _ _ _ clean freshLeft
  · rw [lhs,Installation.wrap,ScopedContraction.match_outer _ _ _ _ _ freshLeft,qs]
    intro b hit
    obtain ⟨raw,m,rfl⟩ := List.mem_map.mp hit
    constructor
    · intro pair member key
      rcases List.mem_cons.mp member with rfl | inside
      · exact (fresh.1.2 key).elim
      · exact StructuredQueries.capture clean m pair inside
    · intro q needed
      have apart : k ≠ q.input := fun eq => fresh.1.1.2 (eq ▸ List.mem_map_of_mem needed)
      simpa only [lookupOrFvar,applyBindings,List.find?_cons,beq_eq_false_iff_ne.mpr apart,
        Bool.false_eq_true,ite_false] using installed_word s env n (captured_ground ground m needed)

#print axioms ordered_guest
#print axioms ordered_hit

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference
