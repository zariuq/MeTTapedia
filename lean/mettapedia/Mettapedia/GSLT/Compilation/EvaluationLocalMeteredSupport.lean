module

public import Mettapedia.GSLT.Compilation.EvaluationLocalMeteredEnumeration
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallScheduleRefinement
import all Mettapedia.GSLT.Compilation.EvaluationLocalMeteredEnumeration
import all Mettapedia.GSLT.Compilation.EvaluationLocalMeteredReadback
import all Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

/-! # Finite call support for metered evaluation strategies

Each demand has a ready input. A later premise uses a return justified
by the source judgment. The support includes reached calls that have
no reply. At a fixed guest allowance we can enumerate this support using
the constructor-local strategy and the exact source reply enumerator.
-/

public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls

open Control.LocalStrategy (Language inspect inspect_iff test)
open Hosting.Premises.CallTableReplay (Demands demands_mono scan scanBody scanBody_invoke scanWith scan_demand
  scanWork scanWork_eq_reads scanWork_mono Snapshot)
open private size_and_identity from Mettapedia.GSLT.Compilation.EvaluationLocalMeteredReadback
open private child_of_offer from Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

variable {T M F E : Type}
variable (l : Language T M F E) (rank : T → Nat)
variable (descends : ∀ t f x, l.locate t f = some x → rank x.child < rank t)

@[noinline] def sourceReplies (q : Request T M F) : List (Reply T E) :=
  (enumerate l rank descends q.fuel q.mode q.term q.word).replies.map fun (history,result) =>
    ⟨result,history,q.fuel - history.length⟩

theorem sourceReplies_exact (q : Request T M F) (reply : Reply T E) :
    reply ∈ sourceReplies l rank descends q ↔ Meaning l q reply := by
  let wave := enumerate l rank descends q.fuel q.mode q.term q.word
  change reply ∈ wave.replies.map (fun (history,result) => Reply.mk result history (q.fuel - history.length)) ↔ _
  constructor
  · intro found
    obtain ⟨⟨history,result⟩,present,rfl⟩ := List.mem_map.mp found
    exact ⟨(wave.exact _).mp present,rfl⟩
  · rintro ⟨source,remaining⟩
    exact List.mem_map.mpr ⟨(reply.history,reply.result),(wave.exact _).mpr source,by cases reply; simp_all⟩

/-- The private rule body may reach the next premise using any of the
source returns of its earlier premises. -/
def Demand (caller asked : Request T M F) : Prop :=
  ∃ site body, (controller l).entry caller site body ∧
    Demands (controller l).holds (Meaning l) asked body

def directRequests (caller : Request T M F) : List (Request T M F) :=
  match inspect l caller.mode caller.term caller.word with
  | .value | .stuck | .pending => []
  | .root first more =>
    match caller.fuel with
    | 0 => []
    | left + 1 => (first :: more).map fun choice => request l left caller.mode choice.2
  | .child sub place tail =>
    let child := request l caller.fuel sub place.child
    child :: (sourceReplies l rank descends child).flatMap fun reply =>
      match reply.result with
      | .answer value => [⟨reply.remaining,caller.mode,place.put value,tail⟩]
      | .pending .. => []

/-- The non-higher-order implementation preserves the entire ordered
request scan, including repeated calls to the same input. -/
theorem directRequests_scan (caller : Request T M F) :
    directRequests l rank descends caller = (scan (effective l) (sourceReplies l rank descends) caller).requests := by
  cases offered : inspect l caller.mode caller.term caller.word with
  | value | stuck | pending => simp [directRequests, scan, effective, entries, offered, scanBody, scanWith]
  | root first more =>
    cases fuel : caller.fuel with
    | zero =>
      simp [directRequests,scan,effective,entries,offered,afterRoot,fuel,scanBody,scanWith,List.flatMap_map,
        List.flatMap_eq_nil_iff]
    | succ left =>
      have visits (choice : E × T) :
          (scanBody (effective l).test (sourceReplies l rank descends) (afterRoot l caller choice)).requests =
            [request l left caller.mode choice.2] := by
        simp [afterRoot, fuel, scanBody, scanWith, List.flatMap_map, List.flatMap_eq_nil_iff]
      simp only [directRequests,scan,effective,entries,offered,fuel,List.flatMap_map]
      change _ = (first :: more).zipIdx.flatMap (fun entry => (scanBody (effective l).test
        (sourceReplies l rank descends) (afterRoot l caller entry.1)).requests)
      simp only [visits,← List.map_eq_flatMap]
      rw [show (fun entry : (E × T) × Nat => request l left caller.mode entry.1.2) =
        (fun choice : E × T => request l left caller.mode choice.2) ∘ Prod.fst from rfl,
        ← List.map_map,List.zipIdx_map_fst]
  | child sub place tail =>
    simp only [directRequests,scan,effective,entries,offered,List.map_singleton,List.flatMap_singleton,visit,
      scanBody_invoke,List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro reply _
    cases reply.result <;> simp [scanBody, scanWith, List.flatMap_map, List.flatMap_eq_nil_iff]

theorem directRequests_exact (caller asked : Request T M F) :
    asked ∈ directRequests l rank descends caller ↔ Demand l caller asked := by
  rw [directRequests_scan,scan_demand (effective l)]
  constructor
  · rintro ⟨site,body,entered,askedFor⟩
    exact ⟨site,body,entered,demands_mono (fun q v => (sourceReplies_exact l rank descends q v).mp) askedFor⟩
  · rintro ⟨site,body,entered,askedFor⟩
    exact ⟨site,body,entered,demands_mono (fun q v => (sourceReplies_exact l rank descends q v).mpr) askedFor⟩

include descends in
theorem demand_descends {caller asked : Request T M F} (found : Demand l caller asked) :
    Smaller (asked.fuel,rank asked.term,asked.word.length)
      (caller.fuel,rank caller.term,caller.word.length) := by
  obtain ⟨site,body,entered,needed⟩ := found
  change (site,body) ∈ entries l caller at entered
  cases offered : inspect l caller.mode caller.term caller.word with
  | stuck | pending => simp [entries,offered] at entered
  | value =>
    simp only [entries,offered,List.mem_singleton,Prod.mk.injEq] at entered
    obtain ⟨_,rfl⟩ := entered
    cases needed
  | root first more =>
    simp only [entries,offered] at entered
    obtain ⟨⟨chosen,index⟩,_,paired⟩ := List.mem_map.mp entered
    cases paired
    rcases caller with ⟨fuel,mode,term,word⟩
    cases fuel with
    | zero => cases needed
    | succ left =>
      have selected : asked = request l left mode chosen.2 := by
        simpa [afterRoot,Demands] using needed
      subst asked
      exact Prod.Lex.left _ _ (by simp [request])
  | child sub place rest =>
    simp only [entries,offered,List.mem_singleton,Prod.mk.injEq] at entered
    obtain ⟨_,rfl⟩ := entered
    have ⟨⟨field,located⟩,shorter⟩ := child_of_offer ((inspect_iff ..).mp offered)
    rcases needed with first | ⟨reply,returned,tail⟩
    · have called : asked = request l caller.fuel sub place.child := first
      subst asked
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (descends _ field place located))
    · cases answer : reply.result with
      | pending redex event => simp [Demands,answer] at tail
      | answer value =>
        have called : asked = ⟨reply.remaining,caller.mode,place.put value,rest⟩ := by
          simpa [visit,Demands,answer] using tail
        subst asked
        obtain ⟨delivered,remaining⟩ := returned
        obtain ⟨_,unchanged⟩ := size_and_identity delivered
        cases history : reply.history with
        | nil =>
          have saved : reply.remaining = caller.fuel := by simp [remaining,request,history]
          have still : value = place.child := unchanged answer history
          have restored : place.put value = caller.term := by
            rw [still,l.readback located]
          simpa only [saved,restored] using
            (Prod.Lex.right _ (Prod.Lex.right _ shorter) :
              Smaller (caller.fuel,rank caller.term,rest.length) (caller.fuel,rank caller.term,caller.word.length))
        | cons step steps =>
          have paid : reply.remaining < caller.fuel := by
            simp only [request,history,List.length_cons] at remaining
            have within := (size_and_identity delivered).1
            simp only [request,history,List.length_cons] at within
            omega
          exact Prod.Lex.left _ _ paid

/-- A compiler can name the remaining word after a guard skips its field
or after a closed root miss. These steps spend no guest contractions. -/
def skippedRequest (caller : Request T M F) : Option (Request T M F) :=
  match caller.word with
  | .guarded guard _ _ :: rest =>
    if test l caller.term guard = some false then some {caller with word := rest} else none
  | .root :: rest =>
    if (l.roots caller.term).isEmpty && l.closed caller.term then some {caller with word := rest} else none
  | _ => none

def SupportStep (caller asked : Request T M F) : Prop :=
  Demand l caller asked ∨ skippedRequest l caller = some asked

private theorem skip_descends {caller asked : Request T M F} (found : skippedRequest l caller = some asked) :
    Smaller (asked.fuel,rank asked.term,asked.word.length)
      (caller.fuel,rank caller.term,caller.word.length) := by
  cases word : caller.word with
  | nil => simp [skippedRequest,word] at found
  | cons item rest =>
    cases item <;> simp only [skippedRequest,word] at found
    case field => cases found
    all_goals
      split at found
      · obtain rfl := Option.some.inj found
        exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
      · cases found

private def requestSuccessors (caller : Request T M F) : List (Request T M F) :=
  directRequests l rank descends caller ++ (skippedRequest l caller).toList

private theorem requestSuccessors_exact (caller asked : Request T M F) :
    asked ∈ requestSuccessors l rank descends caller ↔ SupportStep l caller asked := by
  simp [requestSuccessors,directRequests_exact,SupportStep]

include descends in
private theorem support_descends {caller asked : Request T M F}
    (found : SupportStep l caller asked) :
    Smaller (asked.fuel,rank asked.term,asked.word.length)
      (caller.fuel,rank caller.term,caller.word.length) :=
  found.elim (demand_descends l rank descends) (skip_descends l rank)

-- Keep recursive descent separate from the specialized reply traversal.
@[noinline] private def extendSupport (caller : Request T M F)
    (subgraph : ∀ next, next ∈ requestSuccessors l rank descends caller → List (Request T M F)) :
    List (Request T M F) :=
  caller :: (requestSuccessors l rank descends caller).attach.flatMap fun next => subgraph next.val next.property

/-- An executable cover of the reachable request graph with named
suffixes. Repeated paths can list a request more than once. -/
@[noinline]
def requestSupport (caller : Request T M F) : List (Request T M F) :=
  extendSupport l rank descends caller fun next _ => requestSupport next
termination_by (caller.fuel,rank caller.term,caller.word.length)
decreasing_by exact support_descends l rank descends ((requestSuccessors_exact l rank descends ..).mp (by assumption))

private theorem mem_requestSupport {caller asked : Request T M F} :
    asked ∈ requestSupport l rank descends caller ↔ asked = caller ∨
      ∃ next : {q // q ∈ requestSuccessors l rank descends caller}, asked ∈ requestSupport l rank descends next.val := by
  rw [requestSupport,extendSupport,List.mem_cons]
  simp only [List.mem_flatMap,List.mem_attach,true_and]

private theorem requestSupport_sound {caller asked : Request T M F}
    (present : asked ∈ requestSupport l rank descends caller) : Relation.ReflTransGen (SupportStep l) caller asked := by
  rcases (mem_requestSupport l rank descends).mp present with rfl | ⟨child,path⟩
  · exact .refl
  · have step := (requestSuccessors_exact l rank descends caller child.val).mp child.property
    exact .head step (requestSupport_sound path)
termination_by (caller.fuel,rank caller.term,caller.word.length)
decreasing_by exact support_descends l rank descends step

theorem requestSupport_exact (caller asked : Request T M F) :
    asked ∈ requestSupport l rank descends caller ↔ Relation.ReflTransGen (SupportStep l) caller asked := by
  refine ⟨requestSupport_sound l rank descends,?_⟩
  intro reached
  induction reached using Relation.ReflTransGen.head_induction_on with
  | refl => exact (mem_requestSupport l rank descends).mpr (.inl rfl)
  | head step _ ih =>
    exact (mem_requestSupport l rank descends).mpr
      (.inr ⟨⟨_,(requestSuccessors_exact l rank descends ..).mpr step⟩,ih⟩)

private theorem le_sum_of_mem {value : Nat} {values : List Nat} (present : value ∈ values) :
    value ≤ values.sum := by
  induction values with
  | nil => cases present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact Nat.le_add_right ..
    · exact (ih later).trans (Nat.le_add_left ..)

private theorem supportLength_decreases {caller asked : Request T M F} (step : SupportStep l caller asked) :
    (requestSupport l rank descends asked).length < (requestSupport l rank descends caller).length := by
  let next : {q // q ∈ requestSuccessors l rank descends caller} :=
    ⟨asked,(requestSuccessors_exact l rank descends ..).mpr step⟩
  conv_rhs => rw [requestSupport,extendSupport,List.length_cons,List.length_flatMap]
  apply Nat.lt_succ_of_le
  apply le_sum_of_mem
  exact List.mem_map.mpr ⟨next,List.mem_attach ..,rfl⟩

/-- A scope decoration may open a bounded number of binders per source
step. Even when the same logical request has several scope views, every
path has bounded lexical depth. -/
theorem scopedDepth_bound (openedPerStep : Nat) {initial reached : Request T M F × Nat}
    (path : Relation.ReflTransGen (fun caller asked =>
      SupportStep l caller.1 asked.1 ∧ asked.2 ≤ caller.2 + openedPerStep) initial reached) :
    reached.2 + (requestSupport l rank descends reached.1).length * openedPerStep ≤
      initial.2 + (requestSupport l rank descends initial.1).length * openedPerStep := by
  induction path with
  | refl => exact Nat.le_refl _
  | @tail caller asked _ edge ih =>
    have smaller := supportLength_decreases l rank descends edge.1
    have scope := edge.2
    have shorter := Nat.mul_le_mul_right openedPerStep (Nat.succ_le_of_lt smaller)
    rw [Nat.succ_mul] at shorter
    omega

private def offeredField (t : T) : List (Control.LocalStrategy.Item M F) → Option F
  | [] => none
  | .field field _ :: _ => some field
  | .guarded guard field _ :: rest =>
    match test l t guard with
    | some true => some field
    | some false => offeredField t rest
    | none => none
  | .root :: rest =>
    if (l.roots t).isEmpty && l.closed t then offeredField t rest else none

private theorem offeredField_locates {m : M} {t : T} {word : List (Control.LocalStrategy.Item M F)}
    {offer : Control.LocalStrategy.Offer T M F E} (source : Control.LocalStrategy.Offers l m t word offer) :
    ∀ sub place rest, offer = .child sub place rest →
      ∃ field, offeredField l t word = some field ∧ l.locate t field = some place := by
  induction source with
  | child found =>
    intro _ _ _ same
    cases same
    exact ⟨_,rfl,found⟩
  | guardHit holds found =>
    intro _ _ _ same
    cases same
    exact ⟨_,by simp [offeredField,holds],found⟩
  | guardSkip misses _ ih =>
    intro sub place rest same
    obtain ⟨field,visible,found⟩ := ih sub place rest same
    exact ⟨field,by simpa [offeredField,misses] using visible,found⟩
  | pass empty completed _ ih =>
    intro sub place rest same
    obtain ⟨field,visible,found⟩ := ih sub place rest same
    exact ⟨field,by simpa [offeredField,empty,completed] using visible,found⟩
  | _ => intro _ _ _ impossible; cases impossible

private def firstOpening (opens : T → F → Nat) (caller : Request T M F) : Nat :=
  match inspect l caller.mode caller.term caller.word with
  | .child .. => ((offeredField l caller.term caller.word).map (opens caller.term)).getD 0
  | _ => 0

/-- In the child case the initial demand is the field call. Later
    demands resume the parent in its original lexical scope. -/
private def scopedSuccessors (opens : T → F → Nat) (caller : Request T M F × Nat) : List (Request T M F × Nat) :=
  match requestSuccessors l rank descends caller.1 with
  | [] => []
  | child :: rest => (child,caller.2 + firstOpening l opens caller.1) :: rest.map (·,caller.2)

private theorem scopedSuccessors_fst (opens : T → F → Nat) (caller : Request T M F × Nat) :
    (scopedSuccessors l rank descends opens caller).map Prod.fst =
      requestSuccessors l rank descends caller.1 := by
  cases next : requestSuccessors l rank descends caller.1 <;>
    simp [scopedSuccessors,next,List.map_map,Function.comp_def]

def ScopedSupportStep (opens : T → F → Nat) (caller asked : Request T M F × Nat) : Prop :=
  asked ∈ scopedSuccessors l rank descends opens caller

/-- The source child offer identifies the actual field opening in the
    first demand of the scope-annotated request graph. -/
theorem scoped_child {caller : Request T M F} {sub : M} {place : Control.LocalStrategy.Place T}
    {rest : List (Control.LocalStrategy.Item M F)}
    (offered : Control.LocalStrategy.Offers l caller.mode caller.term caller.word (.child sub place rest))
    (opens : T → F → Nat) (depth : Nat) :
    ∃ field, l.locate caller.term field = some place ∧
      ScopedSupportStep l rank descends opens (caller,depth)
        (request l caller.fuel sub place.child, depth + opens caller.term field) := by
  have child := (inspect_iff ..).mpr offered
  obtain ⟨field,selected,found⟩ := offeredField_locates l offered sub place rest rfl
  refine ⟨field,found,?_⟩
  simp [ScopedSupportStep,scopedSuccessors,requestSuccessors,directRequests,child,firstOpening,selected]

private theorem ScopedSupportStep.project {opens : T → F → Nat} {caller asked : Request T M F × Nat}
    (step : ScopedSupportStep l rank descends opens caller asked) : SupportStep l caller.1 asked.1 := by
  apply (requestSuccessors_exact l rank descends ..).mp
  rw [← scopedSuccessors_fst l rank descends opens caller]
  exact List.mem_map_of_mem step

@[noinline] private def extendScoped (opens : T → F → Nat) (caller : Request T M F × Nat)
    (subgraph : ∀ next, ScopedSupportStep l rank descends opens caller next → List (Request T M F × Nat)) :
    List (Request T M F × Nat) :=
  caller :: (scopedSuccessors l rank descends opens caller).attach.flatMap
    (fun next => subgraph next.val next.property)

/-- Enumerate each reached request with its lexical depth. The child's
    field determines how many binders it opens. Suffixes, returns and contractions
    continue at the current depth. -/
@[noinline] def scopedRequestSupport (opens : T → F → Nat) (caller : Request T M F × Nat) :
    List (Request T M F × Nat) :=
  extendScoped l rank descends opens caller (fun next _ => scopedRequestSupport opens next)
termination_by (caller.1.fuel,rank caller.1.term,caller.1.word.length)
decreasing_by exact support_descends l rank descends (ScopedSupportStep.project l rank descends (by assumption))

private theorem mem_scopedRequestSupport {opens : T → F → Nat} {caller asked : Request T M F × Nat} :
    asked ∈ scopedRequestSupport l rank descends opens caller ↔ asked = caller ∨
      ∃ next : {q // ScopedSupportStep l rank descends opens caller q},
        asked ∈ scopedRequestSupport l rank descends opens next.val := by
  unfold ScopedSupportStep
  rw [scopedRequestSupport,extendScoped,List.mem_cons]
  simp only [List.mem_flatMap,List.mem_attach,true_and]

private theorem scopedRequestSupport_sound {opens : T → F → Nat} {caller asked : Request T M F × Nat}
    (present : asked ∈ scopedRequestSupport l rank descends opens caller) :
    Relation.ReflTransGen (ScopedSupportStep l rank descends opens) caller asked := by
  rcases (mem_scopedRequestSupport l rank descends).mp present with rfl | ⟨child,path⟩
  · exact .refl
  · exact .head child.property (scopedRequestSupport_sound path)
termination_by (caller.1.fuel,rank caller.1.term,caller.1.word.length)
decreasing_by exact support_descends l rank descends (ScopedSupportStep.project l rank descends child.property)

theorem scopedRequestSupport_exact (opens : T → F → Nat) (caller asked : Request T M F × Nat) :
    asked ∈ scopedRequestSupport l rank descends opens caller ↔
      Relation.ReflTransGen (ScopedSupportStep l rank descends opens) caller asked := by
  refine ⟨scopedRequestSupport_sound l rank descends,?_⟩
  intro reached
  induction reached using Relation.ReflTransGen.head_induction_on with
  | refl => exact (mem_scopedRequestSupport l rank descends).mpr (.inl rfl)
  | head step _ ih => exact (mem_scopedRequestSupport l rank descends).mpr (.inr ⟨⟨_,step⟩,ih⟩)

theorem scopedRequestSupport_project {opens : T → F → Nat} {caller asked : Request T M F × Nat}
    (present : asked ∈ scopedRequestSupport l rank descends opens caller) :
    asked.1 ∈ requestSupport l rank descends caller.1 := by
  apply (requestSupport_exact l rank descends ..).mpr
  have path := (scopedRequestSupport_exact l rank descends ..).mp present
  clear present
  induction path with
  | refl => exact .refl
  | tail _ step given => exact given.tail (ScopedSupportStep.project l rank descends step)

@[expose] def HasStrategySuffix (q : Request T M F) : Prop :=
  ∃ offset, (l.word q.mode q.term).drop offset = q.word

private theorem offeredTail {m : M} {t : T} {word : List (Control.LocalStrategy.Item M F)}
    {offer : Control.LocalStrategy.Offer T M F E} (source : Control.LocalStrategy.Offers l m t word offer) :
    ∀ sub place rest, offer = .child sub place rest → ∃ offset, word.drop offset = rest := by
  induction source with
  | child _ =>
    intro _ _ _ same
    cases same
    exact ⟨1,rfl⟩
  | guardHit _ _ =>
    intro _ _ _ same
    cases same
    exact ⟨1,rfl⟩
  | guardSkip _ _ ih =>
    intro sub place rest same
    obtain ⟨offset,equal⟩ := ih sub place rest same
    exact ⟨offset+1,equal⟩
  | pass _ _ _ ih =>
    intro sub place rest same
    obtain ⟨offset,equal⟩ := ih sub place rest same
    exact ⟨offset+1,equal⟩
  | _ => intro _ _ _ impossible; cases impossible

include rank descends in
theorem SupportStep.hasSuffix
    (refill : ∀ {t f x}, l.locate t f = some x → ∀ mode value, l.word mode (x.put value) = l.word mode t)
    {caller asked : Request T M F} (step : SupportStep l caller asked)
    (valid : HasStrategySuffix l caller) : HasStrategySuffix l asked := by
  obtain ⟨offset,word⟩ := valid
  rcases step with demanded | skipped
  · have directed := (directRequests_exact l rank descends ..).mpr demanded
    cases offered : inspect l caller.mode caller.term caller.word with
    | value | stuck | pending => simp [directRequests,offered] at directed
    | root first more =>
      cases fuel : caller.fuel with
      | zero => simp [directRequests,offered,fuel] at directed
      | succ left =>
        simp only [directRequests,offered,fuel] at directed
        obtain ⟨choice,_,rfl⟩ := List.mem_map.mp directed
        exact ⟨0,rfl⟩
    | child sub loc rest =>
      simp only [directRequests,offered,List.mem_cons] at directed
      rcases directed with rfl | later
      · exact ⟨0,rfl⟩
      · obtain ⟨reply,_,resumes⟩ := List.mem_flatMap.mp later
        cases result : reply.result with
        | pending _ _ => simp [result] at resumes
        | answer value =>
          simp only [result,List.mem_singleton] at resumes
          subst asked
          have child := (inspect_iff ..).mp offered
          obtain ⟨field,_,placed⟩ := offeredField_locates l child sub loc rest rfl
          obtain ⟨consumed,tail⟩ := offeredTail l child sub loc rest rfl
          refine ⟨offset+consumed,?_⟩
          change (l.word caller.mode (loc.put value)).drop (offset+consumed) = rest
          rw [refill placed,← List.drop_drop,word]
          exact tail
  · cases suffix : caller.word with
    | nil => simp [skippedRequest,suffix] at skipped
    | cons item rest =>
      have same : asked = {caller with word := rest} := by
        cases item <;> simp only [skippedRequest,suffix] at skipped
        case field => cases skipped
        all_goals
          split at skipped
          · exact (Option.some.inj skipped).symm
          · cases skipped
      subst asked
      refine ⟨offset+1,?_⟩
      rw [← List.drop_drop,word,suffix]
      rfl

theorem scopedRequestSupport_hasSuffix
    (refill : ∀ {t f x}, l.locate t f = some x → ∀ mode value, l.word mode (x.put value) = l.word mode t)
    {opens : T → F → Nat} {caller asked : Request T M F × Nat}
    (present : asked ∈ scopedRequestSupport l rank descends opens caller)
    (authored : HasStrategySuffix l caller.1) : HasStrategySuffix l asked.1 := by
  have path := (scopedRequestSupport_exact l rank descends ..).mp present
  clear present
  induction path with
  | refl => exact authored
  | tail _ step ih =>
    exact SupportStep.hasSuffix l rank descends refill (ScopedSupportStep.project l rank descends step) ih

/-- A partially filled table can introduce only demands from the source
support. This applies to every answer insertion order with sound replies. -/
theorem scan_inside_support (initial : Request T M F) (read : Request T M F → List (Reply T E))
    (sound : ∀ q v, v ∈ read q → Meaning l q v) {caller asked : Request T M F}
    (active : caller ∈ requestSupport l rank descends initial)
    (present : asked ∈ (scan (effective l) read caller).requests) :
    asked ∈ requestSupport l rank descends initial := by
  obtain ⟨site,body,entered,actual⟩ := (scan_demand (effective l) read caller asked).mp present
  have step : Demand l caller asked := ⟨site,body,entered,demands_mono sound actual⟩
  exact (requestSupport_exact ..).mpr ((requestSupport_exact ..).mp active |>.tail (.inl step))

@[noinline] def publicationSupport (initial : Request T M F) : List (Request T M F × Reply T E) :=
  (requestSupport l rank descends initial).flatMap fun caller =>
    (sourceReplies l rank descends caller).map fun reply => (caller,reply)

theorem publicationSupport_exact (initial caller : Request T M F) (reply : Reply T E) :
    (caller,reply) ∈ publicationSupport l rank descends initial ↔
      Relation.ReflTransGen (SupportStep l) initial caller ∧ Meaning l caller reply := by
  simp [publicationSupport,sourceReplies_exact,requestSupport_exact]

/-- Sound replies at supported keys bound the number of registered
requests and published pairs irrespective of their insertion order. -/
theorem snapshot_caps (initial : Request T M F) (table : Snapshot (Request T M F) (Reply T E))
    (requests : table.requests ⊆ requestSupport l rank descends initial)
    (keysUnique : table.requests.Nodup) (repliesUnique : table.publications.Nodup)
    (justified : ∀ row ∈ table.publications, row.1 ∈ table.requests ∧ Meaning l row.1 row.2) :
    table.requests.length ≤ (requestSupport l rank descends initial).length ∧
      table.publications.length ≤ (publicationSupport l rank descends initial).length := by
  refine ⟨keysUnique.length_le_of_subset requests,repliesUnique.length_le_of_subset ?_⟩
  intro row registered
  obtain ⟨known,meaning⟩ := justified row registered
  exact (publicationSupport_exact ..).mpr ⟨(requestSupport_exact ..).mp (requests known),meaning⟩

/-- Candidate work for the effective private controller, with complete
source reply menus. Deterministic native checks and isolated guest
probes have their own charges. -/
@[noinline] def activationWork (caller : Request T M F) : Nat :=
  1 + ((directRequests l rank descends caller).map fun request => (sourceReplies l rank descends request).length).sum

theorem activationWork_eq_scan (caller : Request T M F) :
    activationWork l rank descends caller = scanWork (effective l) (sourceReplies l rank descends) caller := by
  rw [activationWork,scanWork_eq_reads,directRequests_scan]

/-- Count registered reply pairs and take the largest activation cost
over a supplied support. -/
def costsOver (replies work : Request T M F → Nat) : List (Request T M F) → Nat × Nat
  | [] => (0,0)
  | caller :: rest =>
    let tail := costsOver replies work rest
    (replies caller + tail.1,max (work caller) tail.2)

def supportCosts (rows : List (Request T M F)) : Nat × Nat :=
  costsOver (fun q => (sourceReplies l rank descends q).length) (activationWork l rank descends) rows

private theorem supportCosts_work (requests : List (Request T M F)) :
    (supportCosts l rank descends requests).2 = (requests.map (activationWork l rank descends)).foldr max 0 := by
  induction requests with
  | nil => rfl
  | cons caller rest ih => simp [supportCosts,costsOver] at ih ⊢; exact ih ▸ rfl

def activationWorkCap (initial : Request T M F) : Nat :=
  (supportCosts l rank descends (requestSupport l rank descends initial)).2

theorem publication_count (initial : Request T M F) :
    (supportCosts l rank descends (requestSupport l rank descends initial)).1 =
      (publicationSupport l rank descends initial).length := by
  unfold publicationSupport
  generalize requestSupport l rank descends initial = requests
  induction requests with
  | nil => rfl
  | cons caller rest ih => simp [supportCosts,costsOver] at ih ⊢; exact ih ▸ rfl

private theorem le_foldr_max_of_mem {n : Nat} {values : List Nat} (present : n ∈ values) :
    n ≤ values.foldr max 0 := by
  induction values with
  | nil => cases present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact Nat.le_max_left ..
    · exact (ih later).trans (Nat.le_max_right ..)

theorem within_activationWorkCap (initial : Request T M F) (read : Request T M F → List (Reply T E))
    (sound : ∀ q v, v ∈ read q → Meaning l q v) (unique : ∀ q, (read q).Nodup)
    {caller : Request T M F} (active : caller ∈ requestSupport l rank descends initial) :
    scanWork (effective l) read caller ≤ activationWorkCap l rank descends initial := by
  calc
    _ ≤ scanWork (effective l) (sourceReplies l rank descends) caller :=
      scanWork_mono _ unique (fun q v present => (sourceReplies_exact ..).mpr (sound q v present)) caller
    _ = activationWork l rank descends caller := (activationWork_eq_scan ..).symm
    _ ≤ _ := by
      rw [activationWorkCap,supportCosts_work]
      exact le_foldr_max_of_mem (List.mem_map_of_mem active)

end Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls
