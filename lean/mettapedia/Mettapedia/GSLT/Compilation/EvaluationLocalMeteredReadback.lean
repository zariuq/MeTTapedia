module

public import Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls
import all Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

/-! # Exact metered calls with multiple guest candidates

A cut belongs either to the current call or to a resumption after a
completed return. Reading that distinction backward along a refocused
path supplies the same guest budget and history to the private calls.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls

open Control.LocalStrategy (Language Item Config Stack Path Evaluates inspect inspect_iff machine eventAt signature)
open Control.LocalStrategy.Budget (Result Run)
open Mettapedia.Machines.Refocusing (Configuration)
open private child_of_offer from Mettapedia.GSLT.Control.LocalStrategyBudgetDelivery

variable {T M F E : Type} {language : Language T M F E}

private theorem answered {fuel : Nat} {mode : M} {term value : T} {word history}
    (source : Evaluates language mode term word history value) (within : history.length ≤ fuel) :
    Delivers language fuel mode term word history (.answer value) := by
  induction source generalizing fuel with
  | value ready => exact .value ((inspect_iff ..).mpr ready)
  | contract ready chosen _ ih =>
    cases fuel with
    | zero => simp at within
    | succ left => exact .root ((inspect_iff ..).mpr ready) chosen (ih (by simpa using within))
  | field ready _ _ child rest =>
    simp only [List.length_append] at within
    exact .resume ((inspect_iff ..).mpr ready) (child (by omega)) (rest (by omega))

private inductive PendingIn (l : Language T M F E) {root : M} (redex : T) (event : E) :
    {m : M} → Stack T M F E root m → T → List E → Prop where
  | resume {outer inner : M} {k : Stack T M F E root outer}
      {frame : (signature T M F E).Frame outer inner} {v history}
      (cut : Delivers l history.length outer (frame.put v) frame.rest history (.pending redex event)) :
      PendingIn l redex event (k.cons frame) v history
  | after {outer inner : M} {k : Stack T M F E root outer}
      {frame : (signature T M F E).Frame outer inner} {v u first rest}
      (returns : Evaluates l outer (frame.put v) frame.rest first u)
      (cut : PendingIn l redex event k u rest) : PendingIn l redex event (k.cons frame) v (first ++ rest)

private def PendingWord (l : Language T M F E) {root mode : M} (stack : Stack T M F E root mode)
    (term : T) (word : List (Item M F)) (history : List E) (redex : T) (event : E) : Prop :=
  Delivers l history.length mode term word history (.pending redex event) ∨
    ∃ first later value, Evaluates l mode term word first value ∧
      PendingIn l redex event stack value later ∧ history = first ++ later

private def PendingAttempt (l : Language T M F E) {root mode : M} (stack : Stack T M F E root mode)
    (subject : T) (candidate : E × T) (history : List E) (redex : T) (event : E) : Prop :=
  (history = [] ∧ subject = redex ∧ candidate.1 = event) ∨
    ∃ tail, PendingWord l stack candidate.2 (l.word mode candidate.2) tail redex event ∧
      history = candidate.1 :: tail

private def PendingConfig (l : Language T M F E) {root : M} : Config T M F E root → List E → T → E → Prop
  | .search (.eval (kind := m) t k), history, redex, event =>
    PendingWord l k t (l.word m t) history redex event
  | .search (.ret v k), history, redex, event => PendingIn l redex event k v history
  | .focus k (t, first, more), history, redex, event =>
    ∃ candidate ∈ first :: more, PendingAttempt l k t candidate history redex event
  | .attempt k (t, _, _) candidate, history, redex, event =>
    PendingAttempt l k t candidate history redex event
  | .blocked .., _, _, _ => False

private def prepared (l : Language T M F E) {root mode : M} (k : Stack T M F E root mode)
    (t : T) (w : List (Item M F)) : Config T M F E root :=
  Configuration.dispatch k ((inspect l mode t w).decision mode t)

private theorem pending_word {root mode : M} {k : Stack T M F E root mode} {t word history redex event}
    (at_ : PendingConfig language (prepared language k t word) history redex event) :
    PendingWord language k t word history redex event := by
  unfold prepared at at_
  cases offered : inspect language mode t word with
  | stuck | pending => rw [offered] at at_; exact False.elim at_
  | value =>
    rw [offered] at at_
    exact .inr ⟨[], _, t, .value ((inspect_iff ..).mp offered), at_, rfl⟩
  | root first more =>
    rw [offered] at at_
    obtain ⟨⟨label, next⟩, chosen, cut⟩ := at_
    change PendingAttempt language k t (label,next) history redex event at cut
    rcases cut with ⟨rfl, rfl, rfl⟩ | ⟨tail, after, rfl⟩
    · exact .inl (.cut offered chosen)
    · rcases after with pending | ⟨firstWord, lastWord, value, returns, pending, rfl⟩
      · exact .inl (.root offered chosen pending)
      · exact .inr ⟨label :: firstWord, lastWord, value,
          .contract ((inspect_iff ..).mp offered) chosen returns, pending, rfl⟩
  | child sub x rest =>
    rw [offered] at at_
    change PendingWord language (k.cons ⟨x.put,rest⟩) x.child (language.word sub x.child) history redex event at at_
    rcases at_ with cut | ⟨earlier, later, value, returns, pending, rfl⟩
    · exact .inl (.childCut offered cut)
    · cases pending with
      | resume cut =>
        refine .inl (.resume offered (answered returns (by simp)) ?_)
        simpa only [List.length_append, Nat.add_sub_cancel_left] using cut
      | after returnsToCaller cut =>
        exact .inr ⟨_, _, _, .field ((inspect_iff ..).mp offered) returns returnsToCaller,
          cut, (List.append_assoc ..).symm⟩

private theorem pending_before {root : M} {q r : Config T M F E root} {history redex event}
    (step : r ∈ ((machine language).machine root).step q)
    (after : PendingConfig language r history redex event) :
    PendingConfig language q (eventAt q ++ history) redex event := by
  cases q with
  | search q =>
    cases q with
    | eval t k =>
      obtain rfl : r = prepared language k t (language.word _ t) := List.mem_singleton.mp step
      exact pending_word after
    | ret v k =>
      cases k with
      | nil => cases step
      | cons k frame =>
        obtain rfl : r = prepared language k (frame.put v) frame.rest := List.mem_singleton.mp step
        rcases pending_word after with cut | ⟨before, tail, value, returns, cut, rfl⟩
        · exact .resume cut
        · change PendingIn language redex event (k.cons frame) v (before ++ tail)
          exact .after returns cut
  | focus k red =>
    obtain ⟨t, first, more⟩ := red
    obtain ⟨chosen, member, rfl⟩ := List.mem_map.mp step
    exact ⟨chosen, member, after⟩
  | attempt k red chosen =>
    obtain rfl := List.mem_singleton.mp step
    exact .inr ⟨history, after, rfl⟩
  | blocked => cases step

private theorem pending_path {root : M} {q last : Config T M F E root} {history redex event}
    (path : Path language q history last) (cut : PendingConfig language last [] redex event) :
    PendingConfig language q history redex event := by
  induction path with
  | nil => exact cut
  | cons step _ ih => exact pending_before step (ih cut)

/-- Every bounded observation of the refocused machine is realized by
private calls, with the same history and result on every branch. -/
theorem refocused_branching_iff {mode : M} {term : T} {fuel history result} :
    Delivers language fuel mode term (language.word mode term) history result ↔
      Run language fuel (.search (.eval (kind := mode) term .nil)) history result := by
  refine ⟨refocused, fun source => ?_⟩
  cases result with
  | answer value =>
    obtain ⟨path,within⟩ := (Control.LocalStrategy.Budget.answer_iff ..).mp source
    exact answered ((Control.LocalStrategy.machine_iff ..).mp path) within
  | pending redex event =>
    obtain ⟨spent,_,k,first,more,v,path⟩ := (Control.LocalStrategy.Budget.pending_iff ..).mp source
    have last : PendingConfig language (.attempt k (redex,first,more) (event,v)) [] redex event :=
      .inl ⟨rfl,rfl,rfl⟩
    have loaded : PendingWord language (.nil : Stack T M F E mode mode) term (language.word mode term)
        history redex event := pending_path path last
    rw [← spent]
    rcases loaded with cut | ⟨_,_,_,_,impossible,_⟩
    · exact cut
    · cases impossible

theorem private_walk_iff_refocused (l : Language T M F E) (fuel : Nat) (mode : M) (term : T)
    (reply : Reply T E) :
    (∃ trace, Hosting.Premises.CallReturn.Walk (controller l)
      ⟨.call ⟨fuel, mode, term, l.word mode term⟩, []⟩ trace ⟨.returned reply, []⟩) ↔
      Run l fuel (.search (.eval (kind := mode) term .nil)) reply.history reply.result ∧
        reply.remaining = fuel - reply.history.length := by
  rw [walk_iff_delivers]
  exact and_congr refocused_branching_iff Iff.rfl

/-- A guest wave has a cut exactly when a finite source path can perform
another contraction after spending the wave's allowance. -/
theorem cut_iff_longer_path (l : Language T M F E) (fuel : Nat) (mode : M) (term : T) :
    (∃ history redex event, Delivers l fuel mode term (l.word mode term) history (.pending redex event)) ↔
      ∃ (history : List E) (target : Config T M F E mode),
        fuel < history.length ∧ Path l (.search (.eval (kind := mode) term .nil)) history target := by
  constructor
  · rintro ⟨history, redex, event, delivered⟩
    have metered := refocused delivered
    have exactLength := ((Control.LocalStrategy.Budget.pending_iff ..).mp metered).1
    obtain ⟨inside, stack, value, longer⟩ := Control.LocalStrategy.Budget.pending_resume metered
    exact ⟨history ++ [event], .search (.eval value stack), by simp [← exactLength], longer⟩
  · rintro ⟨history, target, longer, path⟩
    let first := history.take fuel
    let event := history[fuel]
    let last := history.drop (fuel + 1)
    have sequence : first ++ event :: last = history := by
      rw [← List.drop_eq_getElem_cons (l := history) (i := fuel) longer]
      exact List.take_append_drop _ _
    have charge : first.length = fuel := by simp [first, Nat.min_eq_left longer.le]
    rw [← sequence] at path
    obtain ⟨redex, owed⟩ := Control.LocalStrategy.Budget.cut_prefix first event last path
    rw [charge] at owed
    exact ⟨first, redex, event, refocused_branching_iff.mpr owed⟩

private theorem size_and_identity {fuel m t word history result}
    (run : Delivers language fuel m t word history result) : history.length ≤ fuel ∧
      ∀ {v}, result = .answer v → history = [] → v = t := by
  induction run with
  | value => exact ⟨Nat.zero_le _, fun same _ => (Result.answer.inj same).symm⟩
  | cut => exact ⟨by simp, by intro _ impossible; cases impossible⟩
  | root _ _ _ ih => exact ⟨by simp; omega, by intro _ _ impossible; cases impossible⟩
  | @resume fuel mode term word sub x rest earlier v later result ready _ _ child next =>
    refine ⟨by simp; omega, fun same empty => ?_⟩
    obtain ⟨first, last⟩ := List.append_eq_nil_iff.mp empty
    obtain ⟨⟨f, selected⟩, _⟩ := child_of_offer ((inspect_iff ..).mp ready)
    rw [next.2 same last, child.2 rfl first, language.readback selected]
  | childCut _ _ ih => exact ⟨ih.1, by intro _ impossible; cases impossible⟩

private def repliesAt (l : Language T M F E) (fuel : Nat) (m : M) (term : T)
    (word : List (Item M F)) : Set (List E × Result T E) :=
  {entry | Delivers l fuel m term word entry.1 entry.2}

/-- Every fixed guest allowance has finitely many replies when a field
call descends in a structural rank. This includes diverging and stuck
branches and places no single-candidate restriction on root menus. -/
private theorem finite_replies_at (l : Language T M F E) (rank : T → Nat)
    (descends : ∀ t f x, l.locate t f = some x → rank x.child < rank t)
    (fuel : Nat) (m : M) (term : T) (word : List (Item M F)) :
    (repliesAt l fuel m term word).Finite := by
  cases offered : inspect l m term word with
  | value =>
    apply (Set.finite_singleton ([], Result.answer term)).subset
    rintro ⟨history, result⟩ run
    change Delivers l fuel m term word history result at run
    cases run <;> simp_all
  | stuck | pending =>
    apply Set.finite_empty.subset
    rintro ⟨history, result⟩ run
    change Delivers l fuel m term word history result at run
    cases run <;> simp_all
  | root first more =>
    let menu := first :: more
    cases fuel with
    | zero =>
      apply (menu.finite_toSet.image (fun candidate : E × T => (([] : List E), Result.pending term candidate.1))).subset
      rintro ⟨history, result⟩ run
      change Delivers l 0 m term word history result at run
      cases run with
      | cut ready chosen =>
        rw [offered] at ready
        cases ready
        exact ⟨_, chosen, rfl⟩
      | value | resume | childCut => simp_all
    | succ left =>
      let next := fun candidate : E × T =>
        (fun reply : List E × Result T E => (candidate.1 :: reply.1, reply.2)) ''
          repliesAt l left m candidate.2 (l.word m candidate.2)
      have finite : (⋃ candidate ∈ ({c | c ∈ menu} : Set (E × T)), next candidate).Finite :=
        menu.finite_toSet.biUnion fun candidate _ =>
          (finite_replies_at l rank descends left m candidate.2 (l.word m candidate.2)).image _
      apply finite.subset
      rintro ⟨history, result⟩ run
      change Delivers l (left + 1) m term word history result at run
      cases run with
      | @root _ _ _ _ _ _ e u trace _ ready chosen child =>
        rw [offered] at ready
        cases ready
        exact Set.mem_iUnion₂.mpr ⟨(e,u), chosen, (trace,result), child, rfl⟩
      | value | resume | childCut => simp_all
  | child sub x rest =>
    obtain ⟨⟨field, selected⟩, shorter⟩ := child_of_offer ((inspect_iff ..).mp offered)
    have smaller := descends term field x selected
    let extend (child : List E × Result T E) : Set (List E × Result T E) :=
      match child.2 with
      | .pending .. => {child}
      | .answer v => (fun reply : List E × Result T E => (child.1 ++ reply.1, reply.2)) ''
          repliesAt l (fuel - child.1.length) m (x.put v) rest
    have children := finite_replies_at l rank descends fuel sub x.child (l.word sub x.child)
    have finite : (⋃ child ∈ repliesAt l fuel sub x.child (l.word sub x.child), extend child).Finite := by
      apply children.biUnion
      rintro ⟨history, result⟩ run
      cases result with
      | pending => exact Set.finite_singleton _
      | answer value =>
        obtain ⟨within, restores⟩ := size_and_identity run
        have decreases : fuel - history.length < fuel ∨ (fuel - history.length = fuel ∧ x.put value = term) := by
          cases history with
          | nil => exact .inr ⟨rfl, by rw [restores rfl rfl, l.readback selected]⟩
          | cons e more => exact .inl (by simp only [List.length_cons] at within ⊢; omega)
        exact (finite_replies_at l rank descends (fuel - history.length) m (x.put value) rest).image _
    apply finite.subset
    rintro ⟨history, result⟩ run
    change Delivers l fuel m term word history result at run
    cases run with
    | @childCut _ _ _ _ _ _ _ _ redex event ready child =>
      rw [offered] at ready
      cases ready
      exact Set.mem_iUnion₂.mpr ⟨(history,.pending redex event), child, Set.mem_singleton _⟩
    | @resume _ _ _ _ _ _ _ earlier v later _ ready child next =>
      rw [offered] at ready
      cases ready
      exact Set.mem_iUnion₂.mpr ⟨(earlier,.answer v), child, (later,result), next, rfl⟩
    | value | cut | root => simp_all
termination_by (fuel, rank term, word.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ smaller)
  · rcases decreases with paid | ⟨sameFuel, restored⟩
    · exact Prod.Lex.left _ _ paid
    · rw [sameFuel, restored]
      exact Prod.Lex.right _ (Prod.Lex.right _ shorter)

theorem finite_authored_wave (p : EvaluationLocalWords.Program) (fuel : Nat) (mode : String)
    (subject : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
    {entry : List Mettapedia.OSLF.MeTTaIL.ReferenceStep.Witness × Result _ _ |
      Run p.interface fuel (.search (.eval (kind := mode) subject .nil)) entry.1 entry.2}.Finite := by
  apply (finite_replies_at p.interface sizeOf (EvaluationLocalWords.Readback.field_smaller p)
    fuel mode subject (p.interface.word mode subject)).subset
  intro entry run
  exact refocused_branching_iff.mpr run

theorem finite_private_wave (p : EvaluationLocalWords.Program) (fuel : Nat) (mode : String)
    (subject : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
    {reply | ∃ trace, Hosting.Premises.CallReturn.Walk (controller p.interface)
      ⟨.call ⟨fuel, mode, subject, p.interface.word mode subject⟩, []⟩ trace ⟨.returned reply, []⟩}.Finite := by
  apply ((finite_authored_wave p fuel mode subject).image
    (fun entry => Reply.mk entry.2 entry.1 (fuel - entry.1.length))).subset
  intro reply walk
  obtain ⟨source, remaining⟩ := (private_walk_iff_refocused p.interface fuel mode subject reply).mp walk
  refine ⟨(reply.history, reply.result), source, ?_⟩
  cases reply
  simp_all

end Mettapedia.GSLT.Compilation.EvaluationLocalMeteredCalls
