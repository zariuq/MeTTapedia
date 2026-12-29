module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Maximal
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Independent
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OccurrenceRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.StartPrivacy
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.HigherOrder
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.IssuedNames

/-!
# Closed handles in duplicated requests

Occurrence identities separate two deliveries even when the delivered terms agree.
The results concern contextual assignments at arbitrary arities and under object binders.

* `Copies.together_iff` tests one firing on the very snapshot in which its
  disjoint copy can also select rows. Checks and collects can inspect the whole
  snapshot. No preservation under adding rows is required.
* `Copies.determined` covers computed handles. For literal closed outputs,
  `Copies.maximal_collision` finds a colliding maximal firing of a finite program
  without requiring the two requests to consume the entire store.
* `independent_collision` copies an entire successful trace on disjoint addresses.
  The two final stores are observed together, without merging open knowledge.
  `no_anonymous_schedule` also applies to policies invariant under address renaming.
* `Control.count_one_blocks` and `Control.contrasting_schedules` distinguish enabled
  duplication from unrestricted duplication and possibility from inevitability.
* `tagged_iff` gives the exact separation condition for two local issuance histories.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.ClosedHandleCollisions

open Interface (Frames)
open Interface.Frames (Frame contextual)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Contextual (Terms declarations canonicalOpening copair extend)
open JointFirings
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)
open Reflection.Acting.HigherOrder (atom atom_injective)

variable {S : Signature} {O : Type} {P : Program (Terms S)}

abbrev Map (A B : Frame S) := Assignment A.arity B.arity

/-! ## Two openings at the same entry state -/

section Copies

variable (s : State (Terms S) O) (r : Rule (Terms S)) (site : P.Occurrences r)
  (seen : List (Finset O)) (p q : Selection O)

/-- Each use occupies a different summand of the declarations. -/
abbrev locals := extend S r.locals r.locals

abbrev left : Map r.locals (extend S s.frame (locals r)) :=
  (contextual S).comp (canonicalOpening S s.frame (locals r))
    (Contextual.weakenNames S r.locals r.locals)

abbrev right : Map r.locals (extend S s.frame (locals r)) :=
  (contextual S).comp (canonicalOpening S s.frame (locals r))
    (canonicalOpening S r.locals r.locals)

abbrev memberAt {x : Frame S} (j : Map r.locals (extend S s.frame x)) :
    Member O (declarations S) P (a := s.frame) x :=
  ⟨r, site, j, p, seen⟩

abbrev single : Firing O (declarations S) P s.frame :=
  Contextual.canonical r site p seen

def pair : Bag O (declarations S) P s.frame :=
  ⟨locals r, [memberAt s r site seen p (left s r), memberAt s r site seen q (right s r)]⟩

/-- All solutions of the original frame and of the two rules can be chosen independently. -/
theorem fresh_pair : (pair s r site seen p q).Fresh (contextual S) s := by
  intro B g h k
  refine ⟨copair S g (copair S h k), ⟨fun t _ => Contextual.copair_weaken S g _ t, ?_⟩, ?_⟩
  · intro t _
    change (contextual S).act (copair S g (copair S h k)) ((contextual S).act (left s r) t) =
      (contextual S).act h t
    erw [left, (contextual S).act_comp]
    exact (Contextual.copair_opening S g _ _).trans (Contextual.copair_weaken S h k t)
  · intro t _
    change (contextual S).act (copair S g (copair S h k)) ((contextual S).act (right s r) t) =
      (contextual S).act k t
    erw [right, (contextual S).act_comp]
    exact (Contextual.copair_opening S g _ _).trans (Contextual.copair_opening S h k t)

/-- The positive equations after assigning the ambient and local declarations. -/
def equations {B : Frame S} (g : Map s.frame B) (h : Map r.locals B) :
    EquationStore (Terms S B) :=
  (contextual S).applyStore g s.knowledge ++
  ((r.body.take.map ((contextual S).act h)).zip ((p.taken.map s.label).map ((contextual S).act g))) ++
  ((r.body.read.map ((contextual S).act h)).zip ((p.read.map s.label).map ((contextual S).act g))) ++
  (contextual S).applyStore h r.body.tell

def solves {B : Frame S} (g : Map s.frame B) (h : Map r.locals B) : Prop :=
  ∀ e ∈ equations s r p g h, e.1 = e.2

section Projection

variable {x B : Frame S} (j : Map r.locals (extend S s.frame x))
  (u : Map (extend S s.frame x) B) (g : Map s.frame B) (h : Map r.locals B)
  (state : ∀ t, (contextual S).act u ((contextual S).act (Contextual.weakenNames S s.frame x) t) =
    (contextual S).act g t)
  (rule : ∀ t, (contextual S).act u ((contextual S).act j t) = (contextual S).act h t)

include state rule in
theorem evaluated :
    (contextual S).applyStore u ((memberAt s r site seen p j).firing.information (contextual S) s) =
      equations s r p g h := by
  simp only [equations, memberAt, Member.firing, Firing.information, Firing.matching,
    Firing.row, Firing.opened, RuleInstance.map, Frames.applyStore, List.map_append,
    List.map_map, List.map_zipWith, List.zip_eq_zipWith, List.zipWith_map_left,
    List.zipWith_map_right, Function.comp_def, declarations, state, rule]

include state rule in
theorem models_iff :
    (contextual S).Models u ((memberAt s r site seen p j).firing.information (contextual S) s) ↔
      solves s r p g h := by
  unfold solves
  rw [← evaluated s r site seen p j u g h state rule]
  constructor
  · intro model e inside
    obtain ⟨eq, mem, rfl⟩ := List.mem_map.mp inside
    exact model eq mem
  · exact fun known e inside => known _ (List.mem_map_of_mem inside)

/-- Checks see the full entry state and the original claimed census. -/
def asks {B : Frame S} (g : Map s.frame B) (h : Map r.locals B) : Prop :=
  (∀ c ∈ r.body.checks, checkHolds (contextual S) ((contextual S).id B)
    (fun o => (contextual S).act g (s.label o)) s.present (c.map ((contextual S).act h))) ∧
  ∀ c ∈ r.collect.zip seen,
    matchesAt (contextual S) ((contextual S).id B) (fun o => (contextual S).act g (s.label o))
      s.present ((contextual S).act h c.1) = c.2

include state rule in
theorem holds_iff :
    (memberAt s r site seen p j).firing.Holds (contextual S) s u ↔ asks s r seen g h := by
  let row := fun o => (contextual S).act (Contextual.weakenNames S s.frame x) (s.label o)
  let label := fun o => (contextual S).act g (s.label o)
  have hits (t : Terms S r.locals) :
      matchesAt (contextual S) u row s.present ((contextual S).act j t) =
        matchesAt (contextual S) ((contextual S).id B) label s.present ((contextual S).act h t) := by
    ext o
    simp only [mem_matchesAt, row, label, Frames.act_id, state, rule]
  have guards (c : Check (Terms S r.locals)) :
      checkHolds (contextual S) u row s.present (c.map ((contextual S).act j)) ↔
        checkHolds (contextual S) ((contextual S).id B) label s.present (c.map ((contextual S).act h)) := by
    cases c with
    | equal _ _ => simp only [Check.map, checkHolds, Frames.act_id, rule]
    | predicate quant t =>
      apply quant.holds_congr
      intro o _
      simp only [row, label, Frames.act_id, state, rule]
    | count _ _ => simp only [Check.map, checkHolds, hits]
  simp only [Firing.Holds, memberAt, Member.firing, Firing.opened, Firing.collectOpened,
    RuleInstance.map, List.zip_map_left, List.forall_mem_map, asks]
  refine and_congr (forall₂_congr fun c _ => guards c) (forall₂_congr fun e _ => ?_)
  exact iff_of_eq (congrArg (· = e.2) (hits e.1))

end Projection

theorem projection {x B : Frame S} (j : Map r.locals (extend S s.frame x))
    (u : Map (extend S s.frame x) B) :
    let g := (contextual S).comp u (Contextual.weakenNames S s.frame x)
    let h := (contextual S).comp u j
    ((contextual S).Models u ((memberAt s r site seen p j).firing.information (contextual S) s) ↔
      solves s r p g h) ∧
    ((memberAt s r site seen p j).firing.Holds (contextual S) s u ↔ asks s r seen g h) :=
  ⟨models_iff s r site seen p j u _ _
      (fun t => ((contextual S).act_comp _ _ t).symm)
      (fun t => ((contextual S).act_comp _ _ t).symm),
    holds_iff s r site seen p j u _ _
      (fun t => ((contextual S).act_comp _ _ t).symm)
      (fun t => ((contextual S).act_comp _ _ t).symm)⟩

theorem single_at {B : Frame S} (g : Map s.frame B) (h : Map r.locals B) :
    ((contextual S).Models (copair S g h) ((single s r site seen p).information (contextual S) s) ↔
      solves s r p g h) ∧
    ((single s r site seen p).Holds (contextual S) s (copair S g h) ↔ asks s r seen g h) :=
  ⟨models_iff s r site seen p (canonicalOpening S s.frame r.locals) (copair S g h) g h
      (Contextual.copair_weaken S g h) (Contextual.copair_opening S g h),
    holds_iff s r site seen p (canonicalOpening S s.frame r.locals) (copair S g h) g h
      (Contextual.copair_weaken S g h) (Contextual.copair_opening S g h)⟩

theorem joint_iff {B : Frame S} (u : Map (extend S s.frame (locals r)) B) :
    (contextual S).Models u ((pair s r site seen p q).information (contextual S) s) ↔
      (contextual S).Models u ((memberAt s r site seen p (left s r)).firing.information (contextual S) s) ∧
      (contextual S).Models u ((memberAt s r site seen q (right s r)).firing.information (contextual S) s) := by
  simp only [pair, Bag.information, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Member.information_eq, Frames.models_append]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

abbrev diagonal {B : Frame S} (g : Map s.frame B) (h : Map r.locals B) :=
  copair S g (copair S h h)

theorem diagonal_left {B : Frame S} (g : Map s.frame B) (h : Map r.locals B) (t : Terms S r.locals) :
    (contextual S).act (diagonal s r g h) ((contextual S).act (left s r) t) = (contextual S).act h t := by
  erw [left, (contextual S).act_comp]
  exact (Contextual.copair_opening S g _ _).trans (Contextual.copair_weaken S h h t)

theorem diagonal_right {B : Frame S} (g : Map s.frame B) (h : Map r.locals B) (t : Terms S r.locals) :
    (contextual S).act (diagonal s r g h) ((contextual S).act (right s r) t) = (contextual S).act h t := by
  erw [right, (contextual S).act_comp]
  exact (Contextual.copair_opening S g _ _).trans (Contextual.copair_opening S h h t)

variable [DecidableEq O]

/-- Physical conditions only. The two lists of selected labels agree pointwise.
Reads may be shared. All output addresses are fresh in the entry state. -/
structure Copies (s : State (Terms S) O) (p q : Selection O) : Prop where
  takes : p.taken.map s.label = q.taken.map s.label
  reads : p.read.map s.label = q.read.map s.label
  outputs : p.made.length = q.made.length
  distinct : (p.taken ++ q.taken).Nodup
  fresh : (p.made ++ q.made).Nodup
  enabled : Enabled (fun _ : O => ()) s.present
    (Selection.commit (T := Unit) ⟨p.taken ++ q.taken, p.read ++ q.read, p.made ++ q.made⟩)

variable {s p q}

theorem Copies.solves_iff (copies : Copies s p q) {B : Frame S} (g : Map s.frame B) (h : Map r.locals B) :
    solves s r p g h ↔ solves s r q g h := by
  unfold solves equations
  rw [copies.takes, copies.reads]

/-- Duplicate a solution, including any choices it makes for higher-order locals. -/
theorem Copies.diagonal_models (copies : Copies s p q) {B : Frame S}
    (g : Map s.frame B) (h : Map r.locals B) (model : solves s r p g h) :
    (contextual S).Models (diagonal s r g h) ((pair s r site seen p q).information (contextual S) s) := by
  apply (joint_iff s r site seen p q _).mpr
  exact ⟨(models_iff s r site seen p (left s r) _ g h (Contextual.copair_weaken S g _)
    (diagonal_left s r g h)).mpr model,
    (models_iff s r site seen q (right s r) _ g h (Contextual.copair_weaken S g _)
      (diagonal_right s r g h)).mpr ((copies.solves_iff r g h).mp model)⟩

theorem Copies.enabled_pair (copies : Copies s p q) :
    Enabled (fun _ : O => ()) s.present (pair s r site seen p q).selection.commit := by
  simpa only [pair, Bag.selection, List.flatMap_cons, List.flatMap_nil, List.append_nil, memberAt]
    using copies.enabled

theorem Copies.together (copies : Copies s p q)
    (one : (single s r site seen p).Admits (contextual S) s) :
    (pair s r site seen p q).AdmitsOwn (contextual S) s := by
  obtain ⟨⟨_, _, _, takeLen, readLen, madeLen, seenLen⟩, _, ⟨B, u, solved⟩, guarded⟩ := one
  have takeEq : p.taken.length = q.taken.length := by simpa using congrArg List.length copies.takes
  have readEq : p.read.length = q.read.length := by simpa using congrArg List.length copies.reads
  refine ⟨⟨fresh_pair s r site seen p q, ?_, ?_, ?_⟩, copies.enabled_pair r site seen,
    ⟨B, _, copies.diagonal_models r site seen _ _
      ((projection s r site seen p (canonicalOpening S s.frame r.locals) u).1.mp solved)⟩, ?_⟩
  · simpa only [pair,Bag.selection,List.flatMap_cons,List.flatMap_nil,List.append_nil,memberAt] using copies.distinct
  · simpa only [pair,Bag.selection,List.flatMap_cons,List.flatMap_nil,List.append_nil,memberAt] using copies.fresh
  · intro m inside
    rcases List.mem_cons.mp inside with rfl | rest
    · exact ⟨takeLen,readLen,madeLen,seenLen⟩
    · obtain rfl := List.mem_singleton.mp rest
      exact ⟨takeLen.trans takeEq,readLen.trans readEq,madeLen.trans copies.outputs,seenLen⟩
  · have safe {C : Frame S} {g : Map s.frame C} {h : Map r.locals C}
        (model : solves s r p g h) : asks s r seen g h :=
      (single_at s r site seen p g h).2.mp
        (guarded C (copair S g h) ((single_at s r site seen p g h).1.mpr model))
    intro m inside
    rcases List.mem_cons.mp inside with rfl | rest
    · intro C v model
      have image := projection s r site seen p (left s r) v
      exact image.2.mpr (safe (image.1.mp model))
    · obtain rfl := List.mem_singleton.mp rest
      intro C v model
      have image := projection s r site seen q (right s r) v
      exact image.2.mpr (safe ((copies.solves_iff r _ _).mpr (image.1.mp model)))

/-- The diagonal also reflects failed guards. No monotonicity of the guards
is assumed. The one firing must be enabled in the state containing both copies. -/
theorem Copies.together_iff (copies : Copies s p q) :
    (pair s r site seen p q).Admits (contextual S) s ↔
      (single s r site seen p).Admits (contextual S) s := by
  refine ⟨?_, fun one => Bag.admits_of_admitsOwn _ (copies.together r site seen one)⟩
  rintro ⟨⟨_, _, _, lengths⟩, enabled, ⟨B, u, solved⟩, asksAll⟩
  have first := (joint_iff s r site seen p q u).mp solved
  have cut := (projection s r site seen p (left s r) u).1.mp first.1
  refine ⟨⟨Contextual.canonical_fresh s r site p seen, (List.nodup_append.mp copies.distinct).1,
    (List.nodup_append.mp copies.fresh).1, lengths _ List.mem_cons_self⟩,
    Bag.enabled_member enabled List.mem_cons_self,
    ⟨B, _, (single_at s r site seen p _ _).1.mpr cut⟩, ?_⟩
  intro C v model
  have data := projection s r site seen p (canonicalOpening S s.frame r.locals) v
  apply data.2.mpr
  let g := (contextual S).comp v (Contextual.weakenNames S s.frame r.locals)
  let h := (contextual S).comp v (canonicalOpening S s.frame r.locals)
  have both := copies.diagonal_models r site seen g h (data.1.mp model)
  exact (holds_iff s r site seen p (left s r) _ g h (Contextual.copair_weaken S g _)
    (diagonal_left s r g h)).mp (asksAll C _ both _ List.mem_cons_self)

end Copies

/-! ## Published values -/

section Publication

variable [DecidableEq O] {s : State (Terms S) O} {r : Rule (Terms S)}
  {site : P.Occurrences r} {seen : List (Finset O)} {p q : Selection O} {sort : S.Srt}

/-- Occurrence and value are separate. A client sees a closed handle
exactly when a live row has that closed binding term as its label. -/
def carries (s : State (Terms S) O) (o : O) (h : Term S [] sort) : Prop :=
  o ∈ s.present ∧ s.label o = atom h s.frame

def collision (s : State (Terms S) O) (h : Term S [] sort) : Prop :=
  ∃ i j, i ≠ j ∧ carries s i h ∧ carries s j h

theorem rigid {A B : Frame S} (f : Map A B) (h : Term S [] sort) :
    (contextual S).act f (atom h A) = atom h B :=
  congrArg observe (Rigid.instantiate_include f h)

/-- The two lists of produced terms are retained at their own addresses.
This identifies arbitrary outputs, before any choice of a solution. -/
theorem published (ad : (pair s r site seen p q).Admits (contextual S) s)
    {t : Terms S r.locals} (made : t ∈ r.body.produce) :
    let out := (pair s r site seen p q).result (contextual S) s
    ∃ i ∈ p.made, ∃ j ∈ q.made, i ≠ j ∧ i ∈ out.present ∧ j ∈ out.present ∧
      out.label i = (contextual S).act (left s r) t ∧
      out.label j = (contextual S).act (right s r) t := by
  let l := r.body.produce.map ((contextual S).act (left s r))
  let k := r.body.produce.map ((contextual S).act (right s r))
  have lengths := ad.1.2.2.2
  have lp : p.made.length = l.length := by
    rw [show l.length = r.body.produce.length from List.length_map _]
    exact (lengths _ List.mem_cons_self).2.2.1.symm
  have lq : q.made.length = k.length := by
    rw [show k.length = r.body.produce.length from List.length_map _]
    exact (lengths _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2.1.symm
  have madeL : (contextual S).act (left s r) t ∈ (p.made.zip l).map Prod.snd := by
    rw [List.map_snd_zip lp.ge]
    exact List.mem_map_of_mem made
  have madeR : (contextual S).act (right s r) t ∈ (q.made.zip k).map Prod.snd := by
    rw [List.map_snd_zip lq.ge]
    exact List.mem_map_of_mem made
  obtain ⟨⟨i,_⟩,atI,rfl⟩ := List.mem_map.mp madeL
  obtain ⟨⟨j,_⟩,atJ,rfl⟩ := List.mem_map.mp madeR
  have ip := (List.of_mem_zip atI).1
  have jq := (List.of_mem_zip atJ).1
  have ids : (pair s r site seen p q).selection.made = p.made ++ q.made := by
    simp [pair, Bag.selection, memberAt]
  have labs : (pair s r site seen p q).produce (contextual S) = l ++ k := by
    simp [pair, Bag.produce, memberAt, Member.firing, Firing.opened, RuleInstance.map, l, k]
  have nd := ad.1.2.2.1
  rw [ids] at nd
  refine ⟨i, ip, j, jq, (List.nodup_append.mp nd).2.2 _ ip _ jq,
    mem_fire.mpr (.inr (List.mem_toFinset.mpr (ids.symm ▸ List.mem_append_left _ ip))),
    mem_fire.mpr (.inr (List.mem_toFinset.mpr (ids.symm ▸ List.mem_append_right _ jq))), ?_⟩
  simp only [Bag.result, ids, labs]
  have labels := Firing.relabel_zip (Tm := Terms S)
    (fun o => (contextual S).act (Contextual.weakenNames S s.frame (locals r)) (s.label o))
    _ (l ++ k) nd (by rw [List.length_append, List.length_append, lp, lq])
  rw [List.zip_append lp] at labels
  exact ⟨labels _ (List.mem_append_left _ atI), labels _ (List.mem_append_right _ atJ)⟩

theorem Copies.collide (copies : Copies s p q)
    (one : (single s r site seen p).Admits (contextual S) s)
    {h : Term S [] sort} (closed : atom h r.locals ∈ r.body.produce) :
    collision ((pair s r site seen p q).result (contextual S) s) h := by
  obtain ⟨i,_,j,_,diff,hi,hj,vi,vj⟩ := published ((copies.together_iff r site seen).mpr one) closed
  exact ⟨i,j,diff,⟨hi,vi.trans (rigid _ h)⟩,hj,vj.trans (rigid _ h)⟩

/-- Even an open output admits a common solution assigning both rows the
same value. This does not say that all solutions do so. -/
theorem Copies.same_solution (copies : Copies s p q)
    (one : (single s r site seen p).Admits (contextual S) s)
    {t : Terms S r.locals} (made : t ∈ r.body.produce) :
    let out := (pair s r site seen p q).result (contextual S) s
    ∃ (B : Frame S) (u : Map out.frame B), (contextual S).Models u out.knowledge ∧
      ∃ i j, i ≠ j ∧ i ∈ out.present ∧ j ∈ out.present ∧
        (contextual S).act u (out.label i) = (contextual S).act u (out.label j) := by
  obtain ⟨i,_,j,_,diff,hi,hj,vi,vj⟩ := published ((copies.together_iff r site seen).mpr one) made
  obtain ⟨B, u, model⟩ := one.2.2.1
  let g := (contextual S).comp u (Contextual.weakenNames S s.frame r.locals)
  let h := (contextual S).comp u (canonicalOpening S s.frame r.locals)
  have cut := (projection s r site seen p (canonicalOpening S s.frame r.locals) u).1.mp model
  refine ⟨B, diagonal s r g h, copies.diagonal_models r site seen g h cut, i,j,diff,hi,hj,?_⟩
  rw [vi,vj]
  exact (diagonal_left s r g h t).trans (diagonal_right s r g h t).symm

theorem Copies.no_unique_closed_reply (copies : Copies s p q)
    (one : (single s r site seen p).Admits (contextual S) s)
    {h : Term S [] sort} (closed : atom h r.locals ∈ r.body.produce) :
    ¬ ∀ b : Bag O (declarations S) P s.frame, b.members ≠ [] → b.Admits (contextual S) s →
      ¬ collision (b.result (contextual S) s) h :=
  fun safe => safe (pair s r site seen p q) (by simp [pair])
    ((copies.together_iff r site seen).mpr one) (copies.collide one closed)

/-- A private unknown is not a certificate of distinctness. Even after
excluding the occurrence itself, absence of its value is not entailed. -/
theorem Copies.no_absence (copies : Copies s p q)
    (one : (single s r site seen p).Admits (contextual S) s)
    {t : Terms S r.locals} (made : t ∈ r.body.produce) :
    let out := (pair s r site seen p q).result (contextual S) s
    ∃ i ∈ out.present, ¬ (contextual S).Entails out.knowledge (fun _ u =>
      checkHolds (contextual S) u out.label (out.present.erase i) (.predicate .none (out.label i))) := by
  obtain ⟨B,u,model,i,j,diff,hi,hj,eq⟩ := copies.same_solution one made
  exact ⟨i,hi,fun asked => asked B u model j (Finset.mem_erase.mpr ⟨diff.symm,hj⟩) eq⟩

/-- A computed reply may still contain metavariables in the raw result.
If solving one call always determines a particular closed reply, every
solution of the paired result assigns that reply to both addresses. -/
theorem Copies.determined (copies : Copies s p q)
    (one : (single s r site seen p).Admits (contextual S) s)
    {t : Terms S r.locals} (made : t ∈ r.body.produce) (h : Term S [] sort)
    (fixed : ∀ (B : Frame S) (v : Map (extend S s.frame r.locals) B),
      (contextual S).Models v ((single s r site seen p).information (contextual S) s) →
      (contextual S).act v ((contextual S).act (canonicalOpening S s.frame r.locals) t) = atom h B) :
    let out := (pair s r site seen p q).result (contextual S) s
    ∃ i j, i ≠ j ∧ i ∈ out.present ∧ j ∈ out.present ∧
      (contextual S).Entails out.knowledge (fun B u =>
        (contextual S).act u (out.label i) = atom h B ∧
        (contextual S).act u (out.label j) = atom h B) := by
  obtain ⟨i,_,j,_,diff,hi,hj,vi,vj⟩ := published ((copies.together_iff r site seen).mpr one) made
  refine ⟨i,j,diff,hi,hj,?_⟩
  intro B u both
  have value {g : Map s.frame B} {k : Map r.locals B} (model : solves s r p g k) :
      (contextual S).act k t = atom h B := by
    have answer := fixed B (copair S g k) ((single_at s r site seen p g k).1.mpr model)
    exact (Contextual.copair_opening S g k t).symm.trans answer
  obtain ⟨a,b⟩ := (joint_iff s r site seen p q u).mp both
  have l := (projection s r site seen p (left s r) u).1.mp a
  have k := (projection s r site seen q (right s r) u).1.mp b
  rw [vi,vj]
  exact ⟨((contextual S).act_comp u (left s r) t).symm.trans (value l),
    ((contextual S).act_comp u (right s r) t).symm.trans
      (value ((copies.solves_iff r _ _).mpr k))⟩

end Publication

/-! ## Maximality by coverage -/

section Saturation

private theorem shared {α β : Type*} (f : α → List β) {xs : List α}
    (nd : (xs.flatMap f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    {o : β} (ox : o ∈ f x) (oy : o ∈ f y) : x = y := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (nd.2.2 _ ox _ (List.mem_flatMap.mpr ⟨_,hy',oy⟩) rfl)
    · exact False.elim (nd.2.2 _ oy _ (List.mem_flatMap.mpr ⟨_,hx',ox⟩) rfl)
    · exact ih nd.2.1 hx' hy'

variable [DecidableEq O] {s : State (Terms S) O}

/-- Maximality follows if every other match needs a row already taken.
Unrelated reads and unused rows are allowed. -/
theorem maximal_of_cover {b : Bag O (declarations S) P s.frame}
    (ad : b.Admits (contextual S) s) (distinct : b.Distinct)
    (cover : ∀ c : Bag O (declarations S) P s.frame, c.Admits (contextual S) s →
        ∀ m ∈ c.members, ∃ o ∈ m.selection.taken, o ∈ b.selection.taken) :
    b.AdmitsMaximal (contextual S) s := by
  refine ⟨ad, distinct, ?_⟩
  intro c ok _ sub k hk
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  obtain ⟨o, om, taken⟩ := cover c ok m hm
  obtain ⟨n, hn, on⟩ := List.mem_flatMap.mp taken
  have kn : n.key ∈ b.members.map Member.key := List.mem_map_of_mem hn
  obtain ⟨z, hz, eq⟩ := List.mem_map.mp (sub _ kn)
  have oz : o ∈ z.selection.taken := by
    rw [show z.selection.taken = n.selection.taken from congrArg (fun a => a.2.1) eq]
    exact on
  have same := shared (fun a : Member O (declarations S) P c.ext => a.selection.taken)
    ok.1.2.1 hm hz om oz
  exact same.symm ▸ eq.symm ▸ kn

theorem Copies.maximal {r : Rule (Terms S)} {site : P.Occurrences r} {seen : List (Finset O)}
    {p q : Selection O} (copies : Copies s p q)
    (one : (single s r site seen p).Admits (contextual S) s)
    (consumes : ∀ r ∈ P, r.body.take ≠ []) (all : ∀ o ∈ s.present, o ∈ p.taken ++ q.taken) :
    (pair s r site seen p q).AdmitsMaximal (contextual S) s := by
  apply maximal_of_cover ((copies.together_iff r site seen).mpr one)
  · have someTake : p.taken ≠ [] := by
      intro empty
      apply consumes r ⟨site.1,site.2⟩
      exact List.length_eq_zero_iff.mp (one.1.2.2.2.1.trans (show p.taken.length = 0 by rw [empty]; rfl))
    have diff : p.taken ≠ q.taken := by
      obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil p.taken someTake
      exact fun eq => (List.nodup_append.mp copies.distinct).2.2 o ho o (eq ▸ ho) rfl
    simp [Bag.Distinct, pair, Member.key, Member.site, memberAt, diff]
  · intro c ok m inside
    have nonempty : m.selection.taken ≠ [] := by
      intro empty
      apply consumes _ m.member
      exact List.length_eq_zero_iff.mp ((ok.1.2.2.2 m inside).1.trans (by rw [empty];rfl))
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil m.selection.taken nonempty
    refine ⟨o, ho, ?_⟩
    have present := (Bag.enabled_member ok.2.1 inside).taken_subset (List.mem_toFinset.mpr ho)
    simpa [pair, Bag.selection, memberAt] using all o present

end Saturation

/-! ## Unrelated work in a maximal step -/

section Maximal

variable [DecidableEq O] {s : State (Terms S) O} {sort : S.Srt}

private abbrev Chart (s : State (Terms S) O) (P : Program (Terms S)) :=
  (i : P.Site) × (Fin (P.rule i).body.take.length → ↥s.present) ×
    (Fin (P.rule i).body.read.length → ↥s.present)

private def keyOf (s : State (Terms S) O) (P : Program (Terms S)) (c : Chart s P) :
    P.Site × List O × List O :=
  (c.1, List.ofFn (fun i => (c.2.1 i).1), List.ofFn (fun i => (c.2.2 i).1))

omit [DecidableEq O] in
private theorem draw {n : ℕ} (xs : List O) (length : n = xs.length)
    (present : ∀ o ∈ xs, o ∈ s.present) :
    ∃ f : Fin n → ↥s.present, List.ofFn (fun i => (f i).1) = xs := by
  subst n
  exact ⟨fun i => ⟨xs.get i,present _ (List.get_mem xs i)⟩, List.ofFn_get _⟩

private theorem covers_chart {b : Bag O (declarations S) P s.frame}
    (ad : b.Admits (contextual S) s) :
    ∀ k ∈ b.members.map Member.key, k ∈ Set.range (keyOf s P) := by
  intro k hk
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  have ok := Bag.enabled_member ad.2.1 hm
  obtain ⟨lt,lr,_⟩ := ad.1.2.2.2 m hm
  have atSite : P.rule m.site = m.rule := m.firing.rule_site
  rw [← atSite] at lt lr
  obtain ⟨take,t⟩ := draw (s := s) _ lt
    (fun _ known => ok.taken_subset (List.mem_toFinset.mpr known))
  obtain ⟨read,r⟩ := draw (s := s) _ lr
    (fun _ known => ok.kept_subset (List.mem_toFinset.mpr known))
  exact ⟨⟨m.site,take,read⟩,Prod.ext rfl (Prod.ext t r)⟩

/-- Finite sites and a finite entry store bound the ordered keys, even
with arbitrary higher-order openings, extra reads and unbounded output
addresses. Maximize over all supersets, without any one-key greedy step. -/
theorem maximal_extension [Finite P.Site] {b : Bag O (declarations S) P s.frame}
    (ad : b.Admits (contextual S) s) (distinct : b.Distinct) :
    ∃ c : Bag O (declarations S) P s.frame, c.AdmitsMaximal (contextual S) s ∧
      b.members.map Member.key ⊆ c.members.map Member.key := by
  classical
  have finite : (Set.range (keyOf s P)).Finite := Set.finite_range _
  let keys := fun a : Bag O (declarations S) P s.frame => (a.members.map Member.key).toFinset
  have bound (a : Bag O (declarations S) P s.frame) (ok : a.Admits (contextual S) s) :
      (keys a).card ≤ finite.toFinset.card :=
    Finset.card_le_card fun _ h => finite.mem_toFinset.mpr (covers_chart ok _ (List.mem_toFinset.mp h))
  let possible := fun n => ∃ a : Bag O (declarations S) P s.frame,
    a.Admits (contextual S) s ∧ a.Distinct ∧ b.members.map Member.key ⊆ a.members.map Member.key ∧
    (keys a).card = n
  have here : possible (keys b).card := ⟨b,ad,distinct,fun _ h => h,rfl⟩
  obtain ⟨c,ok,d,kept,size⟩ := Nat.findGreatest_spec (P := possible) (bound b ad) here
  refine ⟨c,⟨ok,d,?_⟩,kept⟩
  intro a adm diff sub k hk
  have more : possible (keys a).card := ⟨a,adm,diff,fun _ h => sub _ (kept h),rfl⟩
  have le : (keys a).card ≤ (keys c).card :=
    size.symm ▸ Nat.le_findGreatest (P := possible) (bound a adm) more
  have eq : keys c = keys a := Finset.eq_of_subset_of_card_le
    (fun _ h => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp h))) le
  exact List.mem_toFinset.mp (show k ∈ keys c by rw [eq]; exact List.mem_toFinset.mpr hk)

private theorem writes {b : Bag O (declarations S) P s.frame}
    (ad : b.Admits (contextual S) s) {m : Member O (declarations S) P b.ext} (inside : m ∈ b.members)
    {h : Term S [] sort} (closed : atom h m.rule.locals ∈ m.rule.body.produce) :
    ∃ o ∈ m.selection.made, carries (b.result (contextual S) s) o h := by
  let made := fun a : Member O (declarations S) P b.ext => a.selection.made
  let values : Member O (declarations S) P b.ext → List (Terms S ((declarations S).target b.ext)) :=
    fun a => (a.firing.opened (contextual S)).produce
  have lens : ∀ a ∈ b.members, (made a).length = (values a).length := by
    intro a ha
    simpa only [made,values,Firing.opened,Member.firing,RuleInstance.map,List.length_map] using
      (ad.1.2.2.2 a ha).2.2.1.symm
  have len : b.selection.made.length = (b.produce (contextual S)).length := by
    change (b.members.flatMap made).length = (b.members.flatMap values).length
    rw [List.length_flatMap, List.length_flatMap, List.map_congr_left lens]
  have present : atom h ((declarations S).target b.ext) ∈ ((made m).zip (values m)).map Prod.snd := by
    rw [List.map_snd_zip (lens m inside).ge, ← rigid m.opening h]
    exact List.mem_map_of_mem closed
  obtain ⟨⟨i,_⟩, atI, rfl⟩ := List.mem_map.mp present
  have write := (List.of_mem_zip atI).1
  refine ⟨i,write,mem_fire.mpr (.inr (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨m,inside,write⟩))),?_⟩
  have all := Firing.relabel_zip (Tm := Terms S)
    (fun o => (contextual S).act ((declarations S).weaken b.ext) (s.label o))
    _ _ ad.1.2.2.1 len
  exact all _ ((zip_flatMap made values b.members lens).symm ▸ List.mem_flatMap.mpr ⟨m,inside,atI⟩)

/-- A finite program can also allow unrelated work, including read-only
rules. Some maximal choice still contains the two colliding publications.
No restriction is placed on other maximal choices. -/
theorem Copies.maximal_collision [Finite P.Site] {r : Rule (Terms S)} {site : P.Occurrences r}
    {seen : List (Finset O)} {p q : Selection O} (copies : Copies s p q)
    (different : (p.taken,p.read) ≠ (q.taken,q.read))
    (one : (single s r site seen p).Admits (contextual S) s)
    {h : Term S [] sort} (closed : atom h r.locals ∈ r.body.produce) :
    ∃ c : Bag O (declarations S) P s.frame, c.AdmitsMaximal (contextual S) s ∧
      collision (c.result (contextual S) s) h := by
  let l := memberAt s r site seen p (left s r)
  let k := memberAt s r site seen q (right s r)
  have diff : l.key ≠ k.key := fun eq => different (congrArg Prod.snd eq)
  have dist : (pair s r site seen p q).Distinct := by
    change [l.key,k.key].Nodup
    simp [diff]
  obtain ⟨c,maximal,sub⟩ := maximal_extension ((copies.together_iff r site seen).mpr one) dist
  obtain ⟨m,hm,em⟩ := List.mem_map.mp (sub (show l.key ∈ _ from List.mem_cons_self))
  obtain ⟨n,hn,en⟩ := List.mem_map.mp (sub (show k.key ∈ _ from List.mem_cons_of_mem _ List.mem_cons_self))
  have produces (z : Member O (declarations S) P c.ext) (same : z.site = site.1) :
      atom h z.rule.locals ∈ z.rule.body.produce := by
    rw [show z.rule = r from z.firing.rule_site.symm.trans ((congrArg P.rule same).trans site.2)]
    exact closed
  obtain ⟨i,hi,ci⟩ := writes maximal.1 hm (produces m (congrArg Prod.fst em))
  obtain ⟨j,hj,cj⟩ := writes maximal.1 hn (produces n (congrArg Prod.fst en))
  refine ⟨c,maximal,i,j,?_,ci,cj⟩
  intro same
  have eq := shared (fun a : Member O (declarations S) P c.ext => a.selection.made)
    maximal.1.1.2.2.1 hm hn hi (same.symm ▸ hj)
  exact diff (em.symm.trans ((congrArg Member.key eq).trans en))

end Maximal

/-! ## Independent runs -/

section Runs

variable [DecidableEq O] {s : State (Terms S) O} {sort : S.Srt}

abbrev machine (P : Program (Terms S)) (O : Type) [DecidableEq O] :=
  (bagStep (contextual S) O (declarations S) P).toStep

abbrev Packet (P : Program (Terms S)) (O : Type) :=
  (s : State (Terms S) O) × Bag O (declarations S) P s.frame

def move (π : Equiv.Perm O) (f : Packet P O) : Packet P O :=
  ⟨Equivalence.renameState π f.1, OccurrenceRenaming.rename π f.2⟩

/-- An entire execution with the same sites and opening choices under
a permutation of addresses. A scheduler can also be restricted to any family
of such traces invariant under address renaming. -/
theorem copy_run (π : Equiv.Perm O) (run : (machine P O).Run s) :
    ∃ other : (machine P O).Run (Equivalence.renameState π s),
      other.word = run.word.map (move π) ∧ other.last = Equivalence.renameState π run.last := by
  induction run with
  | nil s => exact ⟨.nil _, rfl, rfl⟩
  | @cons s f ok rest ih =>
    have ad : (machine P O).Admits (s := Equivalence.renameState π s) (OccurrenceRenaming.rename π f) := by
      refine ⟨?_, (OccurrenceRenaming.admits_rename (contextual S) π s f).mpr ok.2⟩
      exact fun empty => ok.1 (List.map_eq_nil_iff.mp empty)
    have result : (machine P O).result _ ad = Equivalence.renameState π ((machine P O).result f ok) :=
      OccurrenceRenaming.result_rename (contextual S) π s f
    rw [← result] at ih
    obtain ⟨tail, word, last⟩ := ih
    exact ⟨.cons _ ad tail, congrArg (List.cons _) word, last⟩

/-- Every address that is live at any cut, including the last one. -/
noncomputable def footprint (run : (machine P O).Run s) : Finset O :=
  run.last.present ∪ (run.word.flatMap fun e => e.1.present.toList).toFinset

theorem initial_subset (run : (machine P O).Run s) : s.present ⊆ footprint run := by
  intro o ho
  cases run with
  | nil _ => exact Finset.mem_union_left _ ho
  | cons _ _ _ =>
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, Finset.mem_toList.mpr ho⟩))

/-- The observable rows are united after the independent computations.
No equation store is merged and no open unknowns are identified. -/
noncomputable def exported (s : State (Terms S) O) (h : Term S [] sort) : Finset O := by
  classical
  exact s.present.filter fun o => s.label o = atom h s.frame

omit [DecidableEq O] in
theorem mem_exported (s : State (Terms S) O) (h : Term S [] sort) (o : O) :
    o ∈ exported s h ↔ carries s o h := by
  classical
  exact Finset.mem_filter

/-- The exported handle occurs at least twice upon joining the results.
The second run avoids *every* occurrence of the first, even those it consumed. -/
theorem independent_collision [Infinite O] (run : (machine P O).Run s)
    {h : Term S [] sort} {o : O} (shown : carries run.last o h) :
    ∃ (π : Equiv.Perm O) (other : (machine P O).Run (Equivalence.renameState π s)),
      other.word = run.word.map (move π) ∧ other.last = Equivalence.renameState π run.last ∧
      Disjoint (footprint run) (footprint other) ∧
      2 ≤ (exported run.last h ∪ exported other.last h).card := by
  obtain ⟨π, _, away⟩ := exists_perm_moving (footprint run) ∅ (footprint run) (by simp)
  obtain ⟨other, word, last⟩ := copy_run π run
  have disjoint : Disjoint (footprint run) (footprint other) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hout
    unfold footprint at hout
    rw [word, last] at hout
    rcases Finset.mem_union.mp hout with final | earlier
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp final
      exact away j (Finset.mem_union_left _ hj) hi
    · obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp earlier)
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (Finset.mem_toList.mp mem)
      exact away j (Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨a,ha,Finset.mem_toList.mpr hj⟩))) hi
  refine ⟨π,other,word,last,disjoint,?_⟩
  have ho : o ∈ footprint run := Finset.mem_union_left _ shown.1
  have ne : π o ≠ o := fun eq => away o ho (eq.symm ▸ ho)
  have old := (mem_exported run.last h o).mpr shown
  have new : π o ∈ exported other.last h := by
    rw [last, mem_exported]
    exact ⟨Finset.mem_map_of_mem _ shown.1, by simpa [Equivalence.renameState] using shown.2⟩
  have sub : ({π o, o} : Finset O) ⊆ exported run.last h ∪ exported other.last h := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_union_right _ new
    · rw [Finset.mem_singleton.mp ha]
      exact Finset.mem_union_left _ old
  simpa [ne] using Finset.card_le_card sub

end Runs

section Scheduling

variable [DecidableEq O] [Infinite O] {s : State (Terms S) O} {sort : S.Srt}

/-- Even an imposed schedule cannot guarantee distinct answers after
independent execution if its allowed traces survive occurrence renaming. -/
theorem no_anonymous_schedule (allowed : List (Packet P O) → Prop)
    (invariant : ∀ π w, allowed w → allowed (w.map (move π)))
    (run : (machine P O).Run s) (chosen : allowed run.word)
    {h : Term S [] sort} {o : O} (shown : carries run.last o h) :
    ¬ ∀ (π : Equiv.Perm O) (other : (machine P O).Run (Equivalence.renameState π s)),
      allowed other.word → Disjoint (footprint run) (footprint other) →
      (exported run.last h ∪ exported other.last h).card ≤ 1 := by
  obtain ⟨π,other,word,_,away,many⟩ := independent_collision run shown
  intro safe
  have ok : allowed other.word := word.symm ▸ invariant π run.word chosen
  exact Nat.not_succ_le_self 1 (many.trans (safe π other ok away))

end Scheduling

/-! ## Controls at arbitrary closed binding terms -/

namespace Control

variable {sort : S.Srt} (request reply : Term S [] sort)

abbrev vacant (S : Signature) : Frame S := ⟨Empty, Empty.elim⟩

def inbox (W : Finset ℕ) : State (Terms S) ℕ :=
  ⟨vacant S, [], W, fun _ => atom request (vacant S)⟩

/-- Require absence of a previous reply. Optionally require an exact
number of requests in the entry state as well. -/
def service (counts : List ℕ) : Rule (Terms S) :=
  ⟨vacant S, ⟨[atom request (vacant S)], [], [],
    .predicate .none (atom reply (vacant S)) ::
      counts.map (fun k => .count (atom request (vacant S)) k),
    [atom reply (vacant S)]⟩, []⟩

abbrev here (ks : List ℕ) := Program.singletonOccurrence (service request reply ks)

def first : Selection ℕ := ⟨[0], [], [2]⟩
def second : Selection ℕ := ⟨[1], [], [3]⟩

abbrev serve (W : Finset ℕ) (ks : List ℕ) :=
  single (inbox request W) (service request reply ks) (here request reply ks) [] first

abbrev two (ks : List ℕ) :=
  pair (inbox request {0, 1}) (service request reply ks) (here request reply ks) [] first second

theorem copies : Copies (inbox request {0, 1}) first second := by
  refine ⟨rfl,rfl,rfl,by decide,by decide,?_⟩
  refine ⟨?_, ?_, by decide, ?_, fun _ m => by cases m⟩ <;> simp only [inbox] <;> decide

variable (ks : List ℕ) (W : Finset ℕ)

theorem matched {B : Frame S} (g h : Map (vacant S) B) :
    solves (inbox request W) (service request reply ks) first g h := by
  simp [solves, equations, Frames.applyStore, service, inbox, first, rigid]

theorem census (different : request ≠ reply) {B : Frame S} (g h : Map (vacant S) B) :
    asks (inbox request W) (service request reply ks) [] g h ↔ ∀ n ∈ ks, W.card = n := by
  have hit : matchesAt (contextual S) ((contextual S).id B)
      (fun _ : ℕ => atom request B) W (atom request B) = W := by
    ext o
    rw [mem_matchesAt]
    exact ⟨And.left,fun present => ⟨present,rfl⟩⟩
  have ne : ¬ (contextual S).E (atom reply B) (atom request B) :=
    fun eq => different ((atom_injective B) eq).symm
  simp [asks, service, inbox, Check.map, checkHolds, rigid, Frames.act_id, hit, ne]

theorem serve_iff (different : request ≠ reply) (present : 0 ∈ W) (fresh : 2 ∉ W) :
    (serve request reply W ks).Admits (contextual S) (inbox request W) ↔
      ∀ n ∈ ks, W.card = n := by
  let g := (contextual S).id (vacant S)
  have cut := single_at (inbox request W) (service request reply ks) (here request reply ks) []
    first g g
  have solution := cut.1.mpr (matched request reply ks W g g)
  constructor
  · intro ok
    exact (census request reply ks W different g g).mp (cut.2.mp (ok.2.2.2 _ _ solution))
  · intro counts
    refine ⟨⟨Contextual.canonical_fresh _ _ _ _ _, List.nodup_singleton _, List.nodup_singleton _,
      rfl,rfl,rfl,rfl⟩, ?_, ⟨_,_,solution⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, fun _ m => by cases m⟩
      · simpa [serve, single, inbox, first, Contextual.canonical, Selection.commit] using present
      · simp [serve, single, first, Contextual.canonical, Selection.commit]
      · simp [serve, single, first, Contextual.canonical, Selection.commit]
      · simpa [serve, single, inbox, first, Contextual.canonical, Selection.commit] using fresh
    · intro B v _
      apply (projection (inbox request W) (service request reply ks) (here request reply ks) []
        first (canonicalOpening S (vacant S) (vacant S)) v).2.mpr
      exact (census request reply ks W different _ _).mpr counts

/-- Admission on one copy does not imply admission of the pair. -/
theorem count_one_blocks (different : request ≠ reply) :
    (serve request reply {0} [1]).Admits (contextual S) (inbox request {0}) ∧
    ¬ (two request reply [1]).Admits (contextual S) (inbox request {0,1}) := by
  refine ⟨(serve_iff request reply [1] {0} different (by decide) (by decide)).mpr (by simp), ?_⟩
  intro both
  have singleOk := ((copies request).together_iff _ (here request reply [1]) []).mp both
  have eq := (serve_iff request reply [1] {0,1} different (by decide) (by decide)).mp
    singleOk 1 List.mem_cons_self
  exact (by decide : ({0,1} : Finset ℕ).card ≠ 1) eq

/-- The absence test sees neither concurrent write. Even maximal scheduling
admits the colliding pair. Counting two requests also permits that pair. -/
theorem simultaneous (different : request ≠ reply) (counts : ∀ n ∈ ks, n = 2) :
    (two request reply ks).AdmitsMaximal (contextual S) (inbox request {0,1}) ∧
    collision ((two request reply ks).result (contextual S) (inbox request {0,1})) reply := by
  have ok := (serve_iff request reply ks {0,1} different (by decide) (by decide)).mpr
    (fun n mem => (by decide : ({0,1} : Finset ℕ).card = 2).trans (counts n mem).symm)
  refine ⟨(copies request).maximal ok ?_ ?_, (copies request).collide ok List.mem_cons_self⟩
  · intro r hr
    rw [Program.mem_singleton.mp hr]
    exact List.cons_ne_nil _ _
  · intro o present
    simpa [first, second, inbox] using present

/-- With the very same rule, a single published reply precludes the next
step regardless of the number of requests left in the store. -/
theorem absent_blocks {s : State (Terms S) ℕ} {o : ℕ} (present : carries s o reply)
    (f : Firing ℕ (declarations S) ({service request reply ks} : Program (Terms S)) s.frame) :
    ¬ f.Admits (contextual S) s := by
  intro ad
  obtain ⟨B, u, solved⟩ := ad.2.2.1
  have test : Check.predicate .none (atom reply f.rule.locals) ∈ f.rule.body.checks := by
    rw [f.singleton_rule]
    exact List.mem_cons_self
  have no := (ad.2.2.2 B u solved).1 _ (List.mem_map_of_mem (f := Check.map
    ((contextual S).act f.opening)) test)
  apply no o present.1
  change (contextual S).act u ((contextual S).act f.opening (atom reply f.rule.locals)) =
    (contextual S).act u ((contextual S).act ((declarations S).weaken f.ext) (s.label o))
  simp only [present.2, rigid]

theorem serial_stops (different : request ≠ reply) :
    let s := inbox request {0,1}
    let firstStep := serve request reply {0,1} []
    let t := firstStep.result (contextual S) s
    firstStep.Admits (contextual S) s ∧ carries t 2 reply ∧ ¬ collision t reply ∧
      ∀ f : Firing ℕ (declarations S) ({service request reply []} : Program (Terms S)) t.frame,
        ¬ f.Admits (contextual S) t := by
  have ok := (serve_iff request reply [] {0,1} different (by decide) (by decide)).mpr (by simp)
  let t := (serve request reply {0,1} []).result (contextual S) (inbox request {0,1})
  have published : carries t 2 reply :=
    ⟨mem_fire.mpr (.inr (List.mem_toFinset.mpr List.mem_cons_self)), rigid _ reply⟩
  have only (i : ℕ) (shown : carries t i reply) : i = 2 := by
    by_contra neq
    have old := (serve request reply {0,1} []).result_label_other (X := contextual S) (s := inbox request {0,1})
      (o := i) (by simpa [serve,single,Contextual.canonical,first] using neq)
    have same := old.symm.trans shown.2
    change (contextual S).act (Contextual.weakenNames S (vacant S) (vacant S))
      (atom request (vacant S)) = atom reply t.frame at same
    rw [rigid] at same
    exact different ((atom_injective _) same)
  refine ⟨ok, published, ?_, absent_blocks request reply [] published⟩
  rintro ⟨i,j,ne,a,b⟩
  exact ne ((only i a).trans (only j b).symm)

/-- A single successful publication has no collision in isolation. Two
separately executed copies have one even with no shared live addresses. -/
theorem independent_example (different : request ≠ reply) :
    let s := inbox request {0,1}
    let M := machine ({service request reply []} : Program (Terms S)) ℕ
    ∃ run : M.Run s, run.word.length = 1 ∧ ¬ collision run.last reply ∧
      ∃ (π : Equiv.Perm ℕ) (other : M.Run (Equivalence.renameState π s)),
        other.word = run.word.map (move π) ∧ Disjoint (footprint run) (footprint other) ∧
        2 ≤ (exported run.last reply ∪ exported other.last reply).card := by
  let s := inbox request {0,1}
  let M := machine ({service request reply []} : Program (Terms S)) ℕ
  let f := serve request reply {0,1} []
  have ok := serial_stops request reply different
  have ad : M.Admits (s := s) (Bag.single f) :=
    ⟨List.cons_ne_nil _ _, (Bag.admits_single (contextual S) s (Member.ofFiring f)).mpr ok.1⟩
  let run : M.Run s := .cons _ ad (.nil _)
  have last : run.last = f.result (contextual S) s :=
    Bag.result_single (contextual S) s (Member.ofFiring f)
  have holds : carries run.last 2 reply := last.symm ▸ ok.2.1
  obtain ⟨π,other,word,_,away,many⟩ := independent_collision run holds
  exact ⟨run,rfl,last.symm ▸ ok.2.2.1,π,other,word,away,many⟩

/-- A genuine binder as the reply. The only other constructor is a
nullary request. -/
def messages : Signature where
  Srt := Unit
  Op _ := Bool
  arity b := if b then [([()], ())] else []

def call : Term messages [] () := .op false .nil
def identity : Term messages [] () := .op true (.cons (.var .zero) .nil)

theorem different_messages : call ≠ identity := by
  intro same
  cases same

theorem contrasting_schedules :
    let s := inbox call {0,1}
    let firstStep := serve call identity {0,1} []
    let both := two call identity []
    firstStep.Admits (contextual messages) s ∧
      ¬ collision (firstStep.result (contextual messages) s) identity ∧
      both.AdmitsMaximal (contextual messages) s ∧
      collision (both.result (contextual messages) s) identity := by
  have solo := serial_stops call identity different_messages
  exact ⟨solo.1,solo.2.2.1,simultaneous call identity [] different_messages (by simp)⟩

end Control

/-! ## When separation is guaranteed -/

section Tagged

open NamesOnTheStep

variable [DecidableEq O] {sort : S.Srt} {Tag N : Type}
  {D : Discipline (State (Terms S) O) (fun s => Bag O (declarations S) P s.frame) N}
  {s t : State (Terms S) O × Set N}

/-- Independent local ledgers suffice exactly when equal local numbers
cannot receive equal tags. The encoding can use arbitrary closed binding
terms. Even previously issued names that have since been consumed count. -/
theorem tagged_iff (fresh : IssuesFresh D)
    (a : (withLedger (machine P O) D).Run s) (b : (withLedger (machine P O) D).Run t)
    (code : Tag × N ↪ Term S [] sort) (A : Frame S) (i j : Tag) :
    ((issuedAlong a).map (fun n => atom (code (i,n)) A) ++
     (issuedAlong b).map (fun n => atom (code (j,n)) A)).Nodup ↔
      i ≠ j ∨ ∀ n ∈ issuedAlong a, n ∉ issuedAlong b := by
  have inj (tag : Tag) : Function.Injective (fun n => atom (code (tag,n)) A) :=
    fun _ _ e => (Prod.mk.inj (code.injective (atom_injective A e))).2
  rw [List.nodup_append, List.nodup_map_iff (inj i), List.nodup_map_iff (inj j)]
  constructor
  · intro h
    by_cases same : i = j
    · subst j
      exact .inr fun n ha hb => h.2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) rfl
    · exact .inl same
  · intro split
    refine ⟨(issuedAlong_nodup fresh a).1, (issuedAlong_nodup fresh b).1, ?_⟩
    intro x hx y hy eq
    obtain ⟨n,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨m,hb,rfl⟩ := List.mem_map.mp hy
    obtain ⟨tags, nums⟩ := Prod.mk.inj (code.injective (atom_injective A eq))
    exact split.elim (fun h => h tags) (fun h => h n ha (nums.symm ▸ hb))

end Tagged

#print axioms fresh_pair
#print axioms Copies.together_iff
#print axioms Copies.collide
#print axioms Copies.same_solution
#print axioms Copies.no_absence
#print axioms Copies.determined
#print axioms Copies.no_unique_closed_reply
#print axioms Copies.maximal
#print axioms maximal_extension
#print axioms Copies.maximal_collision
#print axioms copy_run
#print axioms independent_collision
#print axioms no_anonymous_schedule
#print axioms Control.count_one_blocks
#print axioms Control.simultaneous
#print axioms Control.serial_stops
#print axioms Control.independent_example
#print axioms Control.contrasting_schedules
#print axioms tagged_iff

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.ClosedHandleCollisions
