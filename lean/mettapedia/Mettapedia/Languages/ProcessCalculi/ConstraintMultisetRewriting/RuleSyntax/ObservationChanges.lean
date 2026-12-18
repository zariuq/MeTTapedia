module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CheckAccepts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RetainedEvidence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.InterpretedFrames

/-!
# Replaying a rule after the store and frame have changed

Follow the selected occurrences through an actual run. Reopen the same
site at the final frame with fresh outputs. Each solution of its new
information determines a corresponding reading of the old checks.
The changes in the sets of matching rows decide which checks survive.

The sets here contain local occurrence numbers, as in the step's
collect claims. Historical references also require continuity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Firing

open Interface (Frames)
open Interface.Step.Run (continuous continuous_iff)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe uO uT uH uE uOcc uSite

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} [DecidableEq O] {E : Extensions.{uO, uH, uE} Hom}
  {P : Program.{uO, uT, uSite} Tm} {s : State Tm O}

/-- A surviving label is carried along the run, including through
changes of frame. An endpoint membership alone would allow reuse. -/
theorem carried (r : (step X O E P).toStep.Run s) {needed : Finset O}
    (live : continuous needed r) {o : O} (cited : o ∈ needed) :
    o ∈ r.last.present ∧ r.last.label o = X.act r.toLast (s.label o) := by
  induction r with
  | nil t => exact ⟨live cited,(X.act_id _).symm⟩
  | @cons t g ok rest ih =>
    obtain ⟨start,keep⟩ := live
    obtain ⟨present,label⟩ := ih keep
    have old : o ∉ g.selection.made :=
      fun h => Finset.disjoint_left.mp (((step X O E P).toStep.prepares ok).2.1.fresh)
        (List.mem_toFinset.mpr h) (start cited)
    have stay : (g.result X t).label o = X.act (E.weaken g.ext) (t.label o) :=
      relabel_of_not_mem _ _ _ old
    refine ⟨present,label.trans ?_⟩
    let k : Hom (E.target g.ext) rest.last.frame := rest.toLast
    change X.act k ((g.result X t).label o) =
      X.act (X.comp k (X.comp (X.id (E.target g.ext)) (E.weaken g.ext))) (t.label o)
    rw [stay, X.act_comp, X.act_comp, X.act_id]

/-- Same rule occurrence, inputs and collect claims. The extension,
opening and made identities belong to the attempted firing. -/
def reopen {a b : Obj} (f : Firing O E P a) (ext : E.Ext b)
    (ω : Hom f.rule.locals (E.target ext)) (made : List O) : Firing O E P b :=
  ⟨f.rule, f.occurrence, ext, ω, ⟨f.selection.taken, f.selection.read, made⟩, f.seen⟩

def inputs {a : Obj} (f : Firing O E P a) : Finset O :=
  f.selection.taken.toFinset ∪ f.selection.read.toFinset

/-- Difference tests are applied pointwise at a solution. In particular
the occurrence witnessing an existential can depend on that solution. -/
structure Changes {T : Type*} (checks : List (Check T)) (collect : List T)
    (before after : T → Finset O) : Prop where
  any : ∀ p, Check.predicate .any p ∈ checks →
    (before p \ after p).card < (before p).card ∨ (after p \ before p).Nonempty
  none : ∀ p, Check.predicate .none p ∈ checks → after p \ before p = ∅
  count : ∀ p n, Check.count p n ∈ checks → (after p \ before p).card = (before p \ after p).card
  exactSet : ∀ p ∈ collect, before p \ after p = ∅ ∧ after p \ before p = ∅

private theorem lost_gained (before after : Finset O) :
    (after \ before).card + before.card = (before \ after).card + after.card :=
  (Finset.card_sdiff_add_card after before).trans (by rw [Finset.union_comm, Finset.card_sdiff_add_card])

private theorem any_iff (before after : Finset O) :
    after.Nonempty ↔ (before \ after).card < before.card ∨ (after \ before).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos]
  have balance := lost_gained before after
  have loss := Finset.card_le_card (Finset.sdiff_subset (s := before) (t := after))
  omega

private theorem same_iff (before after : Finset O) :
    before = after ↔ before \ after = ∅ ∧ after \ before = ∅ := by
  rw [Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => ⟨h.le,h.ge⟩, fun h => Finset.Subset.antisymm h.1 h.2⟩

private theorem pair_exists {A B : Type*} {ps : List A} {xs : List B}
    (length : ps.length = xs.length) {p : A} (inList : p ∈ ps) :
    ∃ x, (p, x) ∈ ps.zip xs := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem inList
  have within : i < (ps.zip xs).length := by simp [← length,hi]
  have z := List.getElem_mem within
  rw [List.getElem_zip] at z
  exact ⟨_,z⟩

omit [DecidableEq O] in
def Observes {a b : Obj} (X : Frames Tm Hom) (σ : Hom a b)
    (checks : List (Check (Tm a))) (collect : List (Tm a)) (seen : List (Finset O))
    (row : O → Tm a) (present : Finset O) : Prop :=
  (∀ c ∈ checks, checkHolds X σ row present c) ∧
  ∀ q ∈ collect.zip seen, matchesAt X σ row present q.1 = q.2

theorem changes_iff {a b : Obj} {σ : Hom a b}
    {checks : List (Check (Tm a))} {collect : List (Tm a)} {seen : List (Finset O)}
    {row : O → Tm a} {present : Finset O} (length : collect.length = seen.length)
    (old : Observes X σ checks collect seen row present) (next : O → Tm a) (now : Finset O) :
    Observes X σ checks collect seen next now ↔
      Changes checks collect (matchesAt X σ row present) (matchesAt X σ next now) := by
  let before := matchesAt X σ row present
  let after := matchesAt X σ next now
  constructor
  · intro new
    constructor
    · intro p h
      exact (any_iff ..).mp ((checkHolds_predicate_iff ..).mp (new.1 _ h))
    · intro p h
      have empty : after p = ∅ := (checkHolds_predicate_iff ..).mp (new.1 _ h)
      change after p \ before p = ∅
      simp [empty]
    · intro p n h
      have prev : (before p).card = n := old.1 _ h
      have curr : (after p).card = n := new.1 _ h
      have balance := lost_gained (before p) (after p)
      rw [curr,prev] at balance
      exact Nat.add_right_cancel balance
    · intro p h
      obtain ⟨xs,inZip⟩ := pair_exists length h
      exact (same_iff ..).mp ((old.2 (p,xs) inZip).trans (new.2 (p,xs) inZip).symm)
  · intro delta
    constructor
    · intro check h
      cases check with
      | equal a b => exact old.1 _ h
      | predicate q p =>
        apply (checkHolds_predicate_iff ..).mpr
        cases q with
        | any => exact (any_iff ..).mpr (delta.any p h)
        | none =>
          have empty : before p = ∅ := (checkHolds_predicate_iff ..).mp (old.1 _ h)
          have no : after p \ before p = ∅ := delta.none p h
          change after p = ∅
          simpa [empty] using no
      | count p n =>
        have prev : (before p).card = n := old.1 _ h
        have balance := lost_gained (before p) (after p)
        have eq : (after p \ before p).card = (before p \ after p).card := delta.count p n h
        change (after p).card = n
        omega
    · rintro ⟨p,xs⟩ pair
      have same := (same_iff ..).mpr (delta.exactSet p (List.of_mem_zip pair).1)
      exact same.symm.trans (old.2 _ pair)

section Transport

variable (f : Firing O E P s.frame) (r : (step X O E P).toStep.Run s)
    (ext : E.Ext r.last.frame) (ω : Hom f.rule.locals (E.target ext)) (made : List O)

/-- Read the initial labels in the frame used to retry the firing. -/
def previousRows (o : O) : Tm (E.target ext) :=
  X.act (E.weaken ext) (X.act r.toLast (s.label o))

private theorem earlier_solution (fresh : f.Fresh X s) (live : continuous f.inputs r)
    {b : Obj} {σ : Hom (E.target ext) b}
    (solved : X.Models σ ((f.reopen ext ω made).information X r.last)) :
    ∃ τ : Hom (E.target f.ext) b, X.Models τ (f.information X s) ∧
      (∀ o ∈ s.present, X.E (X.act τ (f.row X s o)) (X.act σ (previousRows r ext o))) ∧
      (∀ p ∈ f.rule.terms, X.E (X.act τ (X.act f.opening p)) (X.act σ (X.act ω p))) := by
  let g := X.comp σ (E.weaken ext)
  let v := f.reopen ext ω made
  have known : X.Models (X.comp g r.toLast) s.knowledge :=
    r.models_start g (v.knowledge_solved (s := r.last) solved)
  obtain ⟨τ,st,rule⟩ := fresh b (X.comp g r.toLast) (X.comp σ ω)
  have st' (t) (h : s.Mentions t) :
      X.E (X.act τ (X.act (E.weaken f.ext) t))
        (X.act σ (X.act (E.weaken ext) (X.act r.toLast t))) := by
    let link : Hom s.frame r.last.frame := r.toLast
    change X.E _ (X.act σ (X.act (E.weaken ext) (X.act link t)))
    rw [← X.act_comp σ (E.weaken ext), ← X.act_comp g link]
    exact st t h
  have rules (t) (h : t ∈ f.rule.terms) :
      X.E (X.act τ (X.act f.opening t)) (X.act σ (X.act ω t)) := by
    rw [← X.act_comp σ ω]
    exact rule t h
  have rows (o) (h : o ∈ s.present) :
      X.E (X.act τ (f.row X s o)) (X.act σ (previousRows r ext o)) :=
    st' _ (.inr (.inr ⟨o,h,rfl⟩))
  have agree (o) (h : o ∈ f.inputs) :
      X.E (X.act τ (f.row X s o)) (X.act σ (v.row X r.last o)) := by
    have same := (carried r live h).2
    change X.E _ (X.act σ (X.act (E.weaken ext) (r.last.label o)))
    rw [same]
    exact rows o (((continuous_iff ..).mp live).1 h)
  have eq := X.equivalence b
  refine ⟨τ,?_,rows,rules⟩
  intro e member
  simp only [information,List.mem_append] at member
  rcases member with ((base | take) | read) | tell
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp base
    have l := st p.1 (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))
    have m := st p.2 (.inr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)))
    exact eq.trans l (eq.trans (known p hp) (eq.symm m))
  · simp only [matching,opened,RuleInstance.map,← List.map_uncurry_zip_eq_zipWith,
      List.zip_map_left,List.map_map,List.mem_map] at take
    obtain ⟨⟨p,o⟩,inside,rfl⟩ := take
    have terms := List.of_mem_zip inside
    have pair : (X.act ω p, o) ∈ (v.opened X).take.zip v.selection.taken := by
      change _ ∈ (f.rule.body.take.map (X.act ω)).zip f.selection.taken
      rw [List.zip_map_left]
      exact List.mem_map.mpr ⟨(p,o),inside,rfl⟩
    exact eq.trans (rules p (by simp [Rule.terms,terms.1]))
      (eq.trans (v.take_solved (s := r.last) solved pair)
        (eq.symm (agree o (Finset.mem_union.mpr (.inl (List.mem_toFinset.mpr terms.2))))))
  · simp only [matching,opened,RuleInstance.map,← List.map_uncurry_zip_eq_zipWith,
      List.zip_map_left,List.map_map,List.mem_map] at read
    obtain ⟨⟨p,o⟩,inside,rfl⟩ := read
    have terms := List.of_mem_zip inside
    have pair : (X.act ω p, o) ∈ (v.opened X).read.zip v.selection.read := by
      change _ ∈ (f.rule.body.read.map (X.act ω)).zip f.selection.read
      rw [List.zip_map_left]
      exact List.mem_map.mpr ⟨(p,o),inside,rfl⟩
    exact eq.trans (rules p (by simp [Rule.terms,terms.1]))
      (eq.trans (v.read_solved (s := r.last) solved pair)
        (eq.symm (agree o (Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr terms.2))))))
  · simp only [opened,RuleInstance.map,List.mem_map] at tell
    obtain ⟨p,inside,rfl⟩ := tell
    have p1 : p.1 ∈ f.rule.terms := by simp [Rule.terms,List.mem_map.mpr ⟨p,inside,rfl⟩]
    have p2 : p.2 ∈ f.rule.terms := by simp [Rule.terms,List.mem_map.mpr ⟨p,inside,rfl⟩]
    have solved' := v.tell_solved (s := r.last) solved
      (show (X.act ω p.1, X.act ω p.2) ∈ (v.opened X).tell from List.mem_map.mpr ⟨p,inside,rfl⟩)
    exact eq.trans (rules _ p1) (eq.trans solved' (eq.symm (rules _ p2)))

omit [DecidableEq O] in
/-- Transfer a single reading when the old labels and the rule
parameters agree at the two solutions. No assumption on how these
solutions were found is needed. -/
theorem observes_of_agreement {a b : Obj} {τ : Hom (E.target f.ext) b} {σ : Hom a b}
    (opening : Hom f.rule.locals a) (labels : O → Tm a)
    (holds : f.Holds X s τ)
    (rows : ∀ o ∈ s.present, X.E (X.act τ (f.row X s o)) (X.act σ (labels o)))
    (patterns : ∀ p ∈ f.rule.terms, X.E (X.act τ (X.act f.opening p)) (X.act σ (X.act opening p))) :
    Observes X σ (f.rule.body.checks.map (Check.map (X.act opening)))
      (f.rule.collect.map (X.act opening)) f.seen labels s.present := by
  obtain ⟨checks,collects⟩ := holds
  have eq := X.equivalence b
  have sets (p) (hp : p ∈ f.rule.terms) :
      matchesAt X τ (f.row X s) s.present (X.act f.opening p) =
      matchesAt X σ labels s.present (X.act opening p) := by
    ext o
    rw [mem_matchesAt,mem_matchesAt]
    refine and_congr_right fun h => ?_
    exact ⟨fun matched => eq.trans (eq.symm (patterns p hp)) (eq.trans matched (rows o h)),
      fun matched => eq.trans (patterns p hp) (eq.trans matched (eq.symm (rows o h)))⟩
  constructor
  · intro c member
    change c ∈ f.rule.body.checks.map (Check.map (X.act opening)) at member
    obtain ⟨c,inside,rfl⟩ := List.mem_map.mp member
    have old := checks _ (List.mem_map.mpr ⟨c,inside,rfl⟩)
    have part : ∀ t ∈ checkTerms c, t ∈ f.rule.terms := by
      intro t ht
      have m : t ∈ f.rule.body.checks.flatMap checkTerms := List.mem_flatMap.mpr ⟨c,inside,ht⟩
      simp only [Rule.terms,List.mem_append]
      exact .inl (.inl (.inr m))
    cases c with
    | equal a b =>
      exact eq.trans (eq.symm (patterns a (part a (by simp [checkTerms]))))
        (eq.trans old (patterns b (part b (by simp [checkTerms]))))
    | predicate q p =>
      apply (checkHolds_predicate_iff X σ _ _ q (X.act opening p)).mpr
      rw [← sets p (part p (by simp [checkTerms]))]
      exact (checkHolds_predicate_iff ..).mp old
    | count p n =>
      change (matchesAt X σ labels s.present (X.act opening p)).card = n
      rw [← sets p (part p (by simp [checkTerms]))]
      exact old
  · intro q member
    change q ∈ (f.rule.collect.map (X.act opening)).zip f.seen at member
    rw [List.zip_map_left] at member
    obtain ⟨⟨p,xs⟩,inside,rfl⟩ := List.mem_map.mp member
    have inTerms : p ∈ f.rule.terms := List.mem_append_right _ (List.of_mem_zip inside).1
    change matchesAt X σ labels s.present (X.act opening p) = xs
    rw [← sets _ inTerms]
    apply collects (X.act f.opening p,xs)
    rw [collectOpened,List.zip_map_left]
    exact List.mem_map.mpr ⟨(p,xs),inside,rfl⟩

private theorem earlier_observations (admitted : f.Admits X s) (live : continuous f.inputs r)
    {b : Obj} {σ : Hom (E.target ext) b}
    (solved : X.Models σ ((f.reopen ext ω made).information X r.last)) :
    Observes X σ ((f.reopen ext ω made).opened X).checks
      ((f.reopen ext ω made).collectOpened X) f.seen (previousRows r ext) s.present := by
  obtain ⟨τ,solution,rows,patterns⟩ := earlier_solution f r ext ω made admitted.1.1 live solved
  exact observes_of_agreement f ω (previousRows r ext) (admitted.2.2.2 b τ solution) rows patterns

/-- Re-admission across an actual run, with arbitrary changes of
frame. The original takes and reads survive continuously. The opening
and output numbers are fresh at the new state. Ordinary equalities
then transport. The exact remaining tests are joint consistency and
the indicated changes to query results in each new solution. -/
theorem retry_iff (admitted : f.Admits X s) (live : continuous f.inputs r)
    (fresh : (f.reopen ext ω made).Fresh X r.last)
    (distinct : made.Nodup) (size : made.length = f.selection.made.length)
    (new : Disjoint made.toFinset r.last.present) :
    let v := f.reopen ext ω made
    (step X O E P).Admits (s := r.last) v ↔ X.Solvable (v.information X r.last) ∧
      X.Entails (v.information X r.last) (fun _ σ =>
        Changes (v.opened X).checks (v.collectOpened X)
          (matchesAt X σ (previousRows r ext) s.present)
          (matchesAt X σ (v.row X r.last) r.last.present)) := by
  intro v
  obtain ⟨_,nd,_,take,read,produce,collect⟩ := admitted.1
  have shapes : v.Shapes X r.last :=
    ⟨fresh,nd,distinct,take,read,produce.trans size.symm,collect⟩
  have enabled : Enabled (fun _ : O => ()) r.last.present (v.selection.commit (T := Unit)) :=
    ⟨fun _ h => (carried r live (Finset.mem_union.mpr (.inl h))).1,
      fun _ h => (carried r live (Finset.mem_union.mpr (.inr h))).1,
      admitted.2.1.apart,new,fun _ h => nomatch h⟩
  have length : (v.collectOpened X).length = f.seen.length := (List.length_map ..).trans collect
  change v.Admits X r.last ↔ _
  rw [Admits, and_iff_right shapes, and_iff_right enabled]
  refine and_congr_right fun _ => ?_
  unfold Frames.Entails
  refine forall_congr' fun b => forall_congr' fun σ => forall_congr' fun solved => ?_
  exact changes_iff length (earlier_observations f r ext ω made admitted live solved)
    (v.row X r.last) r.last.present

#print axioms carried
#print axioms retry_iff

end Transport

/-- All checks and collects, even when they inspect the store, respect
a change of fresh opening and made identities at a fixed state. -/
theorem reopen_admitted (f : Firing O E P s.frame) (admitted : f.Admits X s)
    (ext : E.Ext s.frame) (ω : Hom f.rule.locals (E.target ext)) (made : List O)
    (fresh : (f.reopen ext ω made).Fresh X s) (distinct : made.Nodup)
    (size : made.length = f.selection.made.length) (new : Disjoint made.toFinset s.present) :
    (f.reopen ext ω made).Admits X s := by
  let stay : (step X O E P).toStep.Run s := .nil s
  have live : continuous f.inputs stay :=
    Finset.union_subset admitted.2.1.taken_subset admitted.2.1.kept_subset
  refine (retry_iff f stay ext ω made admitted live fresh distinct size new).mpr ⟨?_,?_⟩
  · obtain ⟨b,τ,solved⟩ := admitted.2.2.1
    obtain ⟨σ,ok,_⟩ := earlier_solution (f.reopen ext ω made) stay f.ext f.opening f.selection.made
      fresh live (σ := τ) solved
    exact ⟨b,σ,ok⟩
  · intro b σ solved
    have same : previousRows stay ext = (f.reopen ext ω made).row X s := by
      funext o
      change X.act (E.weaken ext) (X.act (X.id s.frame) (s.label o)) =
        X.act (E.weaken ext) (s.label o)
      rw [X.act_id]
    have observations := earlier_observations f stay ext ω made admitted live solved
    have length : ((f.reopen ext ω made).collectOpened X).length = f.seen.length :=
      (List.length_map ..).trans admitted.1.2.2.2.2.2.2
    exact (changes_iff length observations ((f.reopen ext ω made).row X s) s.present).mp (by
      rw [same] at observations
      exact observations)

open Interface.Bridges.Kernel.InterpretedFrames (frames extensions canonical_fresh Terms)

/-- Interpreted terms have a fresh opening at every new frame.
With infinitely many occurrence identifiers, choose the outputs too. -/
theorem interpreted_retry {Value : Type*} [Infinite O]
    {program : Program (Terms Value)} {start : State (Terms Value) O}
    (f : Firing O extensions program start.frame)
    (r : (step (frames Value) O extensions program).toStep.Run start)
    (admitted : f.Admits (frames Value) start) (live : continuous f.inputs r) :
    ∃ made : List O, made.Nodup ∧ made.length = f.selection.made.length ∧
      Disjoint made.toFinset r.last.present ∧
      let v := f.reopen (b := r.last.frame) f.rule.locals Prod.snd made
      v.Admits (frames Value) r.last ↔
        (frames Value).Solvable (v.information (frames Value) r.last) ∧
        (frames Value).Entails (v.information (frames Value) r.last) (fun _ σ =>
          Changes (v.opened (frames Value)).checks (v.collectOpened (frames Value))
            (matchesAt (frames Value) σ (previousRows r f.rule.locals) start.present)
            (matchesAt (frames Value) σ (v.row (frames Value) r.last) r.last.present)) := by
  obtain ⟨set,avoid,size⟩ := (Set.Finite.infinite_compl r.last.present.finite_toSet).exists_subset_card_eq
    f.selection.made.length
  have fresh : Disjoint set.toList.toFinset r.last.present := by
    rw [Finset.toList_toFinset]
    exact Finset.disjoint_left.mpr fun _ h => avoid h
  have length : set.toList.length = f.selection.made.length := by rw [Finset.length_toList,size]
  refine ⟨_, Finset.nodup_toList set,length,fresh,?_⟩
  exact retry_iff f r f.rule.locals Prod.snd set.toList admitted live
    (canonical_fresh r.last f.rule f.occurrence f.selection) (Finset.nodup_toList set) length fresh

#print axioms reopen_admitted
#print axioms interpreted_retry

namespace Exchange

open Interface.Bridges.Kernel.InterpretedFrames (Frame ground)

abbrev Term := Terms.{0,0} Bool
abbrev action := frames.{0,0} Bool

def locals : Frame.{0} := ⟨Bool,⟨false⟩⟩
def yes : Term locals := fun _ => true
def no : Term locals := fun _ => false

/-- One step replaces a matching row by another with the same label. -/
def replace : Rule Term := ⟨locals,⟨[yes],[],[],[],[yes]⟩,[]⟩

/-- Ask for a positive and a negative fact, an exact count, and
optionally the exact set of occurrences. -/
def query (exact : Bool) : Rule Term :=
  ⟨locals,⟨[],[],[],[.predicate .any yes, .predicate .none no,.count yes 1],[]⟩,
    if exact then [yes] else []⟩

def sites : Program.{1,0,0} Term := ⟨Option Bool,fun i => (i.map query).getD replace⟩

def world : State Term ℕ := ⟨ground,[],{0},fun _ _ => true⟩

def edit : Firing ℕ extensions sites world.frame :=
  ⟨replace,⟨none,rfl⟩,locals,Prod.snd,⟨[0],[],[1]⟩,[]⟩

def look (exact : Bool) : Firing ℕ extensions sites world.frame :=
  ⟨query exact,⟨some exact,rfl⟩,locals,Prod.snd,⟨[],[],[]⟩,if exact then [{0}] else []⟩

theorem edit_admitted : edit.Admits action world := by
  refine ⟨⟨?_,by decide,by decide,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro later g h
    exact ⟨fun env => (g env,h env),fun _ _ => rfl,fun _ _ => rfl⟩
  · refine ⟨?_,?_,?_,?_,fun _ h => nomatch h⟩ <;> decide
  · refine ⟨_, action.id _, ?_⟩
    intro e mem
    change e ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  · exact fun _ _ _ => ⟨fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩

def run : (step action ℕ extensions sites).toStep.Run world :=
  .cons edit edit_admitted (.nil _)

private theorem before (b : Frame.{0})
    (σ : Interface.Bridges.Kernel.InterpretedFrames.Hom (extensions.target (look true).ext) b) :
    matchesAt action σ ((look true).row action world) world.present (action.act (look true).opening yes) = {0} := by
  ext i
  rw [mem_matchesAt]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

theorem look_admitted (e : Bool) : (look e).Admits action world := by
  refine ⟨⟨?_,List.nodup_nil,List.nodup_nil,rfl,rfl,rfl,?_⟩,?_,?_,?_⟩
  · intro later g h
    exact ⟨fun env => (g env,h env),fun _ _ => rfl,fun _ _ => rfl⟩
  · cases e <;> rfl
  · refine ⟨?_,?_,?_,?_,fun _ h => nomatch h⟩ <;> simp [Selection.commit,look]
  · exact ⟨_,action.id _,fun _ h => nomatch h⟩
  · intro b σ _
    constructor
    · intro c h
      change c ∈ [Check.predicate .any (action.act (look e).opening yes),
        Check.predicate .none (action.act (look e).opening no),Check.count (action.act (look e).opening yes) 1] at h
      rw [List.mem_cons,List.mem_cons,List.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨0,Finset.mem_singleton_self 0,rfl⟩
      · intro i _ same
        obtain ⟨a⟩ := b.nonempty
        exact Bool.false_ne_true (congrFun same a)
      · have m := before b σ
        exact (congrArg Finset.card m).trans (Finset.card_singleton _)
    · intro q h
      cases e with
      | false => exact absurd h List.not_mem_nil
      | true =>
        obtain rfl := List.mem_singleton.mp h
        exact before b σ

def retry (e : Bool) : Firing ℕ extensions sites run.last.frame :=
  (look e).reopen locals Prod.snd []

abbrev Point := extensions.target (retry false).ext
abbrev test : Term Point := fun _ => true
abbrev other : Term Point := fun _ => false
abbrev Reading (b : Frame.{0}) := Interface.Bridges.Kernel.InterpretedFrames.Hom Point b

private theorem pointwise (e : Bool) :
    (retry e).Admits action run.last ↔
      ∀ (b : Frame.{0}) (σ : Reading b),
        Changes [.predicate .any test,.predicate .none other,.count test 1] (if e then [test] else [])
          (matchesAt action σ (previousRows run locals) world.present)
          (matchesAt action σ ((retry false).row action run.last) run.last.present) := by
  have fresh : (retry e).Fresh action run.last := by
    intro b g h
    exact ⟨fun env => (g env,h env),fun _ _ => rfl,fun _ _ => rfl⟩
  have live : continuous (look e).inputs run :=
    (continuous_iff ..).mpr (by simp [inputs, look])
  have all (b : Frame.{0}) (σ : Reading b) : action.Models σ ((retry e).information action run.last) := by
    intro p member
    change p ∈ [_] at member
    obtain rfl := List.mem_singleton.mp member
    rfl
  have eq := retry_iff (look e) run locals Prod.snd [] (look_admitted e) live fresh
    List.nodup_nil rfl (by simp)
  constructor
  · intro ok b σ
    have result := (eq.mp ok).2 b σ (all b σ)
    cases e <;> exact result
  · intro stable
    refine eq.mpr ⟨⟨Point,action.id Point,all _ _⟩,?_⟩
    intro b σ _
    cases e <;> exact stable b σ

private theorem changes (b : Frame.{0}) (σ : Reading b) :
    matchesAt action σ (previousRows run locals) world.present test = {0} ∧
    matchesAt action σ ((retry false).row action run.last) run.last.present test = {1} ∧
    matchesAt action σ ((retry false).row action run.last) run.last.present other = ∅ := by
  have now : run.last.present = {1} := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · ext i
    exact (mem_matchesAt action σ (previousRows run locals) world.present test i).trans
      ⟨And.left,fun h => ⟨h,rfl⟩⟩
  · ext i
    rw [mem_matchesAt,now,Finset.mem_singleton]
    exact ⟨And.left,fun h => by subst i; exact ⟨rfl,rfl⟩⟩
  · ext i
    rw [mem_matchesAt,now,Finset.mem_singleton]
    obtain ⟨a⟩ := b.nonempty
    constructor
    · rintro ⟨rfl,h⟩
      exact (Bool.false_ne_true (congrFun h a)).elim
    · exact fun h => absurd h (Finset.notMem_empty _)

/-- The replacement changes which row matches. Existence, absence
of a different value and exact count all survive the frame change. -/
theorem count_survives : (retry false).Admits action run.last := by
  apply (pointwise false).mpr
  intro b σ
  obtain ⟨old,now,empty⟩ := changes b σ
  constructor
  · intro p h
    simp at h
    subst p
    rw [old,now]
    decide
  · intro p h
    simp at h
    subst p
    simp [empty]
  · intro p n h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rw [old,now]
    decide
  · simp

/-- Keeping exactly the original collect claim fails on the same edit. -/
theorem collect_fails : ¬ (retry true).Admits action run.last := by
  intro ok
  have held := (pointwise true).mp ok Point (action.id Point)
  have noLoss := (held.exactSet test (by simp)).1
  obtain ⟨old,now,_⟩ := changes Point (action.id Point)
  rw [old, now] at noLoss
  exact (by decide : ({0} : Finset ℕ) \ {1} ≠ ∅) noLoss

#print axioms count_survives
#print axioms collect_fails

end Exchange

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Firing
