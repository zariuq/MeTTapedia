module

public import Mettapedia.Machines.ConstraintPropagation
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.List.Sort

/-!
# A law is where its propagator rests

Knowledge about some unknowns only grows: fewer possible values, a binding, one more answer
in a table. A world fixes every unknown, and `point w` is the knowledge that says so. What is
known leaves those worlds open whose points lie above it.

A propagator is monotone and only adds knowledge. It belongs to a law if it rests at the
solutions and at no other world. These are two halves (`rests_eq_iff`), and both speak about
complete knowledge only. It loses no solution exactly when it rests at every solution
(`keeps_iff`). It lets nothing wrong pass when it rests nowhere else, and then it finds the
contradiction at every wrong world (`refuses_iff`). The second half does not follow from the
first: a propagator that does nothing keeps every law and refuses nothing (`idle_keeps_only`).

* **Answers** (`answers`). Operators that lose no solution can run in any order, again and again,
  and stop at any time. The solutions stay the same. This needs no monotonicity, so an endless
  chase may be cut and an expensive operator left out.
* **Results** (`agenda_result`). For monotone operators also the knowledge at the end is one and
  the same. Without monotonicity it is not (`two_results`). A contradiction that one order finds
  is found by every order that goes on to the end (`contradiction_stays`).
* **The strongest propagator** (`common`, `le_common_iff`). It is what all open solutions have
  in common. For sets of values this is domain consistency (`domain_consistency`). For sets of
  worlds it decides the law at once (`exact_worlds`). Only the kind of knowledge differs.
* **Search** (`explores_exact`, `explores_unique`). A search that adds knowledge at any place and
  divides the open worlds lists every solution once. If the branches follow an order of the
  worlds, the list of solutions is the same whatever is propagated in between. What is known at
  a place inside the search is not the same (`same_list_other_knowledge`). If every propagator
  has both halves, it is enough that all of them rest at each world that is listed
  (`checked_search`).
* **Waking** (`Listens`, `serve_settled`). An operator has to run again only if something changed
  that it looks at.
* **Going back** (`kept`, `reason`). A consequence of older knowledge stays one in every branch
  that starts from it.
* **Leaving** (`entailed`, `entailed_rests`). A law that holds in all open worlds has nothing
  more to say, now and in every later branch.

Combining knowledge has to be idempotent. A sum of evidence is not knowledge in this sense: see
`IdempotentFeedback.addition_counts_again`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.RestingPoints

section Laws

variable {W S I : Type*} [PartialOrder S] (point : W → S)

/-- The worlds that are still possible. If there is none, the knowledge is contradictory. -/
def Open (s : S) : Set W := {w | s ≤ point w}

theorem open_antitone : Antitone (Open point) := fun _ _ more _ possible => more.trans possible

/-- Different worlds are different knowledge, and none of them says more than another. -/
def Apart : Prop := ∀ v w, point v ≤ point w → v = w

variable {point} in
theorem Apart.open_point (apart : Apart point) (w : W) : Open point (point w) = {w} :=
  Set.Subset.antisymm (fun v above => (apart w v above).symm) (by rintro _ rfl; exact le_rfl)

/-- `f` loses no solution of the law. -/
def Keeps (law : Set W) (f : S → S) : Prop := ∀ s, Open point s ∩ law ⊆ Open point (f s)

/-- The worlds in which `f` has nothing to add. -/
def rests (f : S → S) : Set W := {w | f (point w) = point w}

/-- `f` lets nothing wrong pass: it rests at solutions only. -/
def Refuses (law : Set W) (f : S → S) : Prop := rests point f ⊆ law

/-- Only complete knowledge has to be tested. -/
theorem keeps_iff (p : Propagator S) (law : Set W) :
    Keeps point law p.apply ↔ law ⊆ rests point p.apply := by
  constructor
  · intro keeps w solution
    exact le_antisymm (keeps (point w) ⟨le_rfl, solution⟩) (p.le_apply _)
  · rintro quiet s w ⟨possible, solution⟩
    exact (p.monotone_apply possible).trans_eq (quiet solution)

/-- Refusing is finding the contradiction: if a wrong world is all that is known, no world is
left. -/
theorem refuses_iff (apart : Apart point) (p : Propagator S) (law : Set W) :
    Refuses point law p.apply ↔ ∀ w ∉ law, Open point (p.apply (point w)) = ∅ := by
  constructor
  · refine fun refuses w wrong => Set.eq_empty_of_forall_notMem fun v above => wrong (refuses ?_)
    obtain rfl := apart w v ((p.le_apply _).trans above)
    exact le_antisymm above (p.le_apply _)
  · intro objects w quiet
    by_contra wrong
    have none := objects w wrong
    rw [show p.apply (point w) = point w from quiet, apart.open_point] at none
    exact Set.singleton_ne_empty w none

/-- Both halves: the law is where the propagator rests. -/
theorem rests_eq_iff (p : Propagator S) (law : Set W) :
    rests point p.apply = law ↔ Keeps point law p.apply ∧ Refuses point law p.apply := by
  rw [keeps_iff, Set.Subset.antisymm_iff, and_comm]
  rfl

theorem keeps_own (p : Propagator S) : Keeps point (rests point p.apply) p.apply :=
  (keeps_iff point p _).mpr (Set.Subset.refl _)

/-- Several propagators that have both halves all rest exactly at the solutions of all laws. -/
theorem all_rest_iff {ps : I → Propagator S} {laws : I → Set W}
    (own : ∀ i, rests point (ps i).apply = laws i) (w : W) :
    Quiescent ps (point w) ↔ w ∈ ⋂ i, laws i := by
  simp only [← own, Set.mem_iInter]
  rfl

/-- Any order, any repetition, any end. The operators need not be monotone. -/
theorem answers (fs : I → S → S) (grows : ∀ i s, s ≤ fs i s) {law : Set W}
    (keeps : ∀ i, Keeps point law (fs i)) (visits : List I) (s : S) :
    Open point (visits.foldl (fun t i => fs i t) s) ∩ law = Open point s ∩ law := by
  induction visits generalizing s with
  | nil => rfl
  | cons i visits ih =>
    rw [List.foldl_cons, ih]
    apply Set.Subset.antisymm
    · exact fun w h => ⟨open_antitone point (grows i s) h.1, h.2⟩
    · exact fun w h => ⟨keeps i s h, h.2⟩

/-- Once a contradiction is found, all resting knowledge is contradictory. So a run may stop
there, and whether it fails does not depend on the order. -/
theorem contradiction_stays (ps : I → Propagator S) (visits : List I) {s t : S}
    (contradictory : Open point (run ps visits s) = ∅) (later : s ≤ t) (quiet : Quiescent ps t) :
    Open point t = ∅ :=
  Set.eq_empty_of_subset (open_antitone point (run_le_fixed ps visits later quiet)) contradictory

/-- What follows from older knowledge and older laws follows in every branch that starts there,
also under more laws. What a branch has found by itself does not (`not_kept`). -/
theorem kept {law more : Set W} {old s k : S} (later : old ≤ s) (stronger : more ⊆ law)
    (follows : Open point old ∩ law ⊆ Open point k) : Open point s ∩ more ⊆ Open point k :=
  fun _ h => follows ⟨open_antitone point later h.1, stronger h.2⟩

/-- A smaller part of the knowledge that gives `k` is a reason for `k`. -/
theorem reason (p : Propagator S) {part s k : S} (contained : part ≤ s)
    (gives : k ≤ p.apply part) : k ≤ p.apply s := gives.trans (p.monotone_apply contained)

/-- A law that holds in every open world can leave, here and in all later branches. -/
theorem entailed {law others : Set W} {s t : S} (holds : Open point s ⊆ law) (later : s ≤ t) :
    Open point t ∩ (law ∩ others) = Open point t ∩ others := by
  apply Set.Subset.antisymm
  · exact fun _ h => ⟨h.1, h.2.2⟩
  · exact fun _ h => ⟨h.1, holds (open_antitone point later h.1), h.2⟩

/-- The knowledge says all that its open worlds have in common. Sets of values are tight if none
of them is empty (`tight_domains`). -/
def Tight (s : S) : Prop := ∀ t, Open point s ⊆ Open point t → t ≤ s

/-- A propagator whose law holds in every open world rests from now on. So the knowledge at the
end is the same with it and without it. -/
theorem entailed_rests {law : Set W} (p : Propagator S) (keeps : Keeps point law p.apply)
    {s t : S} (holds : Open point s ⊆ law) (later : s ≤ t) (tight : Tight point t) :
    p.apply t = t :=
  le_antisymm (tight _ fun _ possible =>
    keeps t ⟨possible, holds (open_antitone point later possible)⟩) (p.le_apply t)

end Laws

/-- Tells a fixed piece of knowledge, for example a domain, or that two unknowns are the same. -/
def tell {S : Type*} [SemilatticeSup S] (k : S) : Propagator S :=
  ⟨(· ⊔ k), fun _ _ more => sup_le_sup_right more k, fun _ => le_sup_left⟩

/-- Its law holds in the worlds that `k` leaves open. -/
theorem tell_rests {W S : Type*} [SemilatticeSup S] (point : W → S) (k : S) :
    rests point (tell k).apply = Open point k := Set.ext fun _ => sup_eq_left

section Strongest

variable {W S : Type*} [CompleteLattice S] (point : W → S)

/-- What all solutions have in common that are still open. -/
def common (law : Set W) : Propagator S where
  apply s := sInf (point '' (Open point s ∩ law))
  monotone_apply _ _ more :=
    sInf_le_sInf (Set.image_mono (Set.inter_subset_inter_left _ (open_antitone point more)))
  le_apply _ := le_sInf (by rintro _ ⟨w, ⟨possible, _⟩, rfl⟩; exact possible)

/-- It says `t` exactly when `t` leaves all solutions open. -/
theorem le_common_iff {law : Set W} {s t : S} :
    t ≤ (common point law).apply s ↔ Open point s ∩ law ⊆ Open point t :=
  le_sInf_iff.trans Set.forall_mem_image

theorem common_keeps (law : Set W) : Keeps point law (common point law).apply :=
  fun _ => (le_common_iff point).mp le_rfl

/-- No operator that keeps the solutions can add more. -/
theorem common_strongest {law : Set W} {f : S → S} (keeps : Keeps point law f) (s : S) :
    f s ≤ (common point law).apply s := (le_common_iff point).mpr (keeps s)

/-- Once is enough. -/
theorem common_idempotent (law : Set W) (s : S) :
    (common point law).apply ((common point law).apply s) = (common point law).apply s :=
  le_antisymm ((le_common_iff point).mpr fun _ h =>
    common_keeps point law _ ⟨common_keeps point law s h, h.2⟩) ((common point law).le_apply _)

/-- More laws, more knowledge. The strongest propagator for two laws together says at least what
the two say one after the other, and it can say more (`DomainProjection.fixed_without_world`). -/
theorem common_antitone {law more : Set W} (contained : more ⊆ law) (s : S) :
    (common point law).apply s ≤ (common point more).apply s :=
  common_strongest point (fun t _ h => common_keeps point law t ⟨h.1, contained h.2⟩) s

theorem common_tight (law : Set W) (s : S) : Tight point ((common point law).apply s) :=
  fun _ above => (le_common_iff point).mpr fun _ h => above (common_keeps point law s h)

/-- If no solution is open, it finds the contradiction. -/
theorem common_eq_top {law : Set W} {s : S} (none : Open point s ∩ law = ∅) :
    (common point law).apply s = ⊤ := top_le_iff.mp ((le_common_iff point).mpr (by simp [none]))

/-- If different worlds are different knowledge, the strongest propagator rests at the solutions
and at no other world. The top is contradictory knowledge. No world may be the top: a law about
no unknown at all cannot be refused by knowledge about unknowns (`without_unknowns`). -/
theorem common_rests (apart : Apart point) (consistent : ∀ w, point w ≠ ⊤) (law : Set W) :
    rests point (common point law).apply = law := by
  refine (rests_eq_iff point _ law).mpr ⟨common_keeps point law, fun w quiet => ?_⟩
  by_contra wrong
  refine consistent w ((show (common point law).apply (point w) = point w from quiet).symm.trans
    (common_eq_top point ?_))
  rw [apart.open_point, Set.singleton_inter_eq_empty]
  exact wrong

/-- Knowledge that is a set of worlds: the law is decided at once. -/
theorem exact_worlds (law s : Set W) :
    OrderDual.ofDual ((common (S := (Set W)ᵒᵈ) (fun w => OrderDual.toDual {w}) law).apply
      (OrderDual.toDual s)) = s ∩ law := by
  ext w
  simp [common, Open]

end Strongest

section Domains

variable {Q : Type*} {V : Q → Type*}

/-- A set of possible values for each unknown. Fewer values are more knowledge. -/
abbrev Domains (V : Q → Type*) := (∀ q, Set (V q))ᵒᵈ

/-- One value is left for each unknown. -/
def single (w : ∀ q, V q) : Domains V := OrderDual.toDual fun q => {w q}

theorem mem_open {D : Domains V} {w : ∀ q, V q} : w ∈ Open single D ↔ ∀ q, w q ∈ D.ofDual q :=
  forall_congr' fun _ => Set.singleton_subset_iff

theorem single_apart : Apart (single (V := V)) :=
  fun _ _ below => funext fun q => (Set.singleton_subset_singleton.mp (below q)).symm

theorem single_consistent [Nonempty Q] (w : ∀ q, V q) : single w ≠ ⊤ := fun same =>
  Set.singleton_ne_empty (w (Classical.arbitrary Q)) (congrFun same (Classical.arbitrary Q))

/-- Domain consistency: a value stays exactly when it occurs in an open solution. -/
theorem domain_consistency (law : Set (∀ q, V q)) (D : Domains V) (q : Q) (v : V q) :
    v ∈ ((common single law).apply D).ofDual q ↔ ∃ w ∈ law, (∀ i, w i ∈ D.ofDual i) ∧ w q = v := by
  constructor
  · intro stays
    have below : OrderDual.toDual (fun q => {v | ∃ w ∈ law, (∀ i, w i ∈ D.ofDual i) ∧ w q = v}) ≤
        (common single law).apply D := (le_common_iff single).mpr fun w h =>
      mem_open.mpr fun q => ⟨w, h.2, mem_open.mp h.1, rfl⟩
    exact below q stays
  · rintro ⟨w, solution, fits, rfl⟩
    exact mem_open.mp (common_keeps single law D ⟨mem_open.mpr fits, solution⟩) q

/-- If there is an unknown at all, the strongest propagator has both halves. -/
theorem domains_rests [Nonempty Q] (law : Set (∀ q, V q)) :
    rests single (common single law).apply = law :=
  common_rests single single_apart single_consistent law

/-- Sets of values are contradictory exactly when one of them is empty. -/
theorem open_eq_empty_iff {D : Domains V} : Open single D = ∅ ↔ ∃ q, D.ofDual q = ∅ := by
  constructor
  · intro none
    by_contra! full
    choose w fits using full
    exact Set.notMem_empty w (none ▸ mem_open.mpr fits)
  · rintro ⟨q, empty⟩
    exact Set.eq_empty_of_forall_notMem fun w possible =>
      Set.notMem_empty (w q) (empty ▸ mem_open.mp possible q)

theorem tight_domains {D : Domains V} (full : ∀ q, (D.ofDual q).Nonempty) : Tight single D := by
  classical
  intro E above q v here
  choose w fits using full
  have possible : Function.update w q v ∈ Open single D := mem_open.mpr fun i => by
    by_cases same : i = q
    · subst same
      rwa [Function.update_self]
    · rw [Function.update_of_ne same]
      exact fits i
  have stays := mem_open.mp (above possible) q
  rwa [Function.update_self] at stays

end Domains

section Search

variable {W S : Type*} [PartialOrder S] (point : W → S) (law : Set W) (before : W → W → Prop)

/-- A search from the knowledge `s` lists `ws`. At any place it may add knowledge that loses no
solution, or divide the open worlds in two, the solutions of the first branch before those of the
second. -/
inductive Explores : S → List W → Prop where
  | none {s : S} (empty : Open point s ∩ law = ∅) : Explores s []
  | found {s : S} {w : W} (solution : w ∈ law) (only : Open point s = {w}) : Explores s [w]
  | narrow {s t : S} {ws : List W} (more : s ≤ t) (keeps : Open point s ∩ law ⊆ Open point t)
      (rest : Explores t ws) : Explores s ws
  | choose {s a b : S} {vs ws : List W} (left : s ≤ a) (right : s ≤ b)
      (covers : Open point s ∩ law ⊆ Open point a ∪ Open point b)
      (ordered : ∀ v ∈ Open point a ∩ law, ∀ w ∈ Open point b ∩ law, before v w)
      (first : Explores a vs) (second : Explores b ws) : Explores s (vs ++ ws)

variable {point law before}

/-- Every solution that was open is listed, and nothing else. -/
theorem explores_exact {s : S} {ws : List W} (search : Explores point law before s ws) :
    (∀ w, w ∈ ws ↔ w ∈ Open point s ∩ law) ∧ ws.Pairwise before := by
  induction search with
  | none empty => simp [empty]
  | found solution only =>
    refine ⟨fun w => ?_, List.pairwise_singleton _ _⟩
    rw [only, List.mem_singleton]
    exact ⟨fun h => ⟨h, h ▸ solution⟩, And.left⟩
  | narrow more keeps _ ih =>
    refine ⟨fun w => (ih.1 w).trans ⟨?_, ?_⟩, ih.2⟩
    · exact fun h => ⟨open_antitone point more h.1, h.2⟩
    · exact fun h => ⟨keeps h, h.2⟩
  | choose left right covers ordered _ _ ihl ihr =>
    refine ⟨fun w => ?_, List.pairwise_append.mpr ⟨ihl.2, ihr.2, ?_⟩⟩
    · rw [List.mem_append, ihl.1, ihr.1]
      constructor
      · rintro (h | h)
        · exact ⟨open_antitone point left h.1, h.2⟩
        · exact ⟨open_antitone point right h.1, h.2⟩
      · intro h
        exact (covers h).imp (⟨·, h.2⟩) (⟨·, h.2⟩)
    · exact fun v hv w hw => ordered v ((ihl.1 v).mp hv) w ((ihr.1 w).mp hw)

/-- No solution comes twice if no world is before itself. -/
theorem explores_nodup [Std.Irrefl before] {s : S} {ws : List W}
    (search : Explores point law before s ws) : ws.Nodup :=
  (explores_exact search).2.imp fun h same => by
    subst same
    exact Std.Irrefl.irrefl (r := before) _ h

/-- Propagation changes neither the solutions nor their order. This is about the list only. How much
is known at a place of the search depends on the propagators (`same_list_other_knowledge`). -/
theorem explores_unique [Std.Irrefl before] [Std.Antisymm before] {s : S} {vs ws : List W}
    (one : Explores point law before s vs) (other : Explores point law before s ws) : vs = ws :=
  (explores_exact one).2.eq_of_mem_iff (explores_exact other).2 fun w =>
    ((explores_exact one).1 w).trans ((explores_exact other).1 w).symm

/-- What a search can see is whether all propagators rest at the world it has reached. If each of
them has both halves, this is enough: the list has exactly the solutions of all laws. -/
theorem checked_search {I : Type*} {ps : I → Propagator S} {laws : I → Set W}
    (own : ∀ i, rests point (ps i).apply = laws i) {s : S} {ws : List W}
    (search : Explores point {w | Quiescent ps (point w)} before s ws) (w : W) :
    w ∈ ws ↔ w ∈ Open point s ∧ ∀ i, w ∈ laws i :=
  ((explores_exact search).1 w).trans
    (and_congr_right' ((all_rest_iff point own w).trans Set.mem_iInter))

/-- The leaves of such a search, and a turn of one propagator between two choices. -/
theorem Explores.failed {s : S} (contradictory : Open point s = ∅) :
    Explores point law before s [] := .none (by rw [contradictory, Set.empty_inter])

theorem Explores.reached (apart : Apart point) {w : W} (solution : w ∈ law) :
    Explores point law before (point w) [w] := .found solution (apart.open_point w)

theorem Explores.turn {I : Type*} {ps : I → Propagator S} (i : I) {s : S} {ws : List W}
    (rest : Explores point {w | Quiescent ps (point w)} before ((ps i).apply s) ws) :
    Explores point {w | Quiescent ps (point w)} before s ws :=
  .narrow ((ps i).le_apply s) ((keeps_iff point (ps i) {w | Quiescent ps (point w)}).mpr
    (fun _ quiet => quiet i) s) rest

end Search

section Waking

variable {S I : Type*} [PartialOrder S] {E : I → Type*}

/-- If the view does not change, `f` goes on resting. A view is a bound, the set of all values,
whether there is one value left, or several of these for several unknowns. -/
def Listens {V : Type*} (f : S → S) (view : S → V) : Prop :=
  ∀ ⦃s t⦄, s ≤ t → view s = view t → f s = s → f t = t

/-- The knowledge so far, and who still has to look at it. -/
structure Agenda (I S : Type*) where
  knowledge : S
  waiting : Set I

/-- Who does not wait has nothing to add. -/
def Settled (ps : I → Propagator S) (a : Agenda I S) : Prop :=
  ∀ i, i ∉ a.waiting → (ps i).apply a.knowledge = a.knowledge

/-- One turn of `i`. It wakes those whose view has changed, and itself only if it does not rest. -/
def serve (ps : I → Propagator S) (view : ∀ i, S → E i) (i : I) (a : Agenda I S) : Agenda I S where
  knowledge := (ps i).apply a.knowledge
  waiting := {j | (j ≠ i ∧ (j ∈ a.waiting ∨ view j a.knowledge ≠ view j ((ps i).apply a.knowledge))) ∨
    (j = i ∧ (ps i).apply ((ps i).apply a.knowledge) ≠ (ps i).apply a.knowledge)}

variable {ps : I → Propagator S} {view : ∀ i, S → E i}

theorem serve_settled (listens : ∀ i, Listens (ps i).apply (view i)) {a : Agenda I S}
    (settled : Settled ps a) (i : I) : Settled ps (serve ps view i a) := by
  intro j absent
  simp only [serve, Set.mem_ofPred_eq, not_or, not_and, not_not] at absent ⊢
  by_cases same : j = i
  · subst j
    exact absent.2 rfl
  · obtain ⟨before, unchanged⟩ := absent.1 same
    exact listens j ((ps i).le_apply _) unchanged (settled j before)

/-- The turns in a list, one after the other. -/
def serveAll (ps : I → Propagator S) (view : ∀ i, S → E i) (visits : List I) (a : Agenda I S) :
    Agenda I S := visits.foldl (fun b i => serve ps view i b) a

theorem serveAll_knowledge (visits : List I) (a : Agenda I S) :
    (serveAll ps view visits a).knowledge = run ps visits a.knowledge := by
  induction visits generalizing a with
  | nil => rfl
  | cons i visits ih => exact ih (serve ps view i a)

theorem serveAll_settled (listens : ∀ i, Listens (ps i).apply (view i)) (visits : List I)
    {a : Agenda I S} (settled : Settled ps a) : Settled ps (serveAll ps view visits a) := by
  induction visits generalizing a with
  | nil => exact settled
  | cons i visits ih => exact ih (serve_settled listens settled i)

/-- When nobody waits any more, all rest, although only those were asked whose view had changed. -/
theorem agenda_quiescent (listens : ∀ i, Listens (ps i).apply (view i)) (visits : List I) (s : S)
    (finished : (serveAll ps view visits ⟨s, Set.univ⟩).waiting = ∅) :
    Quiescent ps (run ps visits s) := by
  intro i
  have settled := serveAll_settled listens visits (a := ⟨s, Set.univ⟩)
    (fun j absent => (absent (Set.mem_univ j)).elim) i
  rw [serveAll_knowledge] at settled
  exact settled (by simp [finished])

/-- Whoever chooses the turns, the knowledge at the end is the same. -/
theorem agenda_result (listens : ∀ i, Listens (ps i).apply (view i)) (left right : List I) (s : S)
    (one : (serveAll ps view left ⟨s, Set.univ⟩).waiting = ∅)
    (other : (serveAll ps view right ⟨s, Set.univ⟩).waiting = ∅) :
    run ps left s = run ps right s :=
  quiescent_runs_equal ps left right s (agenda_quiescent listens left s one)
    (agenda_quiescent listens right s other)

end Waking

section Controls

/-- Two operators that lose nothing, and one of them is not monotone. The first world is the only
one, and `2` is complete knowledge of it. -/
def careful (s : Fin 3) : Fin 3 := if s = 0 then 1 else s
def hasty (s : Fin 3) : Fin 3 := if s = 0 then 2 else s
def last : Unit → Fin 3 := fun _ => 2

theorem hasty_not_monotone : ¬ Monotone hasty := by
  intro h
  exact absurd (h (show (0 : Fin 3) ≤ 1 by decide)) (by decide)

/-- Both rest at the end of each run, and the knowledge is not the same. The solutions are. -/
theorem two_results :
    (careful (careful 0) = careful 0 ∧ hasty (careful 0) = careful 0) ∧
    (careful (hasty 0) = hasty 0 ∧ hasty (hasty 0) = hasty 0) ∧ careful 0 ≠ hasty 0 ∧
    Open last (careful 0) = Open last (hasty 0) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  ext w
  simp [Open, last, careful, hasty]

/-- Resting at every solution is not enough without monotonicity: this one guesses. -/
def guess (s : Set Bool) : Set Bool := {w | w ∈ s ∧ (s = Set.univ → w = true)}

theorem guess_loses :
    (∀ w : Bool, guess {w} = {w}) ∧ false ∈ (Set.univ : Set Bool) ∧ false ∉ guess Set.univ := by
  refine ⟨fun w => ?_, Set.mem_univ _, fun h => Bool.noConfusion (h.2 rfl)⟩
  have proper : ({w} : Set Bool) ≠ Set.univ := by
    intro all
    have other : (!w) ∈ ({w} : Set Bool) := all ▸ Set.mem_univ _
    cases w <;> simp at other
  exact Set.Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, fun all => (proper all).elim⟩

/-- The propagator that does nothing. -/
def idle (S : Type*) [PartialOrder S] : Propagator S := ⟨id, monotone_id, fun _ => le_rfl⟩

/-- It keeps the solutions of every law and rests at every world, for example at `2 < 1`. -/
theorem idle_keeps_only {S : Type*} [PartialOrder S] (point : ℤ × ℤ → S) :
    Keeps point {w | w.1 < w.2} (idle S).apply ∧ (2, 1) ∈ rests point (idle S).apply ∧
      ¬ Refuses point {w | w.1 < w.2} (idle S).apply :=
  ⟨fun _ _ h => h.1, rfl, fun refuses => absurd (refuses (show (2, 1) ∈ _ from rfl)) (by decide)⟩

/-- A search that trusts it lists a wrong world. -/
theorem idle_search {S : Type*} [PartialOrder S] (point : ℤ × ℤ → S) (apart : Apart point)
    (before : ℤ × ℤ → ℤ × ℤ → Prop) :
    Explores point {w | Quiescent (fun _ : Unit => idle S) (point w)} before (point (2, 1))
      [(2, 1)] := .reached apart fun _ => rfl

/-- The strongest propagator for the same law refuses it. -/
theorem less_refuses : ![2, 1] ∉ rests single
    (common (single (V := fun _ : Fin 2 => ℤ)) {w | w 0 < w 1}).apply := by
  rw [domains_rests]
  decide

/-- With no unknown there is nowhere to write a contradiction. A constraint without unknowns, such
as `1 < 0`, has to be decided when it is met and cannot be left to a propagator. -/
theorem without_unknowns {V : Empty → Type*} (law : Set (∀ q, V q)) (p : Propagator (Domains V)) :
    rests single p.apply = Set.univ ∧ (Refuses single law p.apply ↔ law = Set.univ) := by
  have all : rests single p.apply = Set.univ :=
    Set.eq_univ_of_forall fun w => funext fun q => q.elim
  exact ⟨all, by rw [Refuses, all, Set.univ_subset_iff]⟩

/-- Two unknowns with the same value, and the place in a search where the first has been chosen. -/
def equal : Set (Fin 2 → Bool) := {w | w 0 = w 1}
def chosen : Domains (fun _ : Fin 2 => Bool) := OrderDual.toDual ![{false}, Set.univ]

/-- In the branch `false` the second unknown is `false`. In the other branch it is not. -/
theorem not_kept : Open single chosen ∩ equal ⊆ Open single (single ![false, false]) ∧
    ¬ Open single (OrderDual.toDual ![{true}, Set.univ]) ∩ equal ⊆
      Open single (single ![false, false]) := by
  constructor
  · rintro w ⟨possible, same⟩
    have first : w 0 = false := mem_open.mp possible 0
    exact mem_open.mpr (Fin.forall_fin_two.mpr ⟨first, (show w 0 = w 1 from same).symm.trans first⟩)
  · intro follows
    have here : ![true, true] ∈ Open single (OrderDual.toDual ![{true}, Set.univ]) ∩ equal :=
      ⟨mem_open.mpr (Fin.forall_fin_two.mpr ⟨rfl, Set.mem_univ _⟩), rfl⟩
    exact Bool.noConfusion (show true = false from mem_open.mp (follows here) 0)

/-- With one empty set the knowledge is contradictory, but the other set does not show it yet. -/
theorem not_tight : ¬ Tight single
    (OrderDual.toDual ![∅, Set.univ] : Domains fun _ : Fin 2 => Bool) := fun tight =>
  Set.notMem_empty true (tight (OrderDual.toDual fun _ => ∅)
    (fun _ possible => (Set.notMem_empty _ (mem_open.mp possible 0)).elim) 1 (Set.mem_univ true))

/-- If a kind of knowledge does not tell two worlds apart, no propagator can refuse one of them and
keep the other. Here only the parity of a number is known. -/
theorem parity_cannot_refuse (p : Propagator (Set Bool)ᵒᵈ) (law : Set ℕ) (holds : 0 ∈ law)
    (keeps : Keeps (fun n : ℕ => OrderDual.toDual {n % 2 == 0}) law p.apply) :
    2 ∈ rests (fun n : ℕ => OrderDual.toDual {n % 2 == 0}) p.apply := by
  have quiet := (keeps_iff _ p law).mp keeps holds
  exact quiet

/-- From this place on both searches list the same, one without and one with propagation. But a
goal that looks at the second unknown there finds it open in one and known in the other. -/
theorem same_list_other_knowledge (before : (Fin 2 → Bool) → (Fin 2 → Bool) → Prop) :
    Explores single equal before chosen [![false, false]] ∧
    Explores single equal before ((common single equal).apply chosen) [![false, false]] ∧
    chosen.ofDual 1 = Set.univ ∧ ((common single equal).apply chosen).ofDual 1 = {false} := by
  have only {w : Fin 2 → Bool} (possible : w ∈ Open single chosen) : w 0 = false :=
    mem_open.mp possible 0
  have solution {w : Fin 2 → Bool} (h : w ∈ Open single chosen ∩ equal) : w = ![false, false] := by
    have first := only h.1
    have second : w 1 = false := (show w 0 = w 1 from h.2).symm.trans first
    funext q
    fin_cases q
    · exact first
    · exact second
  have here (v : Bool) : chosen ≤ single ![false, v] :=
    (mem_open (D := chosen)).mpr (Fin.forall_fin_two.mpr ⟨rfl, Set.mem_univ v⟩)
  have known : (common single equal).apply chosen = single ![false, false] :=
    le_antisymm (common_keeps single equal chosen ⟨here false, rfl⟩)
      ((le_common_iff single).mpr fun w h => (congrArg single (solution h)).ge)
  have dead : Open single (single ![false, true]) ∩ equal = ∅ := by
    rw [single_apart.open_point, Set.singleton_inter_eq_empty]
    exact fun h => Bool.noConfusion (show false = true from h)
  refine ⟨?_, ?_, rfl, by rw [known]; rfl⟩
  · refine .choose (here false) (here true) (fun w h => .inl ?_) ?_
      (.reached single_apart rfl) (.none dead)
    · rw [solution h]
      exact le_refl (single ![false, false])
    · exact fun _ _ w h => (Set.notMem_empty w (dead ▸ h)).elim
  · rw [known]
    exact .reached single_apart rfl

end Controls

end Mettapedia.Machines.ConstraintPropagation.RestingPoints
