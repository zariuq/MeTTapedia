module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.FreshExtension
public import Mathlib.Data.Finset.Card

/-!
# Allocating names for parallel requests in any order

A site identifies an occurrence, even if several sites carry the same
request. The shape of a parallel term is retained throughout. A batch
fixes one atom per site, independently of the order in which the requests
are served. The sites in the two subterms of a parallel composition must
be disjoint. The bodies may bind names and may themselves be compound.

Any subset of the sites determines a world and a process. Every missing
site gives an actual allocation edge to the larger subset. All orders
therefore reach the same endpoint for that assignment. The world in
this statement is a set of reserved atoms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Allocation

universe u v w
variable {Atom : Type u} {Term : Type v} {Site : Type w}
  [DecidableEq Site] (A : Allocation Atom Term) (S : NativeStructure Term)
  (pick : Site → Atom)

/-- The term at an arbitrary set of completed sites. Each leaf in
which an atom is issued carries an actual opening operation. -/
inductive Batch : Finset Site → (Finset Site → Term) → Prop where
  | keep (p : Term) : Batch ∅ (fun _ => p)
  | request (i : Site) {p : Term} {k : Atom → Term} (ready : A.Ready S p k) :
      Batch {i} (fun d => if i ∈ d then k (pick i) else p)
  | join {I J : Finset Site} {p q : Finset Site → Term} (left : Batch I p) (right : Batch J q)
      (apart : Disjoint I J) : Batch (I ∪ J) (fun d => A.parallel (p d) (q d))

variable {A S pick} {I : Finset Site} {p : Finset Site → Term}

theorem Batch.frame (batch : A.Batch S pick I p) (d : Finset Site) {i : Site} (other : i ∉ I) :
    p (insert i d) = p d := by
  induction batch with
  | keep => rfl
  | request j _ =>
    have diff : j ≠ i := fun eq => other (by simp [eq])
    simp [diff]
  | join _ _ _ l r =>
    simp only [Finset.mem_union, not_or] at other
    simp only [l other.1, r other.2]

/-- Every unfinished site is still a request, with its siblings
unchanged even after reservations elsewhere. -/
theorem Batch.ready (batch : A.Batch S pick I p)
    (realizes : ∀ a b, S.split (A.parallel a b) .hashBag a b)
    {d : Finset Site} {i : Site} (here : i ∈ I) (pending : i ∉ d) :
    ∃ k, A.Ready S (p d) k ∧ k (pick i) = p (insert i d) := by
  induction batch with
  | keep => simp at here
  | @request j t k active =>
    obtain rfl := Finset.mem_singleton.mp here
    simp [pending]
    exact ⟨k, active, rfl⟩
  | @join J K l r left right apart ihl ihr =>
    rcases Finset.mem_union.mp here with first | second
    · obtain ⟨k, action, result⟩ := ihl first
      have off := right.frame d (Finset.disjoint_left.mp apart first)
      exact ⟨_, .left (realizes (l d) (r d)) action, by simp only [result, off]⟩
    · obtain ⟨k, action, result⟩ := ihr second
      have off := left.frame d (Finset.disjoint_right.mp apart second)
      exact ⟨_, .right (realizes (l d) (r d)) action, by simp only [result, off]⟩

variable [DecidableEq Atom] {w : Finset Atom}

/-- A fresh, collision-free choice for every site. -/
structure Assignment (A : Allocation Atom Term) (w : Finset Atom) (pick : Site → Atom)
    (I : Finset Site) : Prop where
  distinct : Set.InjOn pick I
  fresh : ∀ i ∈ I, pick i ∉ w
  chosen : ∀ i ∈ I, A.policy w (pick i)

/-- A second distinct reservation cannot disallow an eligible choice. -/
def Stable (A : Allocation Atom Term) : Prop :=
  ∀ world a b, A.policy world a → A.policy world b → a ≠ b → A.policy (insert b world) a

def after (w : Finset Atom) (pick : Site → Atom) (d : Finset Site) : Finset Atom :=
  w ∪ d.image pick

theorem after_insert (i : Site) (d : Finset Site) :
    after w pick (insert i d) = insert (pick i) (after w pick d) := by
  ext
  simp [after]

omit [DecidableEq Site] in
theorem Assignment.unused (a : A.Assignment w pick I) {d : Finset Site}
    (inside : d ⊆ I) {i : Site} (here : i ∈ I) (pending : i ∉ d) :
    pick i ∉ after w pick d := by
  intro used
  rcases Finset.mem_union.mp used with old | taken
  · exact a.fresh i here old
  · obtain ⟨j, inD, same⟩ := Finset.mem_image.mp taken
    exact pending ((a.distinct (inside inD) here same) ▸ inD)

theorem Assignment.eligible (a : A.Assignment w pick I) (stable : A.Stable) {d : Finset Site}
    (inside : d ⊆ I) {i : Site} (here : i ∈ I) (pending : i ∉ d) :
    A.policy (after w pick d) (pick i) := by
  induction d using Finset.induction_on generalizing i with
  | empty => simpa [after] using a.chosen i here
  | @insert j d fresh ih =>
    obtain ⟨member, sub⟩ := Finset.insert_subset_iff.mp inside
    obtain ⟨ne, unused⟩ := not_or.mp (mt Finset.mem_insert.mpr pending)
    rw [after_insert]
    exact stable _ _ _ (ih sub here unused) (ih sub member fresh)
      (fun same => ne (a.distinct here member same))

/-- The state associated with a face of the finite cube of requests. -/
def atSites (w : Finset Atom) (pick : Site → Atom) (p : Finset Site → Term) (d : Finset Site) :=
  (after w pick d, p d)

theorem Batch.edge (batch : A.Batch S pick I p)
    (realizes : ∀ x y, S.split (A.parallel x y) .hashBag x y)
    (stable : A.Stable) (a : A.Assignment w pick I)
    {d : Finset Site} (inside : d ⊆ I) {i : Site} (here : i ∈ I) (pending : i ∉ d) :
    A.Step S (atSites w pick p d) (.rule A.rule) (atSites w pick p (insert i d)) := by
  obtain ⟨k, action, result⟩ := batch.ready realizes here pending
  unfold atSites
  rw [after_insert, ← result]
  exact .issue action (a.unused inside here pending) (a.eligible stable inside here pending) (.inr rfl)

/-- An execution with the assignment fixed. The witness records which
request opened at each site and checks freshness at the intermediate world. -/
inductive Issues (A : Allocation Atom Term) (S : NativeStructure Term) (pick : Site → Atom) :
    List Site → Finset Atom × Term → Finset Atom × Term → Prop where
  | nil (s) : Issues A S pick [] s s
  | next {i : Site} {rest : List Site} {u : Finset Atom} {t : Term} {k : Atom → Term} {z}
      (ready : A.Ready S t k) (fresh : pick i ∉ u) (eligible : A.policy u (pick i))
      (later : Issues A S pick rest (insert (pick i) u, k (pick i)) z) :
      Issues A S pick (i :: rest) (u, t) z

omit [DecidableEq Site] in
theorem Issues.steps {order : List Site} {x y}
    (run : A.Issues S pick order x y) :
    Relation.ReflTransGen (fun s t => A.Step S s (.rule A.rule) t) x y := by
  induction run with
  | nil => exact .refl
  | next ready fresh eligible _ ih => exact .head (.issue ready fresh eligible (.inr rfl)) ih

/-- After any set of prior completions, every list of distinct outstanding
sites can be served in the indicated order, leaving the other sites pending. -/
theorem Batch.schedule (batch : A.Batch S pick I p)
    (realizes : ∀ x y, S.split (A.parallel x y) .hashBag x y)
    (stable : A.Stable) (a : A.Assignment w pick I)
    (order : List Site) (once : order.Nodup) {d : Finset Site} (inside : d ⊆ I)
    (pending : ∀ i ∈ order, i ∈ I ∧ i ∉ d) :
    A.Issues S pick order (atSites w pick p d) (atSites w pick p (d ∪ order.toFinset)) := by
  induction order generalizing d with
  | nil => simpa using Issues.nil (A := A) (S := S) (pick := pick) (atSites w pick p d)
  | cons i rest ih =>
    obtain ⟨unused, distinct⟩ := List.nodup_cons.mp once
    obtain ⟨here, fresh⟩ := pending i (List.mem_cons_self ..)
    have tail : ∀ j ∈ rest, j ∈ I ∧ j ∉ insert i d := by
      intro j member
      obtain ⟨present, new⟩ := pending j (List.mem_cons_of_mem _ member)
      exact ⟨present, fun h => (Finset.mem_insert.mp h).elim
        (fun eq => unused (eq ▸ member)) new⟩
    have later := ih distinct (Finset.insert_subset_iff.mpr ⟨here, inside⟩) tail
    obtain ⟨k, active, opened⟩ := batch.ready realizes here fresh
    refine Issues.next active (a.unused inside here fresh) (a.eligible stable inside here fresh) ?_
    simpa only [atSites, List.toFinset_cons, Finset.union_insert, Finset.insert_union, after_insert,
      opened] using later

/-- The two endpoints contain no scheduling choices. Any permutation
of the list, including independent orders inside each subterm, works. -/
theorem Batch.every_order (batch : A.Batch S pick I p)
    (realizes : ∀ x y, S.split (A.parallel x y) .hashBag x y)
    (stable : A.Stable) (a : A.Assignment w pick I)
    (order : List Site) (all : order.Perm I.toList) :
    A.Issues S pick order (w, p ∅) (w ∪ I.image pick, p I) := by
  have covers : order.toFinset = I := by
    ext i
    simp [all.mem_iff]
  have pending : ∀ i ∈ order, i ∈ I ∧ i ∉ (∅ : Finset Site) := by simp [all.mem_iff]
  simpa [atSites, after, covers] using
    batch.schedule realizes stable a order (all.nodup_iff.mpr I.nodup_toList) (Finset.empty_subset I) pending

omit [DecidableEq Site] in
theorem Assignment.card (a : A.Assignment w pick I) :
    (after w pick I).card = w.card + I.card := by
  have apart : Disjoint w (I.image pick) := by
    refine Finset.disjoint_left.mpr ?_
    intro x old new
    obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp new
    exact a.fresh i member old
  rw [after, Finset.card_union_of_disjoint apart, Finset.card_image_iff.mpr a.distinct]

omit [DecidableEq Site] in
/-- At least as many eligible atoms as sites are needed, even for one
assignment. The pool may have already reserved entries. -/
theorem Assignment.capacity (a : A.Assignment w pick I) {pool : Finset Atom}
    (offers : ∀ x, A.policy w x → x ∈ pool) : I.card ≤ (pool \ w).card := by
  have sub : I.image pick ⊆ pool \ w := by
    intro x member
    obtain ⟨i, inI, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_sdiff.mpr ⟨offers _ (a.chosen i inI), a.fresh i inI⟩
  simpa only [Finset.card_image_iff.mpr a.distinct] using Finset.card_le_card sub

/-- Construct an assignment by taking an atom outside the image of
the earlier sites. A default is needed only for a total function on
sites outside the finite batch. -/
theorem assign [Nonempty Atom] {pool : Finset Atom}
    (eligible : ∀ x ∈ pool, x ∉ w → A.policy w x) (room : I.card ≤ (pool \ w).card) :
    ∃ choice : Site → Atom, A.Assignment w choice I := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨defaultAtom⟩ := ‹Nonempty Atom›
    exact ⟨fun _ => defaultAtom, by constructor <;> simp [Set.InjOn]⟩
  | @insert i J fresh ih =>
    rw [Finset.card_insert_of_notMem fresh] at room
    obtain ⟨f, valid⟩ := ih (by omega)
    have small : (J.image f).card < (pool \ w).card := by
      rw [Finset.card_image_iff.mpr valid.distinct]
      exact room
    obtain ⟨x, unused, new⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    obtain ⟨member, free⟩ := Finset.mem_sdiff.mp unused
    have old : ∀ j ∈ J, Function.update f i x j = f j := fun j hj =>
      Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) ..
    refine ⟨Function.update f i x, ?_⟩
    constructor
    · intro j hj k hk eq
      rcases Finset.mem_insert.mp hj with rfl | inJ <;>
        rcases Finset.mem_insert.mp hk with rfl | inK
      · rfl
      · rw [Function.update_self, old k inK] at eq
        exact (new (Finset.mem_image.mpr ⟨k, inK, eq.symm⟩)).elim
      · rw [old j inJ, Function.update_self] at eq
        exact (new (Finset.mem_image.mpr ⟨j, inJ, eq⟩)).elim
      · rw [old j inJ, old k inK] at eq
        exact valid.distinct inJ inK eq
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | inJ
      · simpa using free
      · rw [old j inJ]
        exact valid.fresh j inJ
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | inJ
      · simpa using eligible x member free
      · rw [old j inJ]
        exact valid.chosen j inJ

omit [DecidableEq Site] in
/-- Every actual sequence spends one distinct pool entry per issue.
There is no independence assumption on this direction. -/
theorem Issues.capacity {pool : Finset Atom} {order : List Site} {x y}
    (offers : ∀ u a, A.policy u a → a ∈ pool) (r : A.Issues S pick order x y) :
    order.length ≤ (pool \ x.1).card := by
  induction r with
  | nil => exact Nat.zero_le _
  | @next i rest u t k z ready fresh eligible _ ih =>
    have inside : pick i ∈ pool \ u := Finset.mem_sdiff.mpr ⟨offers u _ eligible, fresh⟩
    have remaining : pool \ insert (pick i) u = (pool \ u).erase (pick i) := by
      ext
      simp [and_left_comm]
    change rest.length ≤ (pool \ insert (pick i) u).card at ih
    rw [remaining, Finset.card_erase_of_mem inside] at ih
    have pos := Finset.card_pos.mpr ⟨_, inside⟩
    change rest.length + 1 ≤ (pool \ u).card
    omega

/-- The exact capacity condition for concurrent opening. One assignment
works simultaneously for every order. The reverse implication already
follows from running just one of these orders. -/
theorem every_order_iff [Nonempty Atom] {pool : Finset Atom}
    (policy : ∀ u a, A.policy u a ↔ a ∈ pool ∧ a ∉ u)
    (realizes : ∀ x y, S.split (A.parallel x y) .hashBag x y)
    (layout : (Site → Atom) → Finset Site → Term)
    (build : ∀ choice, A.Batch S choice I (layout choice))
    {start : Term} (initial : ∀ choice, layout choice ∅ = start) :
    (∃ choice, ∀ xs, xs.Perm I.toList →
      A.Issues S choice xs (w, start)
        (w ∪ I.image choice, layout choice I)) ↔ I.card ≤ (pool \ w).card := by
  constructor
  · rintro ⟨choice, run⟩
    have bound := (run I.toList (List.Perm.refl _)).capacity
      (pool := pool) (fun u x h => ((policy u x).mp h).1)
    simpa using bound
  · intro room
    have stable : A.Stable := by
      intro u a b permitted _ ne
      obtain ⟨offered, free⟩ := (policy u a).mp permitted
      exact (policy _ _).mpr ⟨offered, by simp [ne, free]⟩
    obtain ⟨choice, assigned⟩ := assign (A := A) (w := w) (pool := pool)
      (fun x mem free => (policy w x).mpr ⟨mem, free⟩) room
    refine ⟨choice, fun xs perm => ?_⟩
    rw [← initial choice]
    exact (build choice).every_order realizes stable assigned xs perm

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Allocation
