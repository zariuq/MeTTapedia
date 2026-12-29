module

public import Mettapedia.OSLF.Syntax.IndependentOccurrences

/-!
# Interleaving independent firing histories under binders

Choose a concrete history for each site of one term. A schedule names a
site whenever it takes the next edge of that site's history. Counts suffice
to decide whether the schedule exhausts all the histories exactly once.
No choice of order between sites is preferred.

If every active site occurs once, every such interleaving lifts to a
located history on the enclosing term. Its final state is computed by
simultaneous substitution, and projecting its record to any one site
recovers that site's root assignments in their original order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.IndependentOccurrences

variable {S : Signature} {Γ : Ctx S} {P : Presentation S} {s : S.Srt}

/-- One chosen execution. Equal endpoints alone do not specify a job. -/
structure Job (P : Presentation S) (s : S.Srt) where
  start : P.State s
  finish : P.State s
  labels : List (Fin P.rules.length)
  path : P.LocatedPath labels start finish

namespace Job

def tail : Job P s → Job P s
  | ⟨_,_,_, .nil x⟩ => ⟨x, x, [], .nil x⟩
  | ⟨_,_,_, .cons _ rest⟩ => ⟨_, _, _, rest⟩

theorem finish_tail (j : Job P s) : j.tail.finish = j.finish := by
  obtain ⟨_, _, _, p⟩ := j
  cases p <;> rfl

theorem tail_labels (j : Job P s) : j.tail.labels = j.labels.tail := by
  obtain ⟨_, _, _, p⟩ := j
  cases p <;> rfl

theorem idle (j : Job P s) (h : j.labels.length = 0) :
    j.start = j.finish ∧ j.path.roots = [] := by
  obtain ⟨x, y, w, p⟩ := j
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons => exact False.elim (Nat.succ_ne_zero _ h)

theorem first (j : Job P s) (h : 0 < j.labels.length) :
    ∃ (i : Fin P.rules.length) (e : P.LocatedStep i j.start j.tail.start),
      j.path.roots = ⟨i, e.root⟩ :: j.tail.path.roots := by
  obtain ⟨x, y, w, p⟩ := j
  cases p with
  | nil => exact False.elim (Nat.lt_irrefl 0 h)
  | cons e _ => exact ⟨_, e, rfl⟩

end Job

abbrev Work (P : Presentation S) (Γ : Ctx S) := (x : Slot Γ) → Job P x.sort

abbrev Record (P : Presentation S) (Γ : Ctx S) :=
  Slot Γ × ((i : Fin P.rules.length) × P.Root i)

def starts (jobs : Work P Γ) : Values P Γ := fun x => (jobs x).start
def finishes (jobs : Work P Γ) : Values P Γ := fun x => (jobs x).finish

def advance (jobs : Work P Γ) (x : Slot Γ) : Work P Γ :=
  Function.update jobs x (jobs x).tail

theorem advance_here (jobs : Work P Γ) (x : Slot Γ) : advance jobs x x = (jobs x).tail :=
  Function.update_self _ _ _

theorem advance_other (jobs : Work P Γ) {x y : Slot Γ} (ne : y ≠ x) :
    advance jobs x y = jobs y := Function.update_of_ne ne _ _

theorem finishes_advance (jobs : Work P Γ) (x : Slot Γ) :
    finishes (advance jobs x) = finishes jobs := by
  funext y
  by_cases eq : y = x
  · subst y
    rw [finishes, advance_here, Job.finish_tail]
    rfl
  · exact congrArg Job.finish (advance_other jobs eq)

/-- The finite criterion for all interleavings. -/
def Exhausts (jobs : Work P Γ) (order : List (Slot Γ)) : Prop :=
  ∀ x, order.count x = (jobs x).labels.length

/-- A serial order used only to describe the full set of possible orders. -/
def serial (jobs : Work P Γ) : List (Slot Γ) :=
  (Slot.all Γ).flatMap fun x => List.replicate (jobs x).labels.length x

private theorem serial_count (jobs : Work P Γ) (x : Slot Γ)
    (xs : List (Slot Γ)) (distinct : xs.Nodup) :
    (xs.flatMap fun y => List.replicate (jobs y).labels.length y).count x =
      if x ∈ xs then (jobs x).labels.length else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons, List.count_append, ih rest, List.count_replicate]
    by_cases h : x = y
    · subst y
      simp [fresh]
    · simp [h, Ne.symm h]

theorem serial_exhausts (jobs : Work P Γ) : Exhausts jobs (serial jobs) := by
  intro x
  exact (serial_count jobs x _ (Slot.all_nodup Γ)).trans (ite_eq_left (Slot.mem_all x))

theorem exhausts_iff_perm (jobs : Work P Γ) (order : List (Slot Γ)) :
    Exhausts jobs order ↔ order.Perm (serial jobs) := by
  rw [List.perm_iff_count]
  exact ⟨fun h x => (h x).trans (serial_exhausts jobs x).symm,
    fun h x => (h x).trans (serial_exhausts jobs x)⟩

instance (jobs : Work P Γ) (order : List (Slot Γ)) : Decidable (Exhausts jobs order) :=
  decidable_of_iff _ (exhausts_iff_perm jobs order).symm

theorem exhausts_cons {jobs : Work P Γ} {x : Slot Γ} {xs : List (Slot Γ)}
    (h : Exhausts jobs (x :: xs)) :
    0 < (jobs x).labels.length ∧ Exhausts (advance jobs x) xs := by
  constructor
  · rw [← h x, List.count_cons_self]
    exact Nat.succ_pos _
  · intro y
    by_cases eq : y = x
    · subst y
      rw [advance_here, Job.tail_labels, List.length_tail, ← h x, List.count_cons_self]
      rfl
    · rw [advance_other jobs eq, ← h y, List.count_cons_of_ne (Ne.symm eq)]

/-- The order and site of the actual root assignments, including
duplicates. An invalid schedule is detected by `Exhausts`. -/
def weave : Work P Γ → List (Slot Γ) → List (Record P Γ)
  | _, [] => []
  | jobs, x :: xs =>
    ((jobs x).path.roots.take 1).map (fun r => (x,r)) ++ weave (advance jobs x) xs

def atSite (x : Slot Γ) (events : List (Record P Γ)) :=
  (events.filter fun e => e.1 == x).map Prod.snd

theorem weave_cons (jobs : Work P Γ) (x : Slot Γ) (xs : List (Slot Γ))
    {i : Fin P.rules.length} (e : P.LocatedStep i (jobs x).start (jobs x).tail.start)
    (eq : (jobs x).path.roots = ⟨i, e.root⟩ :: (jobs x).tail.path.roots) :
    weave jobs (x :: xs) = (x, ⟨i, e.root⟩) :: weave (advance jobs x) xs := by
  rw [weave, eq]
  rfl

theorem weave_order (jobs : Work P Γ) (order : List (Slot Γ)) (h : Exhausts jobs order) :
    (weave jobs order).map Prod.fst = order := by
  induction order generalizing jobs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨active, rest⟩ := exhausts_cons h
    obtain ⟨i, e, eq⟩ := (jobs x).first active
    rw [weave_cons jobs x xs e eq, List.map_cons, ih _ rest]

theorem weave_atSite (jobs : Work P Γ) (order : List (Slot Γ)) (h : Exhausts jobs order)
    (y : Slot Γ) : atSite y (weave jobs order) = (jobs y).path.roots := by
  induction order generalizing jobs with
  | nil => exact (Job.idle _ (h y).symm).2.symm
  | cons x xs ih =>
    obtain ⟨active, rest⟩ := exhausts_cons h
    obtain ⟨i, e, eq⟩ := (jobs x).first active
    rw [weave_cons jobs x xs e eq]
    have tail := ih _ rest
    by_cases same : x = y
    · subst y
      rw [advance_here] at tail
      simpa only [atSite, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, eq]
        using congrArg (List.cons (⟨i,e.root⟩ : (j : Fin P.rules.length) × P.Root j)) tail
    · rw [advance_other jobs (Ne.symm same)] at tail
      simpa [atSite, same] using tail

/-- A schedule with valid local counts lifts to an actual history on the
enclosing term with exactly the scheduled root witnesses. Only active
slots have to be linear. All other fields are unconstrained. -/
theorem interleave (t : Term S Γ s) (jobs : Work P Γ) (order : List (Slot Γ))
    (linear : ∀ x ∈ order, countVar x.var t = 1) (h : Exhausts jobs order) :
    ∃ (w : List (Fin P.rules.length)) (p : P.LocatedPath w
        (fill t (starts jobs)) (fill t (finishes jobs))),
      p.roots = (weave jobs order).map Prod.snd := by
  induction order generalizing jobs with
  | nil =>
    have same : starts jobs = finishes jobs :=
      funext fun x => (Job.idle _ (h x).symm).1
    rw [same]
    exact ⟨[], .nil _, rfl⟩
  | cons x xs ih =>
    obtain ⟨active, rest⟩ := exhausts_cons h
    obtain ⟨i, e, eq⟩ := (jobs x).first active
    have unchanged : ∀ y, y ≠ x → starts jobs y = starts (advance jobs x) y :=
      fun _ ne => congrArg Job.start (advance_other jobs ne).symm
    have at_x : starts (advance jobs x) x = (jobs x).tail.start :=
      congrArg Job.start (advance_here jobs x)
    let e' : P.LocatedStep i (starts jobs x) (starts (advance jobs x) x) :=
      ⟨e.root, e.location, e.before, e.after.trans at_x.symm⟩
    let lifted := carry t _ _ x (linear x List.mem_cons_self) unchanged e'
    obtain ⟨w, p, roots⟩ := ih _ (fun y hy => linear y (List.mem_cons_of_mem _ hy)) rest
    rw [← finishes_advance jobs x]
    refine ⟨i :: w, .cons lifted p, ?_⟩
    rw [Presentation.LocatedPath.roots, roots, weave_cons jobs x xs e eq]
    rfl

/-- Check the counts and the occurrence condition without enumerating
schedules. Unused slots need no linearity check. -/
def accepts (t : Term S Γ s) (jobs : Work P Γ) (order : List (Slot Γ)) : Bool :=
  (Slot.all Γ).all fun x =>
    order.count x == (jobs x).labels.length &&
    (order.count x == 0 || countVar x.var t == 1)

theorem accepts_iff (t : Term S Γ s) (jobs : Work P Γ) (order : List (Slot Γ)) :
    accepts t jobs order = true ↔
      Exhausts jobs order ∧ ∀ x ∈ order, countVar x.var t = 1 := by
  simp only [accepts, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.count_eq_zero]
  constructor
  · intro h
    exact ⟨fun x => (h x (Slot.mem_all x)).1,
      fun x hx => (h x (Slot.mem_all x)).2.resolve_left (not_not.mpr hx)⟩
  · rintro ⟨h,linear⟩ x _
    exact ⟨h x, or_iff_not_imp_left.mpr fun hx => linear x (not_not.mp hx)⟩

theorem accepts_perm (t : Term S Γ s) (jobs : Work P Γ) {u v : List (Slot Γ)}
    (perm : u.Perm v) : accepts t jobs u = accepts t jobs v := by
  unfold accepts
  have counts : ∀ x, u.count x = v.count x := List.perm_iff_count.mp perm
  simp only [counts]

/-- Every accepted order has a history with the computed label word,
the exact supplied evidence at every site and the same final state. -/
theorem accepted_history (t : Term S Γ s) (jobs : Work P Γ) (order : List (Slot Γ))
    (ok : accepts t jobs order = true) :
    ∃ p : P.LocatedPath ((weave jobs order).map fun e => e.2.1)
        (fill t (starts jobs)) (fill t (finishes jobs)),
      p.roots = (weave jobs order).map Prod.snd ∧
      (weave jobs order).map Prod.fst = order ∧
      ∀ x, atSite x (weave jobs order) = (jobs x).path.roots := by
  obtain ⟨counts, linear⟩ := (accepts_iff t jobs order).mp ok
  obtain ⟨w, p, roots⟩ := interleave t jobs order linear counts
  have labels := p.roots_labels
  rw [roots, List.map_map] at labels
  subst w
  exact ⟨p, roots, weave_order jobs order counts, weave_atSite jobs order counts⟩

end Mettapedia.OSLF.Binding.IndependentOccurrences
