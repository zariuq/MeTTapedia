module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBagCounted
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardModes

/-!
# Certification of high count regions for live catalogue rules

A guard distinguishes finitely many low counts. A larger inventory
can be represented at its cutoff only if no enabled step carries a
high count back below that cutoff. This condition permits guarded
decreases that remain high. A finite alternative checks every count
in the possible crossing window; it is not a bound on the space.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Counted.Cutoffs

open GroundBagConfluence (Bag issue)
open StableCountGuards (Guard watched counts_exact)
open CountGuardModes (banks representative represented representative_count clip)
open _root_.Relation
variable {P A : Type} [DecidableEq A]

def laws (rs : List (Entry P A)) := rs.map Entry.rule
abbrev watch (rs : List (Entry P A)) := watched (laws rs)
/-- Only guard observations set the cutoff. Positive demands are
accounted for separately in the peak and the crossing window. -/
def cap (rs : List (Entry P A)) (a : A) :=
  ((rs.map (fun e => CountGuardModes.cutoff a e.rule.guard)).max?).getD 0

def body (e : Entry P A) := PositiveBagOverlaps.lower e.rule.body
def need (e : Entry P A) : Bag A := (body e).1
def produce (e : Entry P A) : Bag A := (body e).2
def branch (e : Entry P A) (s : Bag A) : World P A := (e.dst,issue (body e) s)

theorem bound (rs : List (Entry P A)) (e : Entry P A) (mem : e ∈ rs) (a : A) :
    CountGuardModes.cutoff a e.rule.guard ≤ cap rs a :=
  List.le_max?_getD_of_mem (List.mem_map_of_mem mem)

theorem watches (rs : List (Entry P A)) (e : Entry P A) (mem : e ∈ rs) (a : A) (used : a ∈ e.rule.guard.keys) :
    a ∈ watch rs :=
  StableCountGuards.covered (laws rs) e.rule (List.mem_map_of_mem mem) a used

theorem fire {rs : List (Entry P A)} {e : Entry P A} (in_ : e ∈ rs) (s : Bag A)
    (guard : e.rule.guard.eval s.count = true) (enough : need e ≤ s) :
    Step rs (e.src,s) (branch e s) :=
  ⟨e,in_,rfl,rfl,guard,(PositiveBagOverlaps.runs_exact ..).mpr
    ⟨s-need e,(add_tsub_cancel_of_le enough).symm,rfl⟩⟩

/-- All watched counts at or above their thresholds must stay there.
There is no restriction on changes between the lower count modes. -/
def ClosedAbove (rs : List (Entry P A)) : Prop :=
  ∀ ⦃s t : World P A⦄, Step rs s t →
    ∀ a ∈ watch rs, cap rs a ≤ s.2.count a → cap rs a ≤ t.2.count a

def risk (rs : List (Entry P A)) (e : Entry P A) (a : A) :=
  cap rs a + (need e).count a

/-- A representative only has to supply the observed part of the
entry demand. The unobserved part of that demand can be added
without changing the truth of the guard or the tested count. -/
def safeBank (rs : List (Entry P A)) (e : Entry P A) (b : Bag A) : Bool :=
  if e.rule.guard.eval b.count && (watch rs).all (fun a => decide ((need e).count a ≤ b.count a)) then
    (watch rs).all fun a =>
      decide (cap rs a ≤ b.count a → cap rs a + (need e).count a ≤ b.count a + (produce e).count a)
  else true

def closed? (rs : List (Entry P A)) : Bool :=
  rs.all fun e => (banks (risk rs e) (watch rs)).all (safeBank rs e)

private theorem test_bank {rs : List (Entry P A)} {e : Entry P A} {b : Bag A}
    (checked : safeBank rs e b = true) (allowed : e.rule.guard.eval b.count = true)
    (sufficient : ∀ a ∈ watch rs, (need e).count a ≤ b.count a) (a : A) (mem : a ∈ watch rs)
    (high : cap rs a ≤ b.count a) :
    cap rs a + (need e).count a ≤ b.count a + (produce e).count a := by
  have enough : (watch rs).all (fun a => decide ((need e).count a ≤ b.count a)) = true :=
    List.all_eq_true.mpr (fun k here => decide_eq_true (sufficient k here))
  unfold safeBank at checked
  rw [allowed,enough] at checked
  have all : (watch rs).all (fun a =>
      decide (cap rs a ≤ b.count a → cap rs a + (need e).count a ≤ b.count a + (produce e).count a)) = true :=
    checked
  exact of_decide_eq_true (List.all_eq_true.mp all a mem) high

/-- The finite check is exact for this admission property. A count
that drops below the cutoff can have started no higher than the
cutoff plus the number taken. Other watched observations may be
clipped at their risk caps without changing guard truth. -/
theorem closed_exact (rs : List (Entry P A)) : closed? rs = true ↔ ClosedAbove rs := by
  constructor
  · intro checked s t step a watched_ high
    obtain ⟨e,inside,_,_,guard,move⟩ := step
    have effects := (counts_exact ..).mp ((PositiveBagOverlaps.runs_exact ..).mp move)
    let b := representative s.2.count (risk rs e) (watch rs)
    have nd : (watch rs).Nodup := List.nodup_dedup _
    have reads (j : A) (mem : j ∈ watch rs) :
        b.count j = clip (risk rs e) s.2.count j := representative_count _ _ _ nd j mem
    have preserves : e.rule.guard.eval b.count = true := by
      have clipEnough (j : A) : CountGuardModes.cutoff j e.rule.guard ≤ risk rs e j :=
        (bound rs e inside j).trans (Nat.le_add_right ..)
      rw [e.rule.guard.eval_congr (fun j mem => reads j (watches rs e inside j mem)),
        CountGuardModes.guard_clip _ _ _ clipEnough]
      exact guard
    have available (j : A) (mem : j ∈ watch rs) : (need e).count j ≤ b.count j := by
      rw [reads j mem]
      exact Nat.le_min.mpr ⟨by simpa only [need,body,Multiset.coe_count] using (effects j).1,
        Nat.le_add_left ..⟩
    have certified : safeBank rs e b = true :=
      List.all_eq_true.mp (List.all_eq_true.mp checked e inside) b (represented _ _ _)
    by_contra notHigh
    have amounts : t.2.count a + (need e).count a = s.2.count a + (produce e).count a := by
      simpa only [need,produce,body,Multiset.coe_count] using (effects a).2
    have actual : b.count a = s.2.count a := by
      rw [reads a watched_]
      change min (s.2.count a) (cap rs a + (need e).count a) = s.2.count a
      exact Nat.min_eq_left (by omega)
    have fits := test_bank certified preserves available a watched_ (actual.symm ▸ high)
    rw [actual] at fits
    omega
  · intro closed
    apply List.all_eq_true.mpr
    intro e inside
    apply List.all_eq_true.mpr
    intro b _
    unfold safeBank
    split
    · rename_i active
      obtain ⟨guard,available⟩ := Bool.and_eq_true_iff.mp active
      let start := b ⊔ need e
      have counts (a : A) (mem : a ∈ watch rs) : start.count a = b.count a := by
        have supplies : (need e).count a ≤ b.count a := of_decide_eq_true (List.all_eq_true.mp available a mem)
        change (b ∪ need e).count a = _
        rw [Multiset.count_union, max_eq_left supplies]
      have go : Step rs (e.src,start) (branch e start) :=
        fire inside start (guard ▸ e.rule.guard.eval_congr (fun a mem => counts a (watches rs e inside a mem))) le_sup_right
      apply List.all_eq_true.mpr
      intro a mem
      apply decide_eq_true
      intro high
      have nextHigh := closed go a mem ((counts a mem).symm ▸ high)
      -- Use the named branch's residual, not the identity of the
      -- existential step witness.
      have exact_ : StableCountGuards.contract (body e) start (branch e start).2 := by
        refine ⟨start-need e, (add_tsub_cancel_of_le (le_sup_right : need e ≤ start)).symm,rfl⟩
      have amount : (branch e start).2.count a + (need e).count a =
          start.count a + (produce e).count a := by
        simpa only [need,produce,body,Multiset.coe_count] using ((counts_exact ..).mp exact_ a).2
      rw [counts a mem] at amount
      change cap rs a ≤ (branch e start).2.count a at nextHigh
      omega
    · rfl

theorem crossing_witness {rs : List (Entry P A)} (declined : closed? rs = false) :
    ∃ (s t : World P A), Step rs s t ∧
      ∃ a ∈ watch rs, cap rs a ≤ s.2.count a ∧ t.2.count a < cap rs a := by
  classical
  have notClosed : ¬ClosedAbove rs := fun proof => by
    have yes := (closed_exact rs).mpr proof
    rw [declined] at yes
    contradiction
  unfold ClosedAbove at notClosed
  push Not at notClosed
  exact notClosed

/-- Counts in the frame are irrelevant if the guard cannot see them,
or the retained count has already reached its high region. -/
def Fits (rs : List (Entry P A)) (base frame : Bag A) :=
  ∀ a ∈ watch rs, frame.count a = 0 ∨ cap rs a ≤ base.count a

theorem guard_frame {rs : List (Entry P A)} {e : Entry P A} (mem : e ∈ rs) {base frame : Bag A}
    (ok : Fits rs base frame) : e.rule.guard.eval (base+frame).count = e.rule.guard.eval base.count := by
  have enough (a : A) : CountGuardModes.cutoff a e.rule.guard ≤ cap rs a := bound rs e mem a
  calc
    _ = e.rule.guard.eval (clip (cap rs) (base+frame).count) := (CountGuardModes.guard_clip _ _ _ enough).symm
    _ = e.rule.guard.eval (clip (cap rs) base.count) := by
      apply e.rule.guard.eval_congr
      intro a used
      rw [clip,clip,Multiset.count_add]
      rcases ok a (watches rs e mem a used) with empty | high
      · rw [empty,Nat.add_zero]
      · have alsoHigh : cap rs a ≤ base.count a + frame.count a := by omega
        rw [Nat.min_eq_right high,Nat.min_eq_right alsoHigh]
    _ = _ := CountGuardModes.guard_clip _ _ _ enough

theorem fits_next {rs : List (Entry P A)} (closed : ClosedAbove rs) {s t : World P A}
    (step : Step rs s t) {frame : Bag A} (ok : Fits rs s.2 frame) : Fits rs t.2 frame :=
  fun a mem => (ok a mem).imp_right (closed step a mem)

theorem frame_step {rs : List (Entry P A)} {s t : World P A} (move : Step rs s t) (frame : Bag A)
    (ok : Fits rs s.2 frame) : Step rs (extendData s frame) (extendData t frame) := by
  obtain ⟨e,mem,left,right,guard,go⟩ := move
  obtain ⟨rest,from_,to_⟩ := (PositiveBagOverlaps.runs_exact ..).mp go
  exact ⟨e,mem,left,right,(guard_frame mem ok).trans guard,
    (PositiveBagOverlaps.runs_exact ..).mpr ⟨rest+frame,
      by simp [extendData,from_,add_assoc],by simp [extendData,to_,add_assoc]⟩⟩

theorem frame_run {rs : List (Entry P A)} (closed : ClosedAbove rs) {s t : World P A}
    (run : ReflTransGen (Step rs) s t) (frame : Bag A) (ok : Fits rs s.2 frame) :
    ReflTransGen (Step rs) (extendData s frame) (extendData t frame) ∧ Fits rs t.2 frame := by
  induction run with
  | refl => exact ⟨.refl,ok⟩
  | tail _ step ih => exact ⟨ih.1.tail (frame_step step frame ih.2),fits_next closed step ih.2⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Counted.Cutoffs
