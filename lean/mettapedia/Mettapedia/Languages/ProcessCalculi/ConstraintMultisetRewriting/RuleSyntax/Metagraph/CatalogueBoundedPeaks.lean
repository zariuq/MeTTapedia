module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueGuardCutoffs

/-!
# Bounded critical peaks without bounding the store

At a competing pair, keep the minimum data demand and one clipped
guard inventory. Any omitted watched occurrences are already beyond
the last distinction the guards can see; the certified high region
keeps them invisible throughout a joining path. Unwatched data
remain unbounded. Only entries in the same catalogue can compete.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Counted.BoundedPeaks

open GroundBagConfluence (Bag minimum issue)
open CountGuardModes (banks representative represented representative_count representative_le clip)
open Mettapedia.Logic.Relation (Confluent IsNormal confluent_of_accessible_forks exists_normalForm_of_acc)
open _root_.Relation
open Cutoffs
variable {P A : Type} [DecidableEq A]

def seed (u v : Entry P A) (bank : Bag A) : Bag A := minimum (body u) (body v) ⊔ bank

theorem cover (rs : List (Entry P A)) (u v : Entry P A) (s : Bag A)
    (needsU : need u ≤ s) (needsV : need v ≤ s) :
    ∃ b ∈ banks (cap rs) (watch rs), ∃ frame,
      s = seed u v b + frame ∧ Fits rs (seed u v b) frame := by
  let b := representative s.count (cap rs) (watch rs)
  have nd : (watch rs).Nodup := List.nodup_dedup _
  have small : seed u v b ≤ s := sup_le (sup_le needsU needsV) (representative_le _ _ _ nd)
  obtain ⟨frame,eq⟩ := Multiset.le_iff_exists_add.mp small
  refine ⟨b,represented _ _ _,frame,eq,?_⟩
  intro a used
  by_cases high : cap rs a ≤ (seed u v b).count a
  · exact .inr high
  · left
    have old := congrArg (Multiset.count a) eq
    rw [Multiset.count_add] at old
    have lower : b.count a ≤ (seed u v b).count a :=
      Multiset.le_iff_count.mp (le_sup_right : b ≤ seed u v b) a
    rw [representative_count _ _ _ nd a used] at lower
    change min (s.count a) (cap rs a) ≤ (seed u v b).count a at lower
    omega

private theorem need_left (u v : Entry P A) (b : Bag A) : need u ≤ seed u v b :=
  le_sup_left.trans le_sup_left

private theorem need_right (u v : Entry P A) (b : Bag A) : need v ≤ seed u v b :=
  le_sup_right.trans le_sup_left

private theorem branch_actual {r : Entry P A} {s t : World P A}
    (phase : t.1=r.dst) (go : PositiveBagOverlaps.Runs r.rule.body s.2 t.2) : t = Cutoffs.branch r s.2 := by
  obtain ⟨res,before,after⟩ := (PositiveBagOverlaps.runs_exact ..).mp go
  apply Prod.ext phase
  change t.2 = issue (body r) s.2
  rw [before,after]
  simp [issue,body]

private theorem branch_frame {e : Entry P A} {s : Bag A} (enough : need e ≤ s) (frame : Bag A) :
    Cutoffs.branch e (s+frame) = extendData (Cutoffs.branch e s) frame := by
  obtain ⟨rest,padding⟩ := Multiset.le_iff_exists_add.mp enough
  apply Prod.ext
  · rfl
  · change issue (body e) (s+frame) = issue (body e) s+frame
    rw [padding]
    simp [issue,need,add_assoc]

def SeedJoins (rs : List (Entry P A)) :=
  ∀ u ∈ rs, ∀ v ∈ rs, u.src=v.src →
    ∀ b ∈ banks (cap rs) (watch rs),
      u.rule.guard.eval (seed u v b).count = true →
      v.rule.guard.eval (seed u v b).count = true →
      Join (ReflTransGen (Step rs)) (Cutoffs.branch u (seed u v b)) (Cutoffs.branch v (seed u v b))

theorem all_seeds {rs : List (Entry P A)} (confluent : Confluent (Step rs)) : SeedJoins rs := by
  intro u hu v hv phase b _ gu gv
  exact confluent (u.src,seed u v b) _ _
    (.single (fire hu _ gu (need_left ..)))
    (.single (phase.symm ▸ fire hv _ gv (need_right ..)))

theorem lift_fork {rs : List (Entry P A)} (closed : ClosedAbove rs)
    (checked : SeedJoins rs) (s x y : World P A)
    (left : Step rs s x) (right : Step rs s y) : Join (ReflTransGen (Step rs)) x y := by
  obtain ⟨u,hu,fromU,dstU,guardU,moveU⟩ := left
  obtain ⟨v,hv,fromV,dstV,guardV,moveV⟩ := right
  have enough (e : Entry P A) (t : World P A) (fire_ : PositiveBagOverlaps.Runs e.rule.body s.2 t.2) :
      need e ≤ s.2 := by
    obtain ⟨z,source,_⟩ := (PositiveBagOverlaps.runs_exact ..).mp fire_
    exact Multiset.le_iff_exists_add.mpr ⟨z,source⟩
  obtain ⟨b,bmem,frame,hbag,fits⟩ := cover rs u v s.2 (enough u x moveU) (enough v y moveV)
  let core := seed u v b
  have coreU : u.rule.guard.eval core.count = true :=
    (guard_frame hu fits).symm.trans (hbag ▸ guardU)
  have coreV : v.rule.guard.eval core.count = true :=
    (guard_frame hv fits).symm.trans (hbag ▸ guardV)
  obtain ⟨target,ul,vr⟩ := checked u hu v hv (fromU.symm.trans fromV) b bmem coreU coreV
  have fitU := fits_next closed (fire hu core coreU (need_left ..)) fits
  have fitV := fits_next closed (fire hv core coreV (need_right ..)) fits
  have xEq : x = extendData (Cutoffs.branch u core) frame :=
    (branch_actual dstU moveU).trans ((congrArg (Cutoffs.branch u) hbag).trans (branch_frame (need_left ..) frame))
  have yEq : y = extendData (Cutoffs.branch v core) frame :=
    (branch_actual dstV moveV).trans ((congrArg (Cutoffs.branch v) hbag).trans (branch_frame (need_right ..) frame))
  obtain ⟨afterU,_⟩ := Cutoffs.frame_run closed ul frame fitU
  obtain ⟨afterV,_⟩ := Cutoffs.frame_run closed vr frame fitV
  rw [← xEq] at afterU
  rw [← yEq] at afterV
  exact ⟨extendData target frame,afterU,afterV⟩

variable [DecidableEq P]

theorem accessible {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ranked : rank p w rs = true) (s : World P A) : Acc (fun y x => Step rs x y) s := by
  apply (Subrelation.wf ?_ (measure (fun t : World P A => GroundBagConfluence.score (Sum.elim p w) (packWorld t))).wf).apply
  intro x y step
  exact DynamicCountRuns.falls ranked ((original rs y _).mpr ⟨x,step,rfl⟩)

theorem confluence_iff {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ranked : rank p w rs = true) (closed : ClosedAbove rs) :
    Confluent (Step rs) ↔ SeedJoins rs :=
  ⟨all_seeds,fun checked => confluent_of_accessible_forks (accessible ranked) (lift_fork closed checked)⟩

def normalJoins (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) (x y : World P A) : Bool :=
  let finals z := DynamicCountRuns.finals (Sum.elim p w) (rs.map compile) (packWorld z)
  (finals x).any (fun b => decide (b ∈ finals y))

theorem normalJoins_exact {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ranked : rank p w rs = true) (x y : World P A) :
    normalJoins p w rs x y = true ↔ Join (ReflTransGen (Step rs)) x y := by
  let embed := embedding rs
  constructor
  · intro yes
    simp only [normalJoins,List.any_eq_true,decide_eq_true_eq] at yes
    obtain ⟨b,atX,atY⟩ := yes
    obtain ⟨u,l,ul⟩ := (embed.reach_iff ..).mp ((DynamicCountRuns.finals_exact ranked _ _).mp atX).1
    obtain ⟨v,r,vr⟩ := (embed.reach_iff ..).mp ((DynamicCountRuns.finals_exact ranked _ _).mp atY).1
    exact ⟨u,l,(embed.injective (vr.trans ul.symm)) ▸ r⟩
  · rintro ⟨z,left,right⟩
    obtain ⟨end_,path,normal⟩ := exists_normalForm_of_acc (DynamicCountRuns.accessible ranked (packWorld z))
    have l := (embed.reach_iff ..).mpr ⟨z,left,rfl⟩
    have r := (embed.reach_iff ..).mpr ⟨z,right,rfl⟩
    exact List.any_eq_true.mpr ⟨end_,(DynamicCountRuns.finals_exact ranked _ _).mpr ⟨l.trans path,normal⟩,
      decide_eq_true ((DynamicCountRuns.finals_exact ranked _ _).mpr ⟨r.trans path,normal⟩)⟩

def pair (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) (u v : Entry P A) : Bool :=
  (banks (cap rs) (watch rs)).all fun bank =>
    let core := seed u v bank
    if u.rule.guard.eval core.count && v.rule.guard.eval core.count then
      normalJoins p w rs (Cutoffs.branch u core) (Cutoffs.branch v core)
    else true

theorem pair_exact {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ranked : rank p w rs = true) (u v : Entry P A) :
    pair p w rs u v = true ↔
      ∀ bank ∈ banks (cap rs) (watch rs),
        u.rule.guard.eval (seed u v bank).count = true →
        v.rule.guard.eval (seed u v bank).count = true →
        Join (ReflTransGen (Step rs)) (Cutoffs.branch u (seed u v bank)) (Cutoffs.branch v (seed u v bank)) := by
  unfold pair
  rw [List.all_eq_true]
  apply forall₂_congr
  intro bank _
  dsimp only
  constructor
  · intro yes uOK vOK
    exact (normalJoins_exact ranked _ _).mp (by simpa only [uOK,vOK,Bool.and_self,ite_true] using yes)
  · intro joins
    split
    · rename_i active
      have ⟨uOK,vOK⟩ := Bool.and_eq_true_iff.mp active
      exact (normalJoins_exact ranked _ _).mpr (joins uOK vOK)
    · rfl

def sources (rs : List (Entry P A)) := (rs.map Entry.src).eraseDups
def atSource (rs : List (Entry P A)) (k : P) := rs.filter (fun e => e.src == k)

theorem pair_self {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ranked : rank p w rs = true) (u : Entry P A) : pair p w rs u u = true :=
  (pair_exact ranked u u).mpr (fun _ _ _ _ => ⟨_,.refl,.refl⟩)

theorem pair_reverse {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ranked : rank p w rs = true) (u v : Entry P A) (checked : pair p w rs u v = true) :
    pair p w rs v u = true := by
  apply (pair_exact ranked v u).mpr
  intro b mem
  have same : seed v u b = seed u v b := by
    unfold seed minimum
    rw [sup_comm ((body v).1 : Bag A) ((body u).1 : Bag A)]
  rw [same]
  intro gv gu
  obtain ⟨t,l,r⟩ := (pair_exact ranked u v).mp checked b mem gu gv
  exact ⟨t,r,l⟩

/-- Only one orientation of each pair of clause positions with the
same source is queried. An unsafe cap or a failed ranking declines
the check; it is not in itself a confluence counterexample. -/
def check (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) : Bool :=
  rank p w rs && closed? rs &&
    (sources rs).all (fun k => BagConfluenceEdits.visit (pair p w rs) [] (atSource rs k))

theorem check_exact (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) :
    check p w rs = true ↔ rank p w rs = true ∧ ClosedAbove rs ∧ Confluent (Step rs) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,closed_exact]
  constructor
  · rintro ⟨⟨ranked,closed⟩,checks⟩
    refine ⟨ranked,closed,(confluence_iff ranked closed).mpr ?_⟩
    intro u hu v hv phase b bank gu gv
    have k : u.src ∈ sources rs := by simp [sources]; exact ⟨u,hu,rfl⟩
    have checked := (BagConfluenceEdits.visit_fresh_iff _ (pair_self ranked) (pair_reverse ranked) _).mp
      (checks u.src k)
    exact (pair_exact ranked u v).mp (checked u (by simp [atSource,hu]) v (by simp [atSource,hv,phase])) b bank gu gv
  · rintro ⟨ranked,closed,conf⟩
    refine ⟨⟨ranked,closed⟩,fun k _ => (BagConfluenceEdits.visit_fresh_iff
      _ (pair_self ranked) (pair_reverse ranked) _).mpr ?_⟩
    intro u hu v hv
    have ⟨insideU,atU⟩ : u ∈ rs ∧ u.src = k := by simpa [atSource] using hu
    have ⟨insideV,atV⟩ : v ∈ rs ∧ v.src = k := by simpa [atSource] using hv
    exact (pair_exact ranked u v).mpr (all_seeds conf u insideU v insideV (atU.trans atV.symm))

/-- Once both admission gates pass, a rejection has a finite
critical witness in the enumerated guarded inventory. -/
theorem failed_peak {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ranked : rank p w rs = true) (closed : ClosedAbove rs) (failed : check p w rs = false) :
    ∃ u ∈ rs, ∃ v ∈ rs, u.src=v.src ∧
      ∃ b ∈ banks (cap rs) (watch rs),
        u.rule.guard.eval (seed u v b).count = true ∧
        v.rule.guard.eval (seed u v b).count = true ∧
        ¬Join (ReflTransGen (Step rs)) (Cutoffs.branch u (seed u v b)) (Cutoffs.branch v (seed u v b)) := by
  classical
  have bad : ¬SeedJoins rs := fun all_ => by
    have yes := (check_exact p w rs).mpr ⟨ranked,closed,(confluence_iff ranked closed).mpr all_⟩
    rw [failed] at yes
    contradiction
  unfold SeedJoins at bad
  push Not at bad
  exact bad

theorem failed_distinct_normals {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ranked : rank p w rs = true) (closed : ClosedAbove rs) (failed : check p w rs = false) :
    ∃ source left right, left ≠ right ∧
      ReflTransGen (Step rs) source left ∧ IsNormal (Step rs) left ∧
      ReflTransGen (Step rs) source right ∧ IsNormal (Step rs) right := by
  obtain ⟨u,hu,v,hv,phase,b,_,gu,gv,apart⟩ := failed_peak ranked closed failed
  let core := seed u v b
  obtain ⟨left,l,stopL⟩ := exists_normalForm_of_acc (accessible ranked (Cutoffs.branch u core))
  obtain ⟨right,r,stopR⟩ := exists_normalForm_of_acc (accessible ranked (Cutoffs.branch v core))
  have entryL := fire hu core gu (need_left ..)
  have entryR := fire hv core gv (need_right ..)
  refine ⟨(u.src,core),left,right,?_,.head entryL l,stopL,.head (phase.symm ▸ entryR) r,stopR⟩
  intro same
  exact apart ⟨right,same ▸ l,r⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Counted.BoundedPeaks
