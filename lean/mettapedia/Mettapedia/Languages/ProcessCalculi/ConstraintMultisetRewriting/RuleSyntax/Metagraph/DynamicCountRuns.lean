module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedOverlapCheck

/-! # Exact order-independence for one input with changing count guards
When the program-wide balance check declines, the rules still execute.
A decreasing additive rank gives a complete exploration from the actual
input. Guards are read afresh at every firing. Two different reached
normal bags are a reproducible counterexample, not a budget timeout. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.DynamicCountRuns
open StableCountRuns (Law Bag Full)
open Mettapedia.Logic.Relation (IsNormal exists_normalForm_of_acc)
open Relation
variable {A : Type} [DecidableEq A]

def next (rs : List (Law A)) (s : Bag A) :=
  GroundBagConfluence.next ((rs.filter (fun r => r.guard.eval s.count)).map (fun r => PositiveBagOverlaps.lower r.body)) s

theorem next_exact (rs : List (Law A)) (s t : Bag A) : t ∈ next rs s ↔ Full rs s t := by
  rw [next,GroundBagConfluence.next_exact]
  constructor
  · rintro ⟨_,mem,rest,h1,h2⟩
    obtain ⟨r,active,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hr,guard⟩ := List.mem_filter.mp active
    exact ⟨r,hr,guard,(PositiveBagOverlaps.runs_exact ..).mpr ⟨rest,h1,h2⟩⟩
  · rintro ⟨r,hr,guard,step⟩
    exact ⟨_,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,guard⟩,rfl⟩,(PositiveBagOverlaps.runs_exact ..).mp step⟩

def ranked (w : A → Nat) (rs : List (Law A)) := PositiveBagOverlaps.ranked w (rs.map (·.body))

theorem falls {rs : List (Law A)} {w : A → Nat} (ok : ranked w rs = true) {s t : Bag A}
    (h : Full rs s t) : GroundBagConfluence.score w t < GroundBagConfluence.score w s := by
  rcases h with ⟨r,hr,_,step⟩
  apply GroundBagConfluence.reduces_score ((PositiveBagOverlaps.ranks_agree ..).trans ok)
  exact (PositiveBagOverlaps.step_exact ..).mp ⟨r.body,List.mem_map.mpr ⟨r,hr,rfl⟩,step⟩

theorem accessible {rs : List (Law A)} {w : A → Nat} (ok : ranked w rs = true) (s : Bag A) :
    Acc (fun y x => Full rs x y) s := (Subrelation.wf (fun h => falls ok h) (measure (GroundBagConfluence.score w)).wf).apply s

/-- At zero budget an active state contributes no *terminal* results.
It is not reported as a final bag. -/
def terminals (rs : List (Law A)) : Nat → Bag A → List (Bag A)
  | 0,s => if (next rs s).isEmpty then [s] else []
  | n+1,s => if (next rs s).isEmpty then [s] else (next rs s).flatMap (terminals rs n)

private theorem stopped (rs : List (Law A)) (s : Bag A) :
    (next rs s).isEmpty = true ↔ IsNormal (Full rs) s := by
  rw [List.isEmpty_iff]
  constructor
  · intro no t step; have mem := (next_exact ..).mpr step; simp [no] at mem
  · intro no; apply List.eq_nil_iff_forall_not_mem.mpr; intro t mem; exact no t ((next_exact ..).mp mem)

theorem terminals_sound {rs : List (Law A)} (n : Nat) (s t : Bag A) (hit : t ∈ terminals rs n s) :
    ReflTransGen (Full rs) s t ∧ IsNormal (Full rs) t := by
  induction n generalizing s with
  | zero =>
    unfold terminals at hit; split at hit
    · obtain rfl := List.mem_singleton.mp hit; exact ⟨.refl,(stopped ..).mp ‹_›⟩
    · cases hit
  | succ n ih =>
    unfold terminals at hit; split at hit
    · obtain rfl := List.mem_singleton.mp hit; exact ⟨.refl,(stopped ..).mp ‹_›⟩
    · obtain ⟨u,first,more⟩ := List.mem_flatMap.mp hit
      obtain ⟨tail,normal⟩ := ih u more; exact ⟨.head ((next_exact ..).mp first) tail,normal⟩

theorem terminals_complete {rs : List (Law A)} {w : A → Nat} (ok : ranked w rs = true) (n : Nat)
    (s t : Bag A) (bound : GroundBagConfluence.score w s ≤ n) (run : ReflTransGen (Full rs) s t)
    (normal : IsNormal (Full rs) t) : t ∈ terminals rs n s := by
  induction n generalizing s with
  | zero =>
    rcases run.cases_head with rfl|⟨u,step,_⟩
    · simp [terminals,(stopped ..).mpr normal]
    · have h := falls ok step; omega
  | succ n ih =>
    rcases run.cases_head with rfl|⟨u,step,tail⟩
    · simp [terminals,(stopped ..).mpr normal]
    · have h := falls ok step
      have active : (next rs s).isEmpty = false := Bool.eq_false_iff.mpr (fun z => (stopped ..).mp z _ step)
      simp only [terminals,active,Bool.false_eq_true,ite_false,List.mem_flatMap]
      exact ⟨u,(next_exact ..).mpr step,ih u (by omega) tail⟩

def finals (w : A → Nat) (rs : List (Law A)) (s : Bag A) := terminals rs (GroundBagConfluence.score w s) s
theorem finals_exact {rs : List (Law A)} {w : A → Nat} (ok : ranked w rs = true) (s t : Bag A) :
    t ∈ finals w rs s ↔ ReflTransGen (Full rs) s t ∧ IsNormal (Full rs) t :=
  ⟨fun h => terminals_sound _ _ _ h,fun ⟨run,norm⟩ => terminals_complete ok _ s t (by rfl) run norm⟩

def JoinsFrom (rs : List (Law A)) (s : Bag A) : Prop :=
  ∀ l r, ReflTransGen (Full rs) s l → ReflTransGen (Full rs) s r → Join (ReflTransGen (Full rs)) l r

theorem unique_normal_iff {rs : List (Law A)} {w : A → Nat} (ok : ranked w rs = true) (s : Bag A) :
    (∀ x ∈ finals w rs s, ∀ y ∈ finals w rs s, x = y) ↔ JoinsFrom rs s := by
  constructor
  · intro all l r left right
    obtain ⟨a,la,an⟩ := exists_normalForm_of_acc (accessible ok l)
    obtain ⟨b,rb,bn⟩ := exists_normalForm_of_acc (accessible ok r)
    obtain rfl := all _ ((finals_exact ok ..).mpr ⟨left.trans la,an⟩) _ ((finals_exact ok ..).mpr ⟨right.trans rb,bn⟩)
    exact ⟨_,la,rb⟩
  · intro join x hx y hy
    obtain ⟨xs,xn⟩ := (finals_exact ok ..).mp hx
    obtain ⟨ys,yn⟩ := (finals_exact ok ..).mp hy
    obtain ⟨z,xz,yz⟩ := join _ _ xs ys
    exact (xn.reflTransGen_eq xz).symm.trans (yn.reflTransGen_eq yz)

inductive Verdict (A : Type) where
  | unranked
  | unique (target : Bag A)
  | disagree (left right : Bag A)
  deriving DecidableEq

theorem inhabitedFinals {rs : List (Law A)} {w : A → Nat} (ok : ranked w rs = true) (s : Bag A) : finals w rs s ≠ [] := by
  obtain ⟨t,run,normal⟩ := exists_normalForm_of_acc (accessible ok s)
  intro no
  have mem := (finals_exact ok ..).mpr ⟨run,normal⟩
  simp [no] at mem

def diagnose (w : A → Nat) (rs : List (Law A)) (s : Bag A) : Verdict A :=
  if ok : ranked w rs = true then
    let ns := finals w rs s
    let first := ns.head (inhabitedFinals ok s)
    match ns.find? (fun x => decide (x ≠ first)) with
    | none => .unique first
    | some other => .disagree first other
  else .unranked

theorem unique_result {w : A → Nat} {rs : List (Law A)} {s t : Bag A} (ok : ranked w rs = true) :
    diagnose w rs s = .unique t ↔ JoinsFrom rs s ∧ t ∈ finals w rs s := by
  let ns := finals w rs s
  let first := ns.head (inhabitedFinals ok s)
  have present : first ∈ ns := List.head_mem _
  rw [← unique_normal_iff ok]
  simp only [diagnose,ok,↓reduceDIte]
  change (match ns.find? (fun x => decide (x ≠ first)) with
    | none => Verdict.unique first | some other => Verdict.disagree first other) = .unique t ↔ _
  cases found : ns.find? (fun x => decide (x ≠ first)) with
  | none =>
    have same : ∀ x ∈ ns, x = first := by simpa using List.find?_eq_none.mp found
    simp only [Verdict.unique.injEq]
    exact ⟨fun eq => ⟨fun x hx y hy => (same x hx).trans (same y hy).symm,eq ▸ present⟩,fun h => h.1 _ present _ h.2⟩
  | some other =>
    simp only [reduceCtorEq,false_iff]
    intro h
    have ne : other ≠ first := by simpa using List.find?_some found
    exact ne (h.1 _ (List.mem_of_find?_eq_some found) _ present)

theorem disagreement {w : A → Nat} {rs : List (Law A)} {s a b : Bag A} (h : diagnose w rs s = .disagree a b) :
    a ≠ b ∧ ReflTransGen (Full rs) s a ∧ IsNormal (Full rs) a ∧ ReflTransGen (Full rs) s b ∧ IsNormal (Full rs) b := by
  unfold diagnose at h; split at h
  · rename_i ok
    dsimp only at h
    split at h
    · contradiction
    · rename_i other found
      cases h
      have fa := (finals_exact ok ..).mp (List.head_mem (inhabitedFinals ok s))
      have fb := (finals_exact ok ..).mp (List.mem_of_find?_eq_some found)
      have ne := List.find?_some found
      exact ⟨Ne.symm (by simpa using ne),fa.1,fa.2,fb.1,fb.2⟩
  · contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.DynamicCountRuns
