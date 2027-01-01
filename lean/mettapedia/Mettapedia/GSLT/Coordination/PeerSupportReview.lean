module

public import Mettapedia.GSLT.Coordination.PeerSupport
public import Mathlib.Data.Finset.Card

/-!
# Reviewing together and reviewing from sources

A current proof grows one report at a time. An endorsement requires
the cited report to be established first. A local review can instead
inspect the prior reports of the group being reviewed. The comparison
is for one claim on one fixed graph.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.PeerSupport

open Mettapedia.GSLT.Dynamics.StoreReachability (Store Reach)

variable {H : Type} [DecidableEq H] {g : Store H} {members : Finset H} {i : H}

/-- One pending check is spent per report. No report can be used
as the premise of its own first validation. -/
inductive Checked (g : Store H) : Finset H → Prop
  | start : Checked g ∅
  | add {seen : Finset H} {i : H} (soFar : Checked g seen) (new : i ∉ seen)
      (bySource : g.root i ∨ ∃ j ∈ seen, g.pointsTo j i) :
      Checked g (insert i seen)

theorem Checked.grounded (plan : Checked g members) (inside : i ∈ members) : Reach g i := by
  induction plan generalizing i with
  | start => simp at inside
  | add _ _ h ih =>
    rcases Finset.mem_insert.mp inside with rfl|earlier
    · rcases h with direct|⟨j,prior,edge⟩
      · exact .root direct
      · exact .step (ih prior) edge
    · exact ih earlier

theorem Checked.extend (current : Checked g members) (live : Reach g i) :
    ∃ more, Checked g more ∧ members ⊆ more ∧ i ∈ more := by
  have add {seen : Finset H} (ok : Checked g seen) (more : members ⊆ seen)
      {i} (cause : g.root i ∨ ∃ j ∈ seen, g.pointsTo j i) :
      ∃ next, Checked g next ∧ members ⊆ next ∧ i ∈ next := by
    by_cases present : i ∈ seen
    · exact ⟨_,ok,more,present⟩
    · exact ⟨_,.add ok present cause,more.trans (Finset.subset_insert ..),Finset.mem_insert_self ..⟩
  induction live with
  | root direct => exact add current (Finset.Subset.refl _) (.inl direct)
  | step _ edge ih =>
    obtain ⟨seen,ok,more,prior⟩ := ih
    exact add ok more (.inr ⟨_,prior,edge⟩)

theorem checked_iff (g : Store H) (electorate : Finset H) :
    (∃ members, Checked g members ∧ electorate ⊆ members) ↔
      ∀ i ∈ electorate, Reach g i := by
  constructor
  · rintro ⟨_,ok,more⟩ _ hi
    exact ok.grounded (more hi)
  · induction electorate using Finset.induction_on with
    | empty => exact fun _ => ⟨_,.start,Finset.empty_subset _⟩
    | @insert i voters _ ih =>
      intro all
      obtain ⟨seen,ok,more⟩ := ih (fun x hx => all x (Finset.mem_insert_of_mem hx))
      obtain ⟨next,plan,larger,added⟩ := ok.extend (all i (Finset.mem_insert_self ..))
      exact ⟨next,plan,Finset.insert_subset_iff.mpr ⟨added,more.trans larger⟩⟩

namespace Two

/-- Alice is false, Bob is true. Bob can cite Alice. The extra
edge allows Alice to cite Bob. Only Alice has a direct source. -/
def network (back source : Bool) : Store Bool where
  root i := i = false ∧ source = true
  pointsTo j i := (j = false ∧ i = true) ∨ (back = true ∧ j = true ∧ i = false)

def accepts (cached back source : Bool) : Prop :=
  let g := network back source
  if cached then ∃ kept, Local g kept ∧ ∀ i, kept i
  else ∃ seen, Checked g seen ∧ ∀ i, i ∈ seen

theorem direct (back : Bool) (i : Bool) : Reach (network back true) i := by
  have a : Reach (network back true) false := .root ⟨rfl,rfl⟩
  cases i
  · exact a
  · exact .step a (.inl ⟨rfl,rfl⟩)

theorem no_source (back : Bool) (i : Bool) : ¬ Reach (network back false) i := by
  intro h
  induction h with
  | root h => exact Bool.false_ne_true h.2
  | step _ _ ih => exact ih

theorem square (cached back source : Bool) :
    accepts cached back source ↔ source = true ∨ (cached = true ∧ back = true) := by
  cases source with
  | true =>
    refine iff_of_true ?_ (.inl rfl)
    cases cached with
    | true => exact ⟨_,grounded _,direct back⟩
    | false =>
      obtain ⟨seen,ok,every⟩ := (checked_iff (network back true) Finset.univ).mpr
        (fun i _ => direct _ i)
      exact ⟨_,ok,fun i => every (Finset.mem_univ i)⟩
  | false =>
    cases cached with
    | false =>
      refine iff_of_false ?_ (by simp)
      rintro ⟨seen,ok,every⟩
      exact no_source back false (ok.grounded (every false))
    | true =>
      constructor
      · rintro ⟨kept,ok,every⟩
        rcases ok false (every false) with direct|⟨j,_,edge⟩
        · exact .inl direct.2
        · rcases edge with bad|valid
          · cases bad.2
          · exact .inr ⟨rfl,valid.1⟩
      · rintro (impossible|⟨_,backward⟩)
        · cases impossible
        · subst back
          refine ⟨_,allowed _,?_⟩
          intro i
          have ba : (network true false).pointsTo true false := .inr ⟨rfl,rfl,rfl⟩
          have ab : (network true false).pointsTo false true := .inl ⟨rfl,rfl⟩
          right
          cases i
          · exact ⟨false,.tail (.single ab) ba,.refl⟩
          · exact ⟨true,.tail (.single ba) ab,.refl⟩

end Two


/-! Any number of distinct reports can depend on the same pair of
ungrounded citations. Each reporter cites just one other reporter,
and neither of the two distinguished reporters cites itself. -/
namespace Echo

variable (a b : H)

def cites (i : H) := if i = a then b else a

def network : Store H where
  root i := i ∈ (∅ : Finset H)
  pointsTo j i := j = cites a b i

theorem distinct (different : a ≠ b) (i : H) : ¬ (network a b).pointsTo i i := by
  by_cases same : i = a
  · subst i; simp [network,cites,different]
  · simp [network,cites,same]

theorem sole (i : H) : ∃! j, (network a b).pointsTo j i :=
  ⟨_,rfl,fun _ h => h⟩

theorem unsupported (i : H) : ¬ Reach (network a b) i := by
  intro path
  induction path with
  | root miss => exact Finset.notMem_empty _ miss
  | step _ _ ih => exact ih

theorem all_sign [Fintype H] :
    Local (network a b) (· ∈ (Finset.univ : Finset H)) := by
  intro i _
  exact .inr ⟨cites a b i, Finset.mem_univ _,rfl⟩

/-- Even unanimous local approval need not yield one grounded report. -/
theorem unanimous [Fintype H] (different : a ≠ b) :
    (∀ i, ¬ (network a b).pointsTo i i) ∧
    Local (network a b) (· ∈ (Finset.univ : Finset H)) ∧
    ∀ seen, Checked (network a b) seen → seen = ∅ := by
  refine ⟨distinct a b different, all_sign a b,?_⟩
  intro seen plan
  exact Finset.eq_empty_iff_forall_notMem.mpr fun i mem =>
    unsupported a b i (plan.grounded mem)

end Echo

end Mettapedia.GSLT.Coordination.PeerSupport
