module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RuleTrees
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadRequests
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementEnumeration

/-!
# Finding a rule image in a formal telescope

A declaration can leave intermediate arguments or even the receiving
declaration implicit. Search for them in the telescope of the source
rule. At rank `k+1` each ordinary premise has its own search at rank
`k`. Choices at one premise cannot exhaust the rank of the next one.

The specification closes the receiving presentation under the ordinary
rules and well-formed structural tests whose operands have empty support.
A successful test on a particular instance cannot discharge an open one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual (Program)

namespace OpenSearch

variable {m : Nat} {B : Program} {Δ : Context m}
  {inputs : List (Goal B.root.judgments m)} {q : Goal B.root.judgments m}

theorem commonRank {α : Type*} (xs : List α) (test : α → Nat → Prop)
    (each : ∀ x ∈ xs, ∃ k, ∀ n ≥ k, test x n) :
    ∃ k, ∀ n ≥ k, ∀ x ∈ xs, test x n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨k,first⟩ := each a List.mem_cons_self
    obtain ⟨l,rest⟩ := ih fun x hx => each x (List.mem_cons_of_mem _ hx)
    refine ⟨max k l,fun n bound x h => ?_⟩
    obtain ⟨hk,hl⟩ := max_le_iff.mp bound
    rcases List.mem_cons.mp h with rfl | later
    · exact first n hk
    · exact rest n hl x later

/-- An operation on sets of open goals. The site and its arguments
determine the whole ordered list of premises. -/
def Instance (B : Program) (Δ : Context m)
    (known : Goal B.root.judgments m → Prop) (q : Goal B.root.judgments m) : Prop :=
  ∃ (i : B.root.Index) (args : Assignment (B.root.atIndex i).size m), ∃ ps,
    (B.root.atIndex i).conclusion.atSub args = q ∧
    Valid B.root.entry (slots (B.root.atIndex i).telescope Δ args) ∧
    rootRequests B.root i = some ps ∧ ∀ p ∈ ps, known (p.atSub args)

/-- Least set containing the hypotheses and closed under the declarations. -/
def Follows (B : Program) (Δ : Context m)
    (inputs : List (Goal B.root.judgments m)) (q : Goal B.root.judgments m) : Prop :=
  ∀ facts : Goal B.root.judgments m → Prop,
    (∀ p ∈ inputs, facts p) →
    (∀ p, Guard.fixedTest p → Valid B.root.entry (p.requirements Δ) → facts p) →
    (∀ p, Instance B Δ facts p → facts p) → facts q

theorem tree (derived : Follows B Δ inputs q) : RuleTree B Δ inputs q := by
  refine derived _ ?_ ?_ ?_
  · intro p present
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp present
    exact .input i
  · intro p fixed formed
    exact .guard p formed (fun Γ hs σ _ => Guard.fixedTest_at fixed Γ hs σ)
  · rintro p ⟨i,args,ps,rfl,fields,read,children⟩
    exact .use i args ps (rootRequests_sound read) ((slots_iff ..).mp fields).2 children

/-- Try one substitution, including parameters absent from the conclusion. -/
def fits (B : Program) (Δ : Context m) (rank : Nat)
    (known : Goal B.root.judgments m → Bool) (q : Goal B.root.judgments m)
    (use : Listing.RuleAt B.root m) : Bool :=
  let r := B.root.atIndex use.1
  decide (r.conclusion.atSub use.2 = q) &&
    (resolveChecks B.root.entry (slots r.telescope Δ use.2) rank).isSome &&
    (rootRequests B.root use.1).any fun ps => ps.all fun p => known (p.atSub use.2)

theorem fits_iff {k : Nat} {known : Goal B.root.judgments m → Bool}
    {i : B.root.Index} {args : Assignment (B.root.atIndex i).size m} :
    fits B Δ k known q ⟨i,args⟩ ↔ (B.root.atIndex i).conclusion.atSub args = q ∧
      (resolveChecks B.root.entry (slots (B.root.atIndex i).telescope Δ args) k).isSome ∧
      ∃ ps, rootRequests B.root i = some ps ∧ ∀ p ∈ ps, known (p.atSub args) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,List.all_eq_true,and_assoc]

theorem fits_tree {k : Nat} {known : Goal B.root.judgments m → Bool}
    {u : Listing.RuleAt B.root m} (ok : fits B Δ k known q u)
    (prior : ∀ p, known p → RuleTree B Δ inputs p) : RuleTree B Δ inputs q := by
  obtain ⟨i,args⟩ := u
  obtain ⟨rfl,formed,ps,read,children⟩ := fits_iff.mp ok
  obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp formed
  exact .use i args ps (rootRequests_sound read)
    ((slots_iff ..).mp ((replay_iff ..).mp ⟨e,resolves _ _ found⟩)).2
    (fun p h => prior _ (children p h))

/-- A rule with the same number of parameters can be tried in the
original slot order. All other substitutions remain in the listing.
The same formation test checks both sources of arguments. -/
def choices (B : Program) (m rank : Nat) : List (Listing.RuleAt B.root m) :=
  let matching : List (Listing.RuleAt B.root m) :=
    (List.finRange B.root.source.sites.length).filterMap fun i =>
      if h : (B.root.atIndex i).size = m then
        some ⟨i,fun j => .var (j.cast h)⟩
      else none
  matching ++ (List.range (rank+1)).filterMap (Listing.applications B.root m).atRank

theorem available (u : Listing.RuleAt B.root m) :
    ∃ k, ∀ n ≥ k, u ∈ choices B m n := by
  obtain ⟨k,seen⟩ := (Listing.applications B.root m).reaches u
  exact ⟨k,fun n le => List.mem_append_right _
    (List.mem_filterMap.mpr ⟨k,List.mem_range.mpr (by omega),seen⟩)⟩

def search (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m)) :
    Nat → Goal B.root.judgments m → Bool
  | 0, q => decide (q ∈ inputs)
  | k+1, q => decide (q ∈ inputs) ||
    (Guard.fixedTest q && (resolveChecks B.root.entry (q.requirements Δ) k).isSome ||
     (choices B m k).any (fits B Δ k (search B Δ inputs k) q))

theorem sound {rank : Nat} (ok : search B Δ inputs rank q) :
    Follows B Δ inputs q := by
  intro facts start literal closed
  induction rank generalizing q with
  | zero => exact start q (of_decide_eq_true ok)
  | succ k ih =>
    rw [search,Bool.or_eq_true] at ok
    rcases ok with given | later
    · exact start q (of_decide_eq_true given)
    rcases Bool.or_eq_true_iff.mp later with test | later
    · obtain ⟨fixed,ready⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp ready
      exact literal q fixed ((replay_iff ..).mp ⟨e,resolves _ _ found⟩)
    obtain ⟨⟨i,args⟩,_,hit⟩ := List.any_eq_true.mp later
    obtain ⟨eq,formed,ps,read,children⟩ := fits_iff.mp hit
    obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp formed
    exact closed q ⟨i,args,ps,eq,(replay_iff ..).mp ⟨e,resolves _ _ found⟩,read,
      fun p hp => ih (children p hp)⟩

theorem eventually_found (derived : Follows B Δ inputs q) :
    ∃ k, ∀ n ≥ k, search B Δ inputs n q := by
  refine derived (fun g => ∃ k, ∀ n ≥ k, search B Δ inputs n g) ?_ ?_ ?_
  · intro p inside
    exact ⟨0,fun n _ => by cases n <;> simp [search,inside]⟩
  · intro p fixed valid
    obtain ⟨k,ready⟩ := (resolves_iff ..).mp valid
    refine ⟨k+1,?_⟩
    rintro (_|n) le
    · omega
    obtain ⟨_,hit⟩ := ready n (by omega)
    simp [search,fixed,hit]
  · rintro p ⟨i,args,ps,rfl,typed,read,each⟩
    obtain ⟨a,children⟩ := commonRank ps (fun g n => search B Δ inputs n (g.atSub args)) each
    obtain ⟨b,forms⟩ := (resolves_iff ..).mp typed
    obtain ⟨j,code⟩ := available (B := B) (m := m) ⟨i,args⟩
    refine ⟨max j (max a b) + 1,?_⟩
    rintro (_|n) le
    · omega
    rw [search,Bool.or_eq_true,Bool.or_eq_true]
    obtain ⟨_,hit⟩ := forms n (by omega)
    right
    exact .inr (List.any_eq_true.mpr ⟨_,code n (by omega),fits_iff.mpr ⟨rfl,
      Option.isSome_iff_exists.mpr ⟨_,hit⟩,ps,read,children n (by omega)⟩⟩)

theorem search_iff :
    (∃ k, search B Δ inputs k q) ↔ Follows B Δ inputs q := by
  refine ⟨fun ⟨_,ok⟩ => sound ok,fun h => ?_⟩
  obtain ⟨k,works⟩ := eventually_found h
  exact ⟨k,works k le_rfl⟩

#print axioms search_iff
#print axioms tree

end OpenSearch

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
