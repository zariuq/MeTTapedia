module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMergeOptimal

/-! # The counted cost of visiting all requested states
A per-value tariff is charged once per actual occurrence write, while the
ledger itself visits just the aligned keys. If each intermediate bag is
observable, optimizing one transition at a time is also optimal for the
whole itinerary. Coalescing across an unobserved intermediate state is a
different contract. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionVisitCost
open ProjectionMoveCost (Op run removes adds cost tariff)
open ProjectionMerge (align contents Form Row ordered)
open ProjectionMergeOptimal (units expand)
variable {A : Type} [LinearOrder A]

def price (add remove : A → Nat) (rs : List (Row A)) :=
  (rs.map fun r => (r.new_-r.old) * add r.atom + (r.old-r.new_) * remove r.atom).sum

omit [LinearOrder A] in
private theorem append_cost (add remove : A → Nat) (x y : List (Op A)) :
    cost add remove (x++y) = cost add remove x + cost add remove y := by
  simp [cost,tariff,adds,removes,List.filterMap_append,List.map_append,List.sum_append]; omega

omit [LinearOrder A] in
theorem price_exact (add remove : A → Nat) (rs : List (Row A)) : price add remove rs = cost add remove (expand rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change _ = cost add remove (units r++expand rs)
    rw [append_cost,← ih]; unfold price; simp [cost,tariff,units,adds,removes]

/-- Intersection measures exactly the writes avoided relative to removing
every old occurrence and adding every new one, under the same interface.
This is not a comparison with an O(1) root swap or bulk table replacement. -/
theorem clear_refill_gap (xs ys : Form A) (sx : ordered xs) (sy : ordered ys) (add remove : A → Nat) :
    tariff remove (contents xs) + tariff add (contents ys) =
      price add remove (align xs ys) +
        tariff remove (contents xs ∩ contents ys) + tariff add (contents xs ∩ contents ys) := by
  obtain ⟨rm,ins⟩ := ProjectionMergeOptimal.writes xs ys sx sy
  rw [price_exact,cost,rm,ins]
  have one (w : A → Nat) (s t : Multiset A) : tariff w s = tariff w (s-t)+tariff w (s ∩ t) := by
    conv_lhs => rw [← Multiset.sub_add_inter s t]
    simp [tariff]
  have l := one remove (contents xs) (contents ys)
  have r := one add (contents ys) (contents xs)
  rw [Multiset.inter_comm (contents ys)] at r; omega

def itinerary (add remove : A → Nat) (s : Form A) : List (Form A) → Nat
  | [] => 0
  | dest::more => price add remove (align s dest) + itinerary add remove dest more

/-- A competitor actually reaches every named intermediate bag using its
own list of operations, not just the same last endpoint. -/
inductive Visits : Form A → List (Form A) → List (List (Op A)) → Prop
  | done (s) : Visits s [] []
  | next {src dst later es steps} : run (contents src) es = some (contents dst) →
      Visits dst later steps → Visits src (dst::later) (es::steps)

def segments (src : Form A) : List (Form A) → List (List (Op A))
  | [] => []
  | dst::rest => expand (align src dst)::segments dst rest

theorem realizes (src : Form A) (xs : List (Form A)) : Visits src xs (segments src xs) := by
  induction xs generalizing src with
  | nil => exact .done _
  | cons x xs ih => exact .next (ProjectionMergeOptimal.run_merge ..) (ih x)

theorem minimum (add remove : A → Nat) {s : Form A} {targets : List (Form A)} {competing : List (List (Op A))}
    (real : Visits s targets competing) (sorted : ∀ t ∈ s::targets, ordered t) :
    itinerary add remove s targets ≤ (competing.map (cost add remove)).sum := by
  induction real with
  | done => exact le_rfl
  | @next src dst later es steps hit more ih =>
    have segmentBound := ProjectionMergeOptimal.optimal src dst (sorted _ (.head _)) (sorted _ (.tail _ (.head _))) hit add remove
    have tail := ih (fun t h => sorted t (.tail _ h))
    rw [← price_exact] at segmentBound
    exact Nat.add_le_add segmentBound tail

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionVisitCost
