module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionVisitCost
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixCost

/-! # Price preparation, projection writes and probes together
For one known batch, compare scanning the authoritative occurrences with
maintaining a single counted projection and using the cheaper eligible
access path at each probe. Only candidate tests are avoided by the key;
build, merge, writes and probe overheads keep their own prices. This is a
costing decision on an observed workload, not automatic engine routing. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionProbeTradeoff
open ProjectionMerge (align contents Form ordered)
open RoundPrefixView (Entries prepare)
open RoundPrefixCost (Probe fullMatch indexMatch savedMatch scanTotal)
variable {I A : Type} [DecidableEq I] [LinearOrder A] {n : Nat}

def scan (base : Entries I A) (p : Probe I A n) := fullMatch base p + p.scanOverhead
def indexed (key : A → Option (Fin n)) (base : Entries I A) (p : Probe I A n) :=
  indexMatch base (prepare key base) p + p.indexOverhead

/-- An eligible query may still scan an unselective key. -/
def saving (key : A → Option (Fin n)) (base : Entries I A) (p : Probe I A n) :=
  savedMatch key base p + p.scanOverhead - p.indexOverhead

omit [LinearOrder A] in
theorem local_exact (key : A → Option (Fin n)) (base : Entries I A) (p : Probe I A n) :
    min (scan base p) (indexed key base p) + saving key base p = scan base p := by
  have eq := RoundPrefixCost.partition key base p
  unfold scan indexed saving
  omega

structure Batch (I A : Type) (n : Nat) where
  entry : Entries I A
  target : Form A
  /-- Amounts of data compared are not arbitrary: the form must describe
  the same occurrence values the scan would see. -/
  exact_ : (entry.map Prod.snd : Multiset A) = contents target
  queries : List (Probe I A n)
  prepareCost : Nat
  visitCost : Nat

def move (add remove : A → Nat) (old : Form A) (b : Batch I A n) :=
  b.prepareCost + b.visitCost * (align old b.target).length + ProjectionVisitCost.price add remove (align old b.target)

def best (key : A → Option (Fin n)) (b : Batch I A n) :=
  (b.queries.map fun p => min (scan b.entry p) (indexed key b.entry p)).sum

def saved (key : A → Option (Fin n)) (b : Batch I A n) :=
  (b.queries.map (saving key b.entry)).sum

omit [LinearOrder A] in
theorem batch_exact (key : A → Option (Fin n)) (b : Batch I A n) :
    best key b + saved key b = scanTotal b.entry b.queries := by
  obtain ⟨entry,target,_,ps,setup,visit⟩ := b
  change (ps.map (fun p => min (scan entry p) (indexed key entry p))).sum + (ps.map (saving key entry)).sum = (ps.map (scan entry)).sum
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]; have one := local_exact key entry p
    omega

def projectionCost (key : A → Option (Fin n)) (add remove : A → Nat) (old : Form A) : List (Batch I A n) → Nat
  | [] => 0
  | b::bs => move add remove old b + best key b + projectionCost key add remove b.target bs

def preparation (add remove : A → Nat) (old : Form A) : List (Batch I A n) → Nat
  | [] => 0
  | b::bs => move add remove old b + preparation add remove b.target bs

def direct (bs : List (Batch I A n)) := (bs.map (fun b => scanTotal b.entry b.queries)).sum

theorem batch_break_even (key : A → Option (Fin n)) (add remove : A → Nat) (old : Form A)
    (bs : List (Batch I A n)) :
    projectionCost key add remove old bs ≤ direct bs ↔
      preparation add remove old bs ≤ (bs.map (saved key)).sum := by
  suffices balance : projectionCost key add remove old bs + (bs.map (saved key)).sum =
      direct bs + preparation add remove old bs by omega
  induction bs generalizing old with
  | nil => rfl
  | cons b bs ih =>
    have tail := ih b.target
    have local_ := batch_exact key b
    change move add remove old b + best key b + projectionCost key add remove b.target bs +
      (saved key b + (bs.map (saved key)).sum) =
      (scanTotal b.entry b.queries + direct bs) + (move add remove old b + preparation add remove b.target bs)
    omega

omit [DecidableEq I] in
/-- The modeled conversion charges the true minimum number of unit writes,
not the size of the destination. It still inspects retained keys. -/
theorem move_ledger (b : Batch I A n) (old : Form A) (src : ordered old) (dst : ordered b.target) (add remove : A → Nat) :
    move add remove old b = b.prepareCost + b.visitCost * ((old.map Prod.fst).toFinset ∪ (b.target.map Prod.fst).toFinset).card +
      ProjectionMoveCost.tariff add ((b.entry.map Prod.snd : Multiset A)-contents old) +
      ProjectionMoveCost.tariff remove (contents old-(b.entry.map Prod.snd : Multiset A)) := by
  obtain ⟨rm,ins⟩ := ProjectionMergeOptimal.writes old b.target src dst
  unfold move
  rw [ProjectionMerge.visits old b.target src dst,ProjectionVisitCost.price_exact,ProjectionMoveCost.cost,rm,ins,b.exact_]; omega

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionProbeTradeoff
