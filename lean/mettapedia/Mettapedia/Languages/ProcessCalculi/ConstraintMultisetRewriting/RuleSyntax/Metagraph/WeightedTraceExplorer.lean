module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceCoverage
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceClassWeights

/-! # Exact semiring totals while extending only trace representatives
The reference evaluates every successful path at an exact finite depth.
The reduced route credits incoming histories to the class, then extends
one concrete witness. Each edge can have a different weight depending on
the observations *before* and *after* it. Paths within the same class need
not even have equal products. No probabilistic interpretation is assumed. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedTraceExplorer
open TraceProjections TraceFrontiers TraceClassWeights JointRound
variable {I S V K : Type} [DecidableEq I] [Hashable I] [Semiring K]
variable (fire : S → I → Option S) (obs : S → V) (charge : V → I → V → K)

def freshTotal (alphabet : List I) (reward : S → K) (s : S) :=
  (alphabet.map (fun i => match fire s i with
    | none => 0 | some t => charge (obs s) i (obs t) * reward t)).sum

def full (alphabet : List I) (pay : V → K) : Nat → S → K
  | 0,s => pay (obs s)
  | n+1,s => freshTotal fire obs charge alphabet (full alphabet pay n) s

def children (alphabet : List I) (ps : List (I × I)) (p : Node I S × K) :=
  alphabet.filterMap fun i => (fire p.1.state i).map fun t =>
    ((⟨i::p.1.history,t,push ps i p.1.signature⟩ : Node I S),p.2 * charge (obs p.1.state) i (obs t))

omit [Hashable I] in
theorem forget_children (alphabet : List I) (ps : List (I × I)) (p : Node I S × K) :
    (children fire obs charge alphabet ps p).map Prod.fst = extensions fire alphabet ps p.1 := by
  simp only [children,extensions,List.map_filterMap]
  apply List.filterMap_congr; intro i _; cases fire p.1.state i <;> rfl

def weighted (alphabet : List I) (ps : List (I × I)) (s : S) : Nat → List (Node I S × K)
  | 0 => [(⟨[],s,registers ps []⟩,1)]
  | n+1 => compact Node.signature ((weighted alphabet ps s n).flatMap (children fire obs charge alphabet ps))

theorem forget (alphabet : List I) (ps : List (I × I)) (s : S) (n) :
    (weighted fire obs charge alphabet ps s n).map Prod.fst = levels fire alphabet ps s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weighted,payloads,levels,List.map_flatMap]
    conv_rhs => rw [← ih,List.flatMap_map]
    simp only [forget_children,empty_table]

omit [Hashable I] in
private theorem distribute (alphabet : List I) (ps : List (I × I)) (p : Node I S × K) (reward : S → K) :
    total (fun n => reward n.state) (children fire obs charge alphabet ps p) =
      p.2 * freshTotal fire obs charge alphabet reward p.1.state := by
  induction alphabet with
  | nil => simp [total,children,freshTotal]
  | cons i xs ih =>
    cases h : fire p.1.state i <;>
      simp [total,children,freshTotal,h,mul_add,mul_assoc] at ih ⊢ <;> rw [ih]

omit [Hashable I] in
private theorem round_total (alphabet : List I) (ps : List (I × I)) (xs : List (Node I S × K)) (reward : S → K) :
    total (fun n => reward n.state) (xs.flatMap (children fire obs charge alphabet ps)) =
      total (fun n => freshTotal fire obs charge alphabet reward n.state) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total _ (children fire obs charge alphabet ps x ++ _) = _ + _
    have plus (u v : List (Node I S × K)) :
        total (fun n => reward n.state) (u++v) = total (fun n => reward n.state) u + total (fun n => reward n.state) v := by
      simp [total]
    rw [plus]
    exact congrArg₂ (· + ·) (distribute fire obs charge alphabet ps x reward) ih

variable {fire obs} {d : Independence I} {region : S → Prop}
omit [DecidableEq I] [Hashable I] in
private theorem full_stable (law : Licence d fire obs region) (alphabet : List I) (pay : V → K) (n)
    {s t : S} (ls : region s) (rs : region t) (eq : obs s = obs t) :
    full fire obs charge alphabet pay n s = full fire obs charge alphabet pay n t := by
  induction n generalizing s t with
  | zero => exact congrArg pay eq
  | succ n ih =>
    unfold full freshTotal
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have edges := law.predicts ls rs eq i
    cases l : fire s i with
    | none => cases r : fire t i <;> simp_all
    | some x =>
      cases r : fire t i with
      | none => simp [l,r] at edges
      | some y =>
        have same : obs x = obs y := by simpa [l,r] using edges
        change charge (obs s) i (obs x) * full fire obs charge alphabet pay n x =
          charge (obs t) i (obs y) * full fire obs charge alphabet pay n y
        rw [eq,same,ih (law.closed ls l) (law.closed rs r) same]

private theorem child_valid (alphabet : List I) (s : S) (k : Nat) (x : Node I S × K)
    (hx : x ∈ (weighted fire obs charge alphabet (pairs d alphabet) s k).flatMap
      (children fire obs charge alphabet (pairs d alphabet))) :
    run fire s x.1.history.reverse = some x.1.state ∧
      (∀ j ∈ x.1.history.reverse, j ∈ alphabet) ∧ x.1.signature = classKey d alphabet x.1.history.reverse := by
  obtain ⟨parent,hp,child⟩ := List.mem_flatMap.mp hx
  have kept : parent.1 ∈ levels fire alphabet (pairs d alphabet) s k := (forget fire obs charge ..) ▸ List.mem_map_of_mem hp
  obtain ⟨_,ran,signature⟩ := well_formed fire kept
  obtain ⟨i,offered,found⟩ := List.mem_filterMap.mp child
  obtain ⟨next,step,rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨by simp [run_append,ran,run,step],?_,?_⟩
  · intro j h
    change j ∈ (i::parent.1.history).reverse at h
    rcases List.mem_cons.mp (List.mem_reverse.mp h) with rfl|hs
    · exact offered
    · exact from_catalogue kept j hs
  · change push _ i parent.1.signature = _
    rw [signature,push_exact]
    simp [classKey,registers,pairs,key]

/-- Equality of sums for every horizon and every observed terminal reward.
No idempotence of addition or commutativity of multiplication is used. -/
theorem evaluation (law : Licence d fire obs region) (alphabet : List I) (pay : V → K) (s : S) (rs : region s)
    (n tail : Nat) :
    total (fun x => full fire obs charge alphabet pay tail x.state)
        (weighted fire obs charge alphabet (pairs d alphabet) s n) =
      full fire obs charge alphabet pay (n+tail) s := by
  induction n generalizing tail with
  | zero => simp [weighted,total]
  | succ n ih =>
    rw [weighted,total_exact,round_total]
    · rw [show n.succ + tail = n + tail.succ by omega]
      have next := ih tail.succ
      conv_lhs at next => simp only [full]
      exact next
    · intro x hx y hy same
      obtain ⟨rx,offX,kx⟩ := child_valid charge alphabet s n x hx
      obtain ⟨ry,offY,ky⟩ := child_valid charge alphabet s n y hy
      have similar := (classes alphabet _ _ offX offY).mp ((kx.symm.trans same).trans ky)
      have eq := swap_observation law similar s rs
      rw [rx,ry] at eq
      exact full_stable charge law _ _ _ (inside law.toObservation rs _ rx) (inside law.toObservation rs _ ry) (Option.some.inj eq)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedTraceExplorer
