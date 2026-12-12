module

public import Mettapedia.GSLT.Causality.SemiringFactPostingCost
public import Mettapedia.GSLT.Causality.SemiringFactPublication

/-! # Dense and posted evaluations of the same positive rule batch
The dense path actually prices every rule. The posted path qualifies its
read keys and visits each applicable rule ordinal once. Publishing either
batch has the same scalar effect. Cost ceilings can select a route, but
are not needed to justify its correctness. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Routing
open Postings.Cost Resident
variable {R K : Type} [DecidableEq R] [Hashable R] [CommSemiring K] [DecidableEq K]
variable (S : System R) (p : Proofs.Presentation S) {w : Nat}

def dense (es : List S.Entry) (weight : S.Entry → K) (s : Cursor R K) :=
  es.map (fun e => (e,contribution S p.toLayout weight (get s.old) (get s.delta) e))

def route (usePostings : Bool) (plan : Plan S w) (weight : S.Entry → K) (s : Cursor R K) : Cursor R K :=
  if usePostings then tick S p plan weight s else
  ⟨merge s.old s.delta,addAll ∅ (output S p (dense S p plan.rules.toList weight s))⟩

theorem any_route (choice : Bool) (key : R → Fin w) (es : List S.Entry) (weight : S.Entry → K) (s : Cursor R K) :
    readback (route S p choice (prepare S p key es) weight s)=advance S p.toLayout es weight (readback s) := by
  cases choice with
  | true => exact tick_exact ..
  | false =>
    apply State.ext
    · funext r; exact merged s.old s.delta r
    · funext r
      change get (addAll ∅ (output S p _)) r=_
      rw [addition,output_exact,show get (∅ : Map R K) r=0 from Std.HashMap.getD_empty,zero_add]
      simp only [dense,Postings.amount,List.map_map,Function.comp_def,prepare,List.toList_toArray,
        advance,increment,readback]

structure Prepared (S : System R) (width : Nat) where
  plan : Plan S width
  summary : Array Nat
  densePrice : Nat

def compile (key : R → Fin w) (t : Tariff) (charge : S.Entry → Nat) (es : List S.Entry) : Prepared S w :=
  let plan := prepare S p key es
  ⟨plan,summaries t (fun i => (plan.rules[i]?.map charge).getD 0) plan.index,mass charge es⟩

def useIndex (t : Tariff) (perDeltaKey : Nat) (c : Prepared S w) (s : Cursor R K) (keys : List R) :=
  decide (s.delta.size*perDeltaKey + keys.length*t.consultSummary +
    ceiling t c.plan.hash c.summary keys ≤ c.densePrice)

def step (t : Tariff) (perDeltaKey : Nat) (c : Prepared S w) (weight : S.Entry → K) (s : Cursor R K) : Cursor R K :=
  let keys := active s
  let batch := if useIndex S t perDeltaKey c s keys then
      Postings.prices S p.toLayout c.plan.hash c.plan.index c.plan.rules weight (readback s) keys
    else dense S p c.plan.rules.toList weight s
  ⟨merge s.old s.delta,addAll ∅ (output S p batch)⟩

theorem step_exact (key : R → Fin w) (t : Tariff) (perDeltaKey : Nat) (charge : S.Entry → Nat)
    (es : List S.Entry) (weight : S.Entry → K) (s : Cursor R K) :
    readback (step S p t perDeltaKey (compile S p key t charge es) weight s)=advance S p.toLayout es weight (readback s) := by
  let c := compile S p key t charge es
  let choice := useIndex S t perDeltaKey c s (active s)
  have old := any_route S p choice key es weight s
  apply Eq.trans _ old
  change readback (step S p t perDeltaKey c weight s)=readback (route S p choice c.plan weight s)
  cases eq : useIndex S t perDeltaKey c s (active s) <;> simp [step,route,choice,eq,tick]

theorem selected_price (key : R → Fin w) (t : Tariff) (perDeltaKey : Nat) (charge : S.Entry → Nat)
    (es : List S.Entry) (s : Cursor R K) :
    let c := compile S p key t charge es
    useIndex S t perDeltaKey c s (active s)=true →
      s.delta.size*perDeltaKey + (active s).length*t.consultSummary +
        work t (fun i => (c.plan.rules[i]?.map charge).getD 0) key c.plan.index (active s) ≤ mass charge es := by
  intro c paid
  exact (Nat.add_le_add_left (upper t _ key c.plan.index (active s)) _).trans (of_decide_eq_true paid)

/-- Accounting for a whole unchanged regime. The first preparation and
each repair are charges, not free hypotheses. A failed warm admission pays
for the decision and then scans. No multiplicative optimality is claimed. -/
structure Bill where
  dense : Nat
  chosen : Nat
  decision : Nat

def credit (b : Bill) : Int := (b.dense : Int)-b.chosen-b.decision

theorem break_even (setup : Nat) (upkeep : List Nat) (jobs : List Bill) :
    setup+upkeep.sum+(jobs.map (fun b => b.chosen+b.decision)).sum ≤ (jobs.map Bill.dense).sum ↔
      (setup : Int)+upkeep.sum ≤ (jobs.map credit).sum := by
  have bal : (jobs.map credit).sum = ((jobs.map Bill.dense).sum : Int) -
      (jobs.map (fun b => b.chosen+b.decision)).sum := by
    induction jobs with
    | nil => simp
    | cons j js ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih,credit]; omega
  rw [bal]; omega

namespace Controls
def tariff : Tariff := ⟨1,1,1,1⟩
def premises (i : Nat) := [i]
def names : List Nat := List.range 8
def key (x : Nat) : Fin 8 := ⟨x%8,Nat.mod_lt _ (by decide)⟩
def collision (_ : Nat) : Fin 1 := 0
def cost (_ : Nat) := 10

private theorem number {w : Nat} (h : Nat → Fin w) (xs : List Nat) :
    mass cost (Postings.visits h (Postings.prepare h premises names) xs) =
      mass cost ((List.range names.length).filter (fun i => names[i]?.any (Postings.touched premises xs))) :=
  ((Postings.visits_exact h premises names xs).map cost).sum_eq

/-- An unrelated key is cold; a touched rule costs ten. -/
theorem one_hot :
    let idx := Postings.prepare key premises names
    work tariff cost key idx [0]=13 ∧ admitted tariff key (summaries tariff cost idx) [0] 80=true := by
  dsimp only; rw [work,number]; decide +kernel

/-- Every rule changed. The toll is real even on a collision-free index. -/
theorem all_hot :
    let idx := Postings.prepare key premises names
    work tariff cost key idx names=104 ∧ admitted tariff key (summaries tariff cost idx) names 80=false := by
  dsimp only; rw [work,number]; decide +kernel

/-- Safe refusal can be pessimistic: a single bucket is cheap enough in
this instance, but its bound cannot determine that without inspecting it. -/
theorem colliding :
    let idx := Postings.prepare collision premises names
    work tariff cost collision idx [0]=20 ∧ admitted tariff collision (summaries tariff cost idx) [0] 80=false := by
  dsimp only; rw [work,number]; decide +kernel
end Controls
end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Routing
