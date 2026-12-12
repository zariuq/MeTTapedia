module

public import Mettapedia.GSLT.Causality.SemiringFactPublication

/-! # Seeded entry, continuing published rounds and scalar completion
At zero fuel the caller's seeds are already present but no nullary
rule has fired. At positive fuel a round with unchanged scalar values
can finish even when a new proof exists. Keep the unshortened proof
layer for observers who can distinguish such proofs. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Resident

variable {R K : Type} [DecidableEq R] [Hashable R] [CommSemiring K] [DecidableEq K]
variable (S : System R) (p : Proofs.Presentation S) {width : Nat}

inductive World (R K : Type) [BEq R] [Hashable R] where
  | entry (seed : Map R K)
  | ready (s : Cursor R K)
def value : World R K → R → K
  | .entry base => get base
  | .ready s => (readback s).total

def first (rules : Array S.Entry) (weight : S.Entry → K) (base : Map R K) : Cursor R K :=
  let work := rules.toList.map (fun e => (e,S.firingValue weight (get base) e))
  ⟨base,addAll ∅ (output S p work)⟩
def move (plan : Plan S width) (weight : S.Entry → K) : World R K → Cursor R K
  | .entry seed => first S p plan.rules weight seed
  | .ready u => tick S p plan weight u

def steady (s : Cursor R K) :=
  s.delta.keys.all (fun r => get s.old r + get s.delta r == get s.old r)

theorem steady_exact (s : Cursor R K) : steady s=true ↔ (readback s).total=get s.old := by
  rw [steady,List.all_eq_true]; constructor
  · intro test; funext r
    by_cases h : r∈s.delta.keys
    · exact beq_iff_eq.mp (test r h)
    · have zero := Std.HashMap.getD_eq_fallback (m:=s.delta) (fallback:=0) (fun mem => h (Std.HashMap.mem_keys.mpr mem))
      change get s.old r+s.delta.getD r 0=get s.old r; rw [zero,add_zero]
  · intro eq r _; exact beq_iff_eq.mpr (congrFun eq r)

variable (rules : List S.Entry) (weight : S.Entry → K) (seed : R → K)
local notation "F" => S.kStep rules seed weight

def Valid : World R K → Prop
  | .entry base => get base=seed
  | .ready s => F (get s.old)=(readback s).total

omit [DecidableEq K] in
private theorem first_exact (base : Map R K) (same : get base=seed) :
    (readback (first S p rules.toArray weight base)).total=F seed := by
  funext r
  change get base r + get (addAll ∅ (output S p _)) r=_
  rw [addition,output_exact]
  have zero : get (∅ : Map R K) r=0 := Std.HashMap.getD_empty
  simp only [zero,zero_add,Postings.amount,List.map_map,Function.comp_def,same,System.kStep]

theorem movement (key : R → Fin width) (s : World R K) (valid : Valid S rules weight seed s) :
    let next := move S p (prepare S p key rules) weight s
    get next.old=value s ∧ value (.ready next)=F (value s) ∧ Valid S rules weight seed (.ready next) := by
  cases s with
  | entry base =>
    change get base=seed at valid
    have result := first_exact S p rules weight seed base valid
    refine ⟨rfl,?_,?_⟩
    · change _=F (get base); rw [valid]; exact result
    · change F (get base)=_; rw [valid]; exact result.symm
  | ready s =>
    let next := tick S p (prepare S p key rules) weight s
    have eq : readback next=advance S p.toLayout rules weight (readback s) := tick_exact ..
    have before := congrArg State.before eq
    change get next.old=(readback s).total at before
    have sum := congrArg State.total eq
    change (readback next).total=(readback s).total+increment S p.toLayout rules weight (get s.old) (get s.delta) at sum
    change F (get s.old)=(readback s).total at valid
    have delta := step_change S p.toLayout rules seed weight (get s.old) (get s.delta)
    rw [valid] at delta
    have result := sum.trans delta
    exact ⟨before,result,(congrArg F before).trans result.symm⟩

def play (plan : Plan S width) (weight : S.Entry → K) (s : World R K) : Nat → World R K × Bool
  | 0 => (s,false)
  | n+1 =>
    let next := move S p plan weight s
    if steady next then (.ready next,true) else play plan weight (.ready next) n

theorem split (plan : Plan S width) (s : World R K) (a b : Nat) :
    play S p plan weight s (a+b)=
      let first_ := play S p plan weight s a
      if first_.2 then first_ else play S p plan weight first_.1 b := by
  induction a generalizing s with
  | zero => simp [play]
  | succ a ih =>
    rw [Nat.succ_add]; simp only [play]
    split <;> first | rfl | exact ih _

/-- Independent full-round semantics, with no frontier or retained map. -/
noncomputable def reference (f : (R → K) → (R → K)) (v : R → K) : Nat → (R → K) × Bool := by
  classical
  exact fun n => match n with
    | 0 => (v,false)
    | n+1 => if f v=v then (v,true) else reference f (f v) n

theorem run_exact (key : R → Fin width) (s : World R K) (valid : Valid S rules weight seed s) (n : Nat) :
    let result := play S p (prepare S p key rules) weight s n
    (value result.1,result.2)=reference F (value s) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let next := move S p (prepare S p key rules) weight s
    obtain ⟨old,now,live⟩ := movement S p rules weight seed key s valid
    change get next.old=value s at old
    change value (.ready next)=F (value s) at now
    change Valid S rules weight seed (.ready next) at live
    have tested : steady next=true ↔ F (value s)=value s := by
      rw [steady_exact,old,← now]; rfl
    rw [play,reference]; dsimp only
    cases decision : steady next with
    | true =>
      have good := tested.mp decision
      simp only [ite_true,good]
      exact Prod.ext (now.trans good) rfl
    | false =>
      have notFixed : ¬ F (value s)=value s := fun eq => Bool.noConfusion (decision.symm.trans (tested.mpr eq))
      simp only [Bool.false_eq_true,ite_false,notFixed]
      simpa only [now] using ih (.ready next) live

end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Resident

