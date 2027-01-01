module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementPrograms
public import Mettapedia.OSLF.MeTTaIL.PremiseBindingOrder

/-!
# Reconstructing the target witness from one source witness

The declaration at the target position determines the argument order.
Traverse the proof tree once. At each assignment, look up the old
values in the new key order and interpret each value. The traversal
does not enumerate permutations or ask the target to prove a goal.
It is a translation. Validity still comes from replay.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Readback

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open MatchOrder (Names keys pattern localNames returning)
open Control.OperatorTemplates (Action term)

variable (f : Action) (index : Nat → Nat) (k : Syntax.LanguageDef.Source)

def arrange (order : Names) (bs : Bindings) : Option Bindings :=
  order.mapM fun name => (bs.lookup name).map (fun p => (name,term f p))

private theorem writes (bs cs : Bindings)
    (value : ∀ p ∈ cs, (bs.lookup p.1).map (term f) = some p.2) :
    arrange f (keys cs) bs = some cs := by
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,t⟩ := p
    have read : (bs.lookup x).map (term f) = some t := value (x,t) List.mem_cons_self
    obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp read
    have rest := ih (fun q h => value q (List.mem_cons_of_mem _ h))
    unfold arrange keys at rest ⊢
    rw [List.map_cons,List.mapM_cons,rest]
    simp only [ok,Option.map_some,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem stored {f : Action} {bs cs : Bindings} {order : Names} (same : Assignment f bs cs)
    (orderAt : keys cs = order) : arrange f order bs = some cs := by
  subst order
  apply writes
  intro p hp
  rw [← same.lookup,Bindings.lookup]
  cases found : cs.find? (·.1 == p.1) with
  | none => exact (List.find?_eq_none.mp found p hp (beq_self_eq_true _)).elim
  | some q =>
    have name : q.1 = p.1 := beq_iff_eq.mp (List.find?_some (p := fun v : String × Pattern =>
      v.1 == p.1) found)
    have eq := List.inj_on_of_nodup_map same.distinct (List.mem_of_find?_eq_some found) hp name
    rw [eq];rfl

mutual
def step : Witness → Option Witness
  | .rule i bs ds => do
    let q ← k.rewrites[index i]?
    let names := pattern q.left
    return .rule (index i) (← arrange f names bs) (← ports names q.premises ds)
  | _ => none
termination_by structural d => d

def ports (known : Names) (ps : List Premise) : List Witness → Option (List Witness)
  | [] => if ps.isEmpty then some [] else none
  | d :: ds => do
    let p :: rest := ps | none
    return (← premise known p d) :: (← ports (returning known p) rest ds)
termination_by structural ds => ds

def premise (known : Names) (p : Premise) : Witness → Option Witness
  | .base bs => (arrange f (returning known p) bs).map Witness.base
  | .premiseStep d y bs cs => do
    let (_,reply) ← stepEndpoints p
    return .premiseStep (← step d) (term f y) (← arrange f (pattern reply) bs)
      (← arrange f (returning known p) cs)
  | .forAll ds => do
    let .forAll _ x body := p | none
    return .forAll (← members (localNames known x) body ds)
  | .rule .. => none
termination_by structural d => d

def members (known : Names) (p : Premise) : List Witness → Option (List Witness)
  | [] => some []
  | d :: ds => do return (← premise known p d) :: (← members known p ds)
termination_by structural ds => ds
end

#print axioms stored

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Readback
