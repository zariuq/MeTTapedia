module

public import Mettapedia.Languages.MeTTa.Relay.IntegerMethod

/-!
# Reading a register region independently of its producer

A slot denotes an expression over the original parameters. Instructions
extend this interpretation; the two exits of a test start from the same
interpretation. Compare its conclusion to the caller's body, not to
another compiler run. The same judgment covers renamed temporaries,
intermediate calls and tail recursion. The observation is the numerical
answer, not the trace, runtime cost or identity of an activation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.IntegerRegion

open Mettapedia.Languages.MeTTa.Relay.IntegerMethod
open Mettapedia.Machines.RegisterCode Mettapedia.Machines.RegisterCode.Refinement

variable {H : Type}

abbrev Code (H : Type) := List (Instr ℤ Op Empty H)
abbrev Env (H : Type) := Regs (Body H)

def get (ρ : Env H) : Operand ℤ → Option (Body H)
  | .lit n => some (.lit n)
  | .reg i => ρ i

def inspect (ρ : Env H) : Code H → Option (Body H)
  | [.ret a] => get ρ a
  | [.tailCall f args] => (args.mapM (get ρ)).map (.call f)
  | .op i op args :: rest => do
    let es ← args.mapM (get ρ)
    inspect (Function.update ρ i (some (.op op es))) rest
  | .call i f args :: rest => do
    let es ← args.mapM (get ρ)
    inspect (Function.update ρ i (some (.call f es))) rest
  | [.iteOp op args yes no] => do
    let es ← args.mapM (get ρ)
    return .ite (.op op es) (← inspect ρ yes) (← inspect ρ no)
  | _ => none

abbrev fast (l : Lookup H) := engine (portion l (fun _ => true))

variable (l : Lookup H) (call : H → List Value → Option Value) (input : Regs Value)

/-- Every value obtained from a named slot has a source explanation. -/
def Aligned (ρ : Env H) (r : Regs Value) : Prop :=
  ∀ i t v, ρ i = some t → r i = some v →
    eval (semantics l) call input t = some (v, input)

variable {l call input} {ρ : Env H} {r : Regs Value}

theorem Aligned.put (ok : Aligned l call input ρ r) {i : ℕ} {e : Body H} {v : Value}
    (exactValue : eval (semantics l) call input e = some (v,input)) :
    Aligned l call input (Function.update ρ i (some e)) (Function.update r i (some v)) := by
  intro j t w desc ran
  by_cases same : j = i
  · subst j
    simp only [Function.update_self, Option.some.injEq] at desc ran
    subst t w
    exact exactValue
  · exact ok j t w (by simpa [same] using desc) (by simpa [same] using ran)

theorem Aligned.one (ok : Aligned l call input ρ r) {a : Operand ℤ} {e : Body H} {v : Value}
    (desc : get ρ a = some e)
    (ran : Mettapedia.Machines.RegisterCode.read (fast l) r a = some v) :
    eval (semantics l) call input e = some (v, input) := by
  cases a with
  | reg i => exact ok i _ _ desc ran
  | lit z =>
    change some (.num z : Value) = some v at ran
    simp only [get, Option.some.injEq] at desc
    cases ran
    subst e
    rfl

theorem Aligned.all (ok : Aligned l call input ρ r)
    {args : List (Operand ℤ)} {es : List (Body H)} {vs : List Value}
    (desc : args.mapM (get ρ) = some es) (ran : readAll (fast l) r args = some vs) :
    evalList (semantics l) call input es = some (vs,input) := by
  induction args generalizing es vs with
  | nil => simp [readAll] at ran; simp at desc; subst es vs; rfl
  | cons a rest ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at desc
    simp [readAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ran
    obtain ⟨e,he,tail,ht,rfl⟩ := desc
    obtain ⟨v,hv,values,hs,rfl⟩ := ran
    simp [evalList, ok.one he hv, ih ht hs]

variable {fastCall : H → List Value → Option Value}

/-- Inspecting a region covers both arms. Only the selected arm runs. -/
theorem inspect_sound (ok : Aligned l call input ρ r)
    (calls : ∀ h vs, Extends (fastCall h vs) (call h vs))
    {code : Code H} {e : Body H} {v : Value}
    (desc : inspect ρ code = some e)
    (ran : exec (fast l) fastCall code r = some (.ret v)) :
    eval (semantics l) call input e = some (v,input) := by
  induction ρ, code using inspect.induct generalizing e r with
  | case1 ρ a =>
    rw [exec_singleton, step] at ran
    obtain ⟨_,readVal,h⟩ := Option.map_eq_some_iff.mp ran
    cases h
    exact ok.one (by simpa [inspect] using desc) readVal
  | case2 ρ f args =>
    rw [exec_singleton, step] at ran
    rw [inspect] at desc
    obtain ⟨es,ed,h⟩ := Option.map_eq_some_iff.mp desc
    subst e
    obtain ⟨vs,reads,result⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,ans,h⟩ := Option.map_eq_some_iff.mp result
    cases h
    simp [eval, ok.all ed reads, calls _ _ _ ans]
  | case3 ρ i op args rest ih =>
    rw [inspect] at desc
    obtain ⟨es,ed,tail⟩ := Option.bind_eq_some_iff.mp desc
    rw [exec, step] at ran
    cases reads : readAll (fast l) r args with
    | none => simp [reads, andThen] at ran
    | some vs =>
      cases result : checkedOp op vs with
      | none =>
        have ho : (fast l).op op vs = none := result
        simp [reads, ho, andThen] at ran
      | some w =>
        have ho : (fast l).op op vs = some w := result
        have val : eval (semantics l) call input (.op op es) = some (w,input) := by
          have hex : (semantics l).op op vs = some w := scalar _ _ _ result
          simp [eval, ok.all ed reads, hex]
        exact ih es (ok.put val) tail (by simpa [reads, ho, andThen] using ran)
  | case4 ρ i f args rest ih =>
    rw [inspect] at desc
    obtain ⟨es,ed,tail⟩ := Option.bind_eq_some_iff.mp desc
    rw [exec, step] at ran
    cases reads : readAll (fast l) r args with
    | none => simp [reads, andThen] at ran
    | some vs =>
      cases result : fastCall f vs with
      | none => simp [reads, result, andThen] at ran
      | some w =>
        have val : eval (semantics l) call input (.call f es) = some (w,input) := by
          simp [eval, ok.all ed reads, calls _ _ _ result]
        exact ih es (ok.put val) tail (by simpa [reads, result, andThen] using ran)
  | case5 ρ op args yes no left right =>
    simp [inspect, Option.bind_eq_some_iff] at desc
    obtain ⟨es,ed,t,et,u,eu,rfl⟩ := desc
    rw [exec_singleton, step] at ran
    obtain ⟨vs,reads,result⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨x,ho,select⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨b,hb,arm⟩ := Option.bind_eq_some_iff.mp select
    have hex : (semantics l).op op vs = some x := scalar _ _ _ ho
    have ht : (semantics l).truth x = some b := hb
    simp [eval, ok.all ed reads, hex, ht]
    cases b
    · exact right ok eu arm
    · exact left ok et arm
  | case6 => rw [inspect] at desc <;> first | assumption | contradiction

section Check

variable [DecidableEq H]

mutual
def same : Body H → Body H → Bool
  | .lit a, .lit b => decide (a = b)
  | .slot a, .slot b => decide (a = b)
  | .op a es, .op b fs => decide (a = b) && sameArgs es fs
  | .call a es, .call b fs => decide (a = b) && sameArgs es fs
  | .ite p a b, .ite q u v => same p q && same a u && same b v
  | _, _ => false
def sameArgs : List (Body H) → List (Body H) → Bool
  | [], [] => true
  | e::es, f::fs => same e f && sameArgs es fs
  | _, _ => false
end

mutual
theorem same_iff (e f : Body H) : same e f = true ↔ e = f := by
  cases e <;> cases f <;> simp [same, sameArgs_iff, same_iff, and_assoc]
  case bind.bind => rename_i _ impossible _ _ _ _; cases impossible
theorem sameArgs_iff (es fs : List (Body H)) : sameArgs es fs = true ↔ es = fs := by
  cases es <;> cases fs <;> simp [sameArgs, same_iff, sameArgs_iff]
end

abbrev Source (H : Type) := H → Option (ℕ × Body H)
abbrev Region (H : Type) := List (H × ℕ × Code H)

def library (d : Source H) : Lookup H := fun h vs => do
  let (n,body) ← d h
  if vs.length = n then some ⟨body,n,Finset.range n,fun i => vs[i]?⟩ else none

def locals (n : ℕ) : Env H := fun i => if i < n then some (.slot i) else none

def agrees (d : Source H) (h : H) (arity : ℕ) (code : Code H) : Bool :=
  match d h, inspect (locals arity) code with
  | some (n,body), some e => decide (n = arity) && same e body
  | _, _ => false

def accepts (d : Source H) (p : Region H) : Bool :=
  p.all fun (h,a,c) => agrees d h a c

/-- Only records actually in the region can contribute to a positive answer.
An out-of-region call declines. No completeness of the producer is assumed. -/
def run (p : Region H) (l : Lookup H) : ℕ → H → List Value → Option Value
  | 0, _, _ => none
  | fuel+1, h, vs => do
    let (_,a,c) ← p.find? (fun row => decide (row.1 = h))
    if vs.length = a then answer (exec (fast l) (run p l fuel) c (fun i => vs[i]?))
    else none

theorem selected {d : Source H} {p : Region H} (ok : accepts d p = true)
    {h name : H} {n : ℕ} {c : Code H}
    (used : p.find? (fun row => decide (row.1 = h)) = some (name,n,c)) :
    ∃ e, d h = some (n,e) ∧ inspect (locals n) c = some e := by
  have matchName : name = h := by simpa using List.find?_some used
  subst name
  have yes : agrees d h n c = true := List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some used)
  unfold agrees at yes
  split at yes
  · rename_i arity body term bodyFound termFound
    simp [same_iff] at yes
    obtain ⟨rfl,rfl⟩ := yes
    exact ⟨_,bodyFound,termFound⟩
  · contradiction

theorem refines {d : Source H} {p : Region H} (ok : accepts d p = true)
    (fuel : ℕ) (h : H) (vs : List Value) :
    Extends (run p (library d) fuel h vs) (nodeAnswer (semantics (library d)) fuel h vs) := by
  induction fuel generalizing h vs with
  | zero => exact Extends.refl _
  | succ fuel ih =>
    intro v ran
    rw [run] at ran
    obtain ⟨⟨name,n,c⟩,used,entry⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨body,decl,readback⟩ := selected ok used
    by_cases arity : vs.length = n
    · simp only [arity, ↓reduceIte] at entry
      have start : Aligned (library d) (nodeAnswer (semantics (library d)) fuel)
          (fun i => vs[i]?) (locals n) (fun i => vs[i]?) := by
        intro i t w desc hit
        simp [locals] at desc
        obtain ⟨_,rfl⟩ := desc
        simp [eval,hit]
      unfold answer at entry
      split at entry <;> try contradiction
      rename_i value result
      cases entry
      have exactRun := inspect_sound start ih readback result
      rw [nodeAnswer]
      change (library d h vs).bind _ = _
      simp [library, decl, arity, exactRun]
    · simp [arity] at entry

def deliver (d : Source H) (p : Region H) (fuel : ℕ) (h : H) (vs : List Value) :=
  match run p (library d) fuel h vs with
  | some v => some v
  | none => nodeAnswer (semantics (library d)) fuel h vs

theorem deliver_exact {d : Source H} {p : Region H} (ok : accepts d p = true)
    (fuel : ℕ) (h : H) (vs : List Value) :
    deliver d p fuel h vs = nodeAnswer (semantics (library d)) fuel h vs := by
  unfold deliver
  split
  · rename_i v observed
    exact (refines ok fuel h vs v observed).symm
  · rfl

/-- An unrelated edit cannot affect the judgment. Agreement is only
on the selected bodies; resolving a name includes its formal positions
and uniqueness. No preservation of a previously computed answer is implied. -/
theorem reuse {d live : Source H} {p : Region H} (ok : accepts d p = true)
    (stable : ∀ row ∈ p, live row.1 = d row.1) :
    accepts live p = true := by
  apply List.all_eq_true.mpr
  rintro ⟨h,n,c⟩ inPlan
  have observed : agrees d h n c = true := List.all_eq_true.mp ok _ inPlan
  have eq : live h = d h := stable _ inPlan
  change agrees live h n c = true
  simpa only [agrees, eq] using observed

end Check

namespace Controls

/-- One agent consumes a backlog one request at a time; each request
earns a credit. The second body is an unrelated worker. -/
def desk (other : ℤ) : Source ℕ
  | 0 => some (1, .ite (.op .le [.slot 0, .lit 0]) (.lit 0)
                   (.op .add [.call 0 [.op .sub [.slot 0, .lit 1]], .lit 1]))
  | 1 => some (1, .lit other)
  | _ => none

def worker (increment : ℤ) : Region ℕ :=
  [(0,1,[.iteOp .le [.reg 0,.lit 0] [.ret (.lit 0)]
    [.op 17 .sub [.reg 0,.lit 1], .call 5 0 [.reg 17],
     .op 12 .add [.reg 5,.lit increment], .ret (.reg 12)]])]

theorem accepted : accepts (desk 0) (worker 1) = true := by
  simp [accepts, worker, agrees, desk, inspect, get, locals, Function.update]
  decide
theorem wrong_arm : accepts (desk 0) (worker 2) = false := by
  simp [accepts, worker, agrees, desk, inspect, get, locals, Function.update]
  decide
theorem reaches : run (worker 1) (library (desk 0)) 5 0 [.num 4] = some (.num 4) := by
  decide
theorem edited (z : ℤ) : accepts (desk z) (worker 1) = true := by
  apply reuse accepted
  intro row h
  simp only [worker,List.mem_singleton] at h
  subst row
  rfl

end Controls

end Mettapedia.Validation.MeTTa.Relay.IntegerRegion
