module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericActivation
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptCodes

/-!
# Replay of numerical receipts

The next questions are computed by activation. The children must have
exactly the resulting arity. In particular, a failed activation and a
successful rule with no premises remain distinct at every depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability

abbrev Task := Goal × Receipt
abbrev Table := List Schema

def align (ds : List Receipt) (qs : List Goal) : Option (List Task) :=
  if qs.length = ds.length then some (qs.zip ds) else none

def next (g : Gate) (rs : Table) (t : Task) : Option (List Task) :=
  let p := packet t.2
  if p.1 = 0 then
    if t.1.2.1[p.2.1]? = some t.1.2.2 then some [] else none
  else
    rs[p.2.1]?.bind fun r => (instantiate g t.1 p.2.2.1 r).bind (align p.2.2.2)

def finish (tasks : Option (List Task)) (results : List Bool) : Bool :=
  tasks.isSome && results.all _root_.id

def run (g : Gate) (rs : Table) : Nat → Task → Bool
  | 0,_ => false
  | n+1,t => finish (next g rs t) (((next g rs t).getD []).map (run g rs n))

def verify (g : Gate) (rs : Table) (t : Task) : Bool := run g rs (code t.2 + 1) t

def table (f : Family) : Table := f.rules.map (schema f.headers)

variable (f : Family)

theorem local_iff (hs : List f.J) (j : f.J) (i : Nat) :
    (hs.map (fact f))[i]? = some (fact f j) ↔ (Family.variableAt j hs i).isSome := by
  induction hs generalizing i with
  | nil => simp [Family.variableAt]
  | cons h hs ih =>
    cases i with
    | zero =>
      by_cases eq : h = j
      · simp [eq,Family.variableAt]
      · simp [Family.variableAt,eq,(fact_injective f).eq_iff]
    | succ i =>
      simp only [List.map_cons,List.getElem?_cons_succ,Family.variableAt,Option.isSome_map]
      exact ih i

theorem next_rule (q : f.Question) (i : Fin f.rules.length) (vs : Values) (ds : List Receipt) :
    next f.gate (table f) (goal f q,.rule i.val vs ds) =
      (f.activate q i vs).bind fun d => align ds ((f.expand q i d).map (goal f)) := by
  simp only [next,packet,Nat.one_ne_zero,↓reduceIte,table,List.getElem?_map,
    List.getElem?_eq_getElem i.isLt,Option.map_some,Option.bind_some]
  change (instantiate f.gate _ _ (schema f.headers (f.rules.get i))).bind _ = _
  rw [instantiate_eq]
  cases f.activate q i vs <;> rfl

theorem next_outside (q : f.Question) (i : Nat) (vs : Values) (ds : List Receipt)
    (miss : ¬ i < f.rules.length) :
    next f.gate (table f) (goal f q,.rule i vs ds) = none := by
  simp [next,packet,table,List.getElem?_eq_none (Nat.le_of_not_gt miss)]

private theorem failed (fn : Task → Bool) :
    finish none (((none : Option (List Task)).getD []).map fn) = false := rfl

private theorem finish_align (fn : Task → Bool) (qs : List Goal) (ds : List Receipt) :
    finish (align ds qs) (((align ds qs).getD []).map fn) ↔
      qs.length = ds.length ∧ (qs.zip ds).all fn := by
  by_cases eq : qs.length = ds.length <;> simp [eq,align,finish]

theorem children {n : Nat}
    (ih : ∀ (q : f.Question) (p : Receipt), code p < n → (run f.gate (table f) n (goal f q,p) ↔ (f.replay q p).isSome))
    (qs : List f.Question) (ds : List Receipt) (small : ∀ d ∈ ds, code d < n) :
    (qs.map (goal f)).length = ds.length ∧
      ((qs.map (goal f)).zip ds).all (run f.gate (table f) n) ↔ (f.forest qs ds).isSome := by
  induction qs generalizing ds with
  | nil => cases ds <;> simp [Family.forest]
  | cons q qs rest =>
    cases ds with
    | nil => simp [Family.forest]
    | cons d ds =>
      have head := ih q d (small d List.mem_cons_self)
      have tail := rest ds (fun x mem => small x (List.mem_cons_of_mem d mem))
      simp only [List.map_cons,List.length_cons,Nat.succ.injEq,List.zip_cons_cons,
        List.all_cons,Bool.and_eq_true,head,Family.forest]
      rw [and_left_comm,tail]
      cases f.replay q d <;> cases f.forest qs ds <;> simp

private theorem isSome_after {A B : Type} (x : Option A) (fn : A → B) :
    (x.bind fun a => some (fn a)).isSome = x.isSome := by
  cases x <;> rfl

theorem run_iff (n : Nat) (q : f.Question) (p : Receipt) (enough : code p < n) :
    run f.gate (table f) n (goal f q,p) ↔ (f.replay q p).isSome := by
  induction n generalizing q p with
  | zero => omega
  | succ n ih =>
    rw [run]
    cases p with
    | hyp i =>
      simp only [Family.replay,Option.bind_eq_bind,Option.pure_def,isSome_after]
      erw [← local_iff f q.hyps q.concl i]
      by_cases ok : ((show List f.J from q.hyps).map (fact f))[i]? = some (fact f q.concl) <;>
        simp [next,packet,goal,finish,ok]
    | rule i vs ds =>
      rw [Family.replay]
      by_cases ok : i < f.rules.length
      · rw [next_rule f q ⟨i,ok⟩ vs ds,dite_eq_left ok]
        cases h : f.activate q ⟨i,ok⟩ vs with
        | none => simp [h,finish]
        | some d =>
          simp only [Option.bind_eq_bind,Option.bind_some,h,Option.pure_def,isSome_after]
          rw [finish_align]
          exact children f ih _ _ (fun x hx =>
            (child_lt i vs hx).trans_le (Nat.le_of_lt_succ enough))
      · rw [next_outside f q i vs ds ok,dite_eq_right ok,failed]
        rfl

theorem verify_iff (q : f.Question) (p : Receipt) :
    verify f.gate (table f) (goal f q,p) ↔ (f.replay q p).isSome :=
  run_iff f _ q p (Nat.lt_succ_self _)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
