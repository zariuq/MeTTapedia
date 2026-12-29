module

public import Mettapedia.Languages.MeTTa.Relay.ExperimentPlans

/-!
# Reopening the exact prefix of a typed experiment

An unfinished sequence retains its unselected continuation beneath
the new reply binder. A resumed plan is actual guest syntax: it may
be inspected, compiled or presented with a different policy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ExperimentPlans.Frontier

open Handler
variable {Γ Δ : Context} {a b : Ty}

def numeral : Nat → Value Γ .count
  | 0 => .zero
  | k+1 => .succ (numeral k)

def literal : (a : Ty) → Val a → Value Γ a
  | .count, n => numeral n
  | .bit, x => .bit x
  | .pair a b, (x,y) => .pair (literal a x) (literal b y)

theorem numeral_read (ρ : Env Γ) (k : Nat) :
    (numeral k).read ρ = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem literal_read (ρ : Env Γ) (v : Val a) :
    (literal a v).read ρ = v := by
  induction a with
  | count => exact numeral_read ρ v
  | bit => rfl
  | pair a b ha hb =>
    obtain ⟨x,y⟩ := v
    exact congrArg₂ Prod.mk (ha x) (hb y)

def close (ρ : Env Γ) : Sub Γ Δ := fun {a} i => literal a (ρ i)

theorem close_env (ρ : Env Γ) (η : Env Δ) : @Sub.env _ _ (close ρ) η = @ρ := by
  funext a i
  exact literal_read η _

inductive Front (a : Ty) where
  | done (value : Val a)
  | halted
  | wait (n : Nat) (body : Plan [.bit] a)

def front : {Γ : Context} → {a : Ty} → Plan Γ a → Env Γ → Front a
  | _,_,.ret v,ρ => .done (v.read ρ)
  | _,_,.abort,_ => .halted
  | _,_,.localV v rest,ρ => front rest (push ρ (v.read ρ))
  | _,_,.measure d body,ρ => .wait (d.read ρ) (body.subst (Sub.under (close ρ)))
  | _,_,.branch test t u,ρ => if (show Bool from test.read ρ) then front t ρ else front u ρ
  | _,_,.seq t u,ρ =>
    match front t ρ with
    | .done v => front u (push ρ v)
    | .halted => .halted
    | .wait q body => .wait q (.seq body (u.subst (Sub.under (close ρ))))

def resume (body : Plan [.bit] a) (b : Bool) : Plan [] a :=
  body.subst (replace (.bit b))

def expose : Front a → Code a
  | .done v => .ret v
  | .halted => .fail
  | .wait q body => .ask q (fun b => (resume body b).compile empty)

theorem under (t : Plan (a :: Γ) b) (ρ : Env Γ) (η : Env Δ) (x : Val a) :
    (t.subst (Sub.under (close ρ))).compile (push η x) = t.compile (push ρ x) := by
  rw [Plan.compile_subst,Sub.push_env,close_env]

theorem resumed (body : Plan [.bit] a) (x : Bool) :
    (resume body x).compile empty = body.compile (push (a := .bit) empty x) :=
  body.open_argument (.bit x) empty


/-- One step of inspection suffices to realize the full tree of
requests. The policy need not be known yet. -/
theorem correct (p : Plan Γ a) (ρ : Env Γ) :
    expose (front p ρ) = p.compile ρ := by
  induction p with
  | ret | abort => rfl
  | localV v next ih => exact ih _
  | measure d next ih =>
    simp only [front,expose,Plan.compile]
    apply congrArg (Program.ask _)
    funext b
    rw [resumed]
    exact under next ρ empty b
  | branch v p q yes no =>
    simp only [front,Plan.compile]
    split
    · exact yes _
    · exact no _
  | seq p next earlier later =>
    simp only [front, Plan.compile, ← earlier ρ]
    cases front p ρ with
    | done x => exact later _
    | halted => rfl
    | wait q body =>
      simp only [expose,continueWith]
      apply congrArg (Program.ask _)
      funext bit
      rw [resumed,resumed]
      simp only [Plan.compile,under]


def after (w : Policy) : Plan [] a → History → Option (Plan [] a)
  | t, [] => some t
  | t, (q,b) :: rest =>
    match front t empty with
    | .wait d body =>
      if d = q ∧ w q = b then after w (resume body b) rest else none
    | _ => none

variable {w w' : Policy} {x y : Plan [] a} {h rest : History}

theorem after_append (w : Policy) (t : Plan [] a) (past future : History) :
    after w t (past ++ future) = (after w t past).bind (fun u => after w u future) := by
  induction past generalizing t with
  | nil => rfl
  | cons event past ih =>
    obtain ⟨q,b⟩ := event
    simp only [List.cons_append,after]
    cases front t empty <;> try rfl
    rename_i d body
    by_cases h : d = q ∧ w q = b <;> simp [h,ih]


theorem follows_iff {t : Plan [] a} {xs : History} {r : Option (Val a)} :
    Follows w (t.compile empty) xs r ↔ t.run w empty = (xs,r) := by
  constructor
  · intro step
    obtain ⟨hl,hr⟩ := (compiled w t empty).unique step
    exact Prod.ext hl hr
  intro eq
  have observed := compiled w t empty
  rw [eq] at observed
  exact observed

theorem request_iff {q d : Nat} {b : Bool} {k : Bool → Code a} {r : Option (Val a)} :
    Follows w (.ask d k) ((q,b)::rest) r ↔
      d = q ∧ w q = b ∧ Follows w (k b) rest r := by
  constructor
  · intro h
    cases h with
    | request h => exact ⟨rfl,rfl,h⟩
  rintro ⟨rfl,rfl,later⟩
  exact .request later

/-- No earlier reply is performed by the residual, and no new
outcome can appear when the residual is attached to its prefix. -/
theorem finish_iff (w : Policy) (t : Plan [] a) (past future : History) (r : Option (Val a)) :
    t.run w empty = (past ++ future,r) ↔
      ∃ u, after w t past = some u ∧ u.run w empty = (future,r) := by
  induction past generalizing t with
  | nil => simp [after]
  | cons event past ih =>
    obtain ⟨q,b⟩ := event
    rw [← follows_iff,← correct, List.cons_append,after]
    cases front t empty with
    | done v | halted =>
      constructor
      · intro h; cases h
      · simp
    | wait d body =>
      rw [expose,request_iff,follows_iff,ih]
      by_cases accept : d = q ∧ w q = b
      · simp [accept.1,accept.2]
      simp only [ite_eq_right accept]
      simp [← and_assoc,accept]


theorem accepted_replies (ok : after w x h = some y) : Agrees w h := by
  generalize e : y.run w empty = endState
  obtain ⟨suffix,result⟩ := endState
  have full := (finish_iff w x h suffix result).mpr ⟨y,ok,e⟩
  have valid := (compiled w x empty).reads
  rw [full] at valid
  exact fun q b member => valid q b (List.mem_append_left _ member)

theorem keep (old : after w x h = some y) (ok : Agrees w' h) :
    after w' x h = some y := by
  induction h generalizing x with
  | nil => exact old
  | cons event past ih =>
    obtain ⟨q,b⟩ := event
    rw [after] at old ⊢
    generalize front x empty = page at old ⊢
    cases page with
    | done | halted => contradiction
    | wait d body =>
      dsimp only at old ⊢
      split_ifs at old with cond
      · simp only [cond.1,ok q b List.mem_cons_self,true_and,↓reduceIte]
        exact ih old (fun i r used => ok i r (List.mem_cons_of_mem _ used))


/-- A new policy can adopt the prefix precisely when its answers
agree there. In that case even the residual syntax is unchanged. -/
theorem reopen_iff (old : after w x h = some y) :
    (after w' x h).isSome ↔ Agrees w' h := by
  constructor
  · intro yes
    exact accepted_replies (Option.some_get yes).symm
  · intro same
    rw [keep old same]
    rfl

theorem restart (old : after w x h = some y) (same : Agrees w' h) :
    x.run w' empty = (h ++ (y.run w' empty).1, (y.run w' empty).2) := by
  exact (finish_iff ..).mpr ⟨y,keep old same,rfl⟩

/-- Rewrites may change the syntax of a continuation. Transfer the
remaining *request tree*, not the previous syntax or its authority. -/
theorem residual {x' : Plan [] a} (program : x.compile empty = x'.compile empty)
    (past : after w x h = some y) :
    ∃ z, after w x' h = some z ∧ y.compile empty = z.compile empty := by
  induction h generalizing x x' with
  | nil =>
    cases Option.some.inj past
    exact ⟨x',rfl,program⟩
  | cons event tail ih =>
    obtain ⟨q,b⟩ := event
    rw [← correct,← correct x'] at program
    rw [after] at past ⊢
    generalize front x empty = left at past program
    generalize front x' empty = right at program ⊢
    cases left with
    | done | halted => contradiction
    | wait d body =>
      dsimp only at past
      split_ifs at past with valid
      cases right with
      | done | halted => contradiction
      | wait e later =>
        simp only [expose,Program.ask.injEq] at program
        obtain ⟨rfl,same⟩ := program
        simp only [valid]
        exact ih (congrFun (eq_of_heq same) b) past


/-- A semantic rewrite need not preserve suspended syntax. A new
policy and a rewritten plan can jointly adopt a history exactly when
the new policy agrees on the readings so far. -/
theorem rewrite_and_revise {x' : Plan [] a} (move : Step x x')
    (past : after w x h = some y) :
    (∃ z, after w' x' h = some z ∧ y.compile empty = z.compile empty) ↔
      Agrees w' h := by
  constructor
  · rintro ⟨z,ok,_⟩
    exact accepted_replies ok
  · intro agreed
    exact residual (move.same empty) (keep past agreed)

namespace Examples

def readings : Plan [] (.pair .bit .bit) :=
  .seq (.measure .zero (.ret (.var .here)))
    (.measure Controls.one (.ret (.pair (.var (.prior .here)) (.var .here))))

def remaining : Plan [] (.pair .bit .bit) :=
  .seq (.ret (.bit false))
    (.measure Controls.one (.ret (.pair (.var (.prior .here)) (.var .here))))

theorem reuse_first :
    after Controls.strict readings [(0,false)] = some remaining ∧
    after Controls.lenient readings [(0,false)] = some remaining ∧
    remaining.run Controls.strict empty = ([(1,false)],some (false,false)) ∧
    remaining.run Controls.lenient empty = ([(1,true)],some (false,true)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem reject_prefix :
    after Controls.lenient readings [(0,false),(1,false)] = none ∧
    after Controls.strict readings [(1,false)] = none ∧
    after Controls.lenient readings [(0,false),(1,true),(1,true)] = none :=
  ⟨rfl,rfl,rfl⟩

end Examples

end Mettapedia.Languages.MeTTa.Relay.ExperimentPlans.Frontier
