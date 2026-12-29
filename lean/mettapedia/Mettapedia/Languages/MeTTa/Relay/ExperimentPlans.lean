module

public import Mettapedia.Languages.MeTTa.Relay.RetainedAnswers

/-!
# Typed experiment plans as Relay request programs

The context fixes the sorts of names bound by a local definition,
a measurement or the successful result of an earlier plan. A policy
supplies only the replies. Changing it neither changes the syntax nor
casts a value into a new type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ExperimentPlans

open Handler AllResults

inductive Ty where
  | count | bit
  | pair (left right : Ty)

def Val : Ty → Type
  | .count => Nat
  | .bit => Bool
  | .pair a b => Val a × Val b

abbrev Context := List Ty
variable {Γ Δ : Context} {a b : Ty}

inductive Var : Context → Ty → Type where
  | here {a : Ty} {Γ : Context} : Var (a :: Γ) a
  | prior {a b : Ty} {Γ : Context} : Var Γ a → Var (b :: Γ) a

abbrev Env (Γ : Context) := ∀ {a : Ty}, Var Γ a → Val a

def empty : Env [] := fun {_} v => nomatch v
def push (ρ : Env Γ) (x : Val a) : Env (a :: Γ) := fun {_} v => match v with
  | .here => x
  | .prior i => ρ i

inductive Value (Γ : Context) : Ty → Type where
  | var {a : Ty} : Var Γ a → Value Γ a
  | zero : Value Γ .count
  | succ : Value Γ .count → Value Γ .count
  | bit : Bool → Value Γ .bit
  | pair {a b : Ty} : Value Γ a → Value Γ b → Value Γ (.pair a b)

inductive Plan : Context → Ty → Type where
  | ret {Γ : Context} {a : Ty} : Value Γ a → Plan Γ a
  | abort {Γ : Context} {a : Ty} : Plan Γ a
  | localV {Γ : Context} {a b : Ty} : Value Γ a → Plan (a :: Γ) b → Plan Γ b
  | measure {Γ : Context} {a : Ty} : Value Γ .count → Plan (.bit :: Γ) a → Plan Γ a
  | seq {Γ : Context} {a b : Ty} : Plan Γ a → Plan (a :: Γ) b → Plan Γ b
  | branch {Γ : Context} {a : Ty} : Value Γ .bit → Plan Γ a → Plan Γ a → Plan Γ a

def Value.read (ρ : Env Γ) : {a : Ty} → Value Γ a → Val a
  | _, .var i => ρ i
  | _, .zero => Nat.zero
  | _, .succ v => Nat.succ (v.read ρ)
  | _, .bit v => v
  | _, .pair x y => (x.read ρ, y.read ρ)

abbrev Signal (_ : Nat) := Bool
abbrev Policy := Nat → Bool
abbrev Code (a : Ty) := Program Nat Signal (Val a)

def Plan.compile : {Γ : Context} → {a : Ty} → Plan Γ a → Env Γ → Code a
  | _, _, .ret v, ρ => .ret (v.read ρ)
  | _, _, .abort, _ => .fail
  | _, _, .localV v next, ρ => next.compile (push ρ (v.read ρ))
  | _, _, .measure n next, ρ => .ask (n.read ρ) (fun b => next.compile (push (a := .bit) ρ b))
  | _, _, .seq p next, ρ => continueWith (fun v => next.compile (push ρ v)) (p.compile ρ)
  | _, _, .branch test p q, ρ => if (show Bool from test.read ρ) then p.compile ρ else q.compile ρ

abbrev History := List (Nat × Bool)
abbrev Result (a : Ty) := History × Option (Val a)

def Plan.run (w : Policy) : {Γ : Context} → {a : Ty} → Plan Γ a → Env Γ → Result a
  | _, _, .ret v, ρ => ([], some (v.read ρ))
  | _, _, .abort, _ => ([], none)
  | _, _, .localV v next, ρ => next.run w (push ρ (v.read ρ))
  | _, _, .measure n next, ρ =>
    let q := n.read ρ
    let tail := next.run w (push (a := .bit) ρ (w q))
    ((q,w q) :: tail.1, tail.2)
  | _, _, .seq p next, ρ =>
    let (past, result) := p.run w ρ
    match result with
    | none => (past, none)
    | some x =>
      let tail := next.run w (push ρ x)
      (past ++ tail.1, tail.2)
  | _, _, .branch test p q, ρ => if (show Bool from test.read ρ) then p.run w ρ else q.run w ρ

variable {A B : Type} {w w' : Policy} {p : Program Nat Signal A}
    {h : History} {r : Option A}

/-- The deterministic fragment of the request calculus. A choice
does not have a deterministic trace simply because one arm returned. -/
inductive Follows (w : Policy) : Program Nat Signal A → History → Option A → Prop where
  | answer (x : A) : Follows w (.ret x) [] (some x)
  | abort : Follows w .fail [] none
  | request {q : Nat} {k : Bool → Program Nat Signal A} {xs : History} {out : Option A} :
      Follows w (k (w q)) xs out → Follows w (.ask q k) ((q,w q)::xs) out

theorem Follows.thenRun {x : A} {k : A → Program Nat Signal B} {ys : History} {out : Option B}
    (first : Follows w p h (some x)) (next : Follows w (k x) ys out) :
    Follows w (continueWith k p) (h ++ ys) out := by
  generalize result : some x = z at first
  induction first with
  | answer y => cases result; exact next
  | abort => contradiction
  | request _ ih => exact .request (ih result)

theorem Follows.stops (k : A → Program Nat Signal B) (first : Follows w p h none) :
    Follows w (continueWith k p) h none := by
  generalize result : (none : Option A) = z at first
  induction first with
  | answer => contradiction
  | abort => exact .abort
  | request _ ih => exact .request (ih result)


theorem compiled (w : Policy) (t : Plan Γ a) (ρ : Env Γ) :
    Follows w (t.compile ρ) (t.run w ρ).1 (t.run w ρ).2 := by
  induction t with
  | ret v => exact .answer _
  | abort => exact .abort
  | localV v next ih => exact ih _
  | measure n next ih => exact .request (ih _)
  | seq p next earlier later =>
    have step := earlier ρ
    simp only [Plan.run, Plan.compile]
    cases first : p.run w ρ with
    | mk h r =>
      rw [first] at step
      cases r with
      | none => exact Follows.stops _ step
      | some x => exact step.thenRun (later _)
  | branch test p q left right =>
    simp only [Plan.run,Plan.compile]
    split
    · exact left ρ
    · exact right ρ

def Agrees (u : Policy) (xs : History) := ∀ n b, (n,b) ∈ xs → u n = b

theorem Follows.reads (step : Follows w p h r) : Agrees w h := by
  induction step with
  | answer | abort => simp [Agrees]
  | request _ ih =>
    intro i b used
    rcases List.mem_cons.mp used with eq | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rfl
    exact ih i b tail

theorem Follows.move (step : Follows w p h r) (same : Agrees w' h) :
    Follows w' p h r := by
  induction step with
  | answer => exact .answer _
  | abort => exact .abort
  | @request i next xs value prior ih =>
    have here : w' i = w i := same i _ List.mem_cons_self
    have later := ih (fun n b used => same n b (List.mem_cons_of_mem _ used))
    rw [← here] at later ⊢
    exact .request later

theorem Follows.unique {h' : History} {r' : Option A} (step : Follows w p h r)
    (other : Follows w p h' r') : h = h' ∧ r = r' := by
  induction step generalizing h' r' with
  | answer | abort => cases other; exact ⟨rfl,rfl⟩
  | request _ ih =>
    cases other with
    | request rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem replay_iff (t : Plan Γ a) (ρ : Env Γ) :
    t.run w' ρ = t.run w ρ ↔ Agrees w' (t.run w ρ).1 := by
  constructor
  · intro eq
    rw [← eq]
    exact (compiled w' t ρ).reads
  intro valid
  obtain ⟨l,r⟩ := (compiled w' t ρ).unique ((compiled w t ρ).move valid)
  exact Prod.ext l r


def resultBag : Option A → Multiset (Verdict A)
  | none => 0
  | some x => {Verdict.ok x}

theorem Follows.output (step : Follows w p h r) :
    observe (fixed w) p = resultBag r := by
  induction step with
  | answer | abort => rfl
  | request _ ih => rw [observe_fixed_ask]; exact ih

theorem outcome_iff (w : Policy) (t : Plan Γ a) (ρ : Env Γ) (x : Val a) :
    Verdict.ok x ∈ observe (fixed w) (t.compile ρ) ↔ (t.run w ρ).2 = some x := by
  rw [(compiled w t ρ).output]
  cases (t.run w ρ).2 <;> simp [resultBag,eq_comm]


abbrev Sub (Γ Δ : Context) := ∀ {a : Ty}, Var Γ a → Value Δ a

def Value.subst (σ : Sub Γ Δ) : {a : Ty} → Value Γ a → Value Δ a
  | _, .var i => σ i
  | _, .zero => .zero
  | _, .succ v => .succ (v.subst σ)
  | _, .bit v => .bit v
  | _, .pair x y => .pair (x.subst σ) (y.subst σ)

def Sub.env (σ : Sub Γ Δ) (ρ : Env Δ) : Env Γ := fun {_} i => (σ i).read ρ

theorem Value.read_subst (v : Value Γ a) (σ : Sub Γ Δ) (ρ : Env Δ) :
    (v.subst σ).read ρ = v.read (σ.env ρ) := by
  induction v <;> simp only [subst,read, *] <;> rfl

def weaken : Sub Γ (a :: Γ) := fun {_} i => .var (.prior i)
def Sub.under (σ : Sub Γ Δ) : Sub (a :: Γ) (a :: Δ) := fun {_} x => match x with
  | .here => .var .here
  | .prior i => (σ i).subst weaken

theorem Sub.push_env (σ : Sub Γ Δ) (ρ : Env Δ) (v : Val a) :
    @Sub.env _ _ (σ.under (a := a)) (push ρ v) = @push _ a (σ.env ρ) v := by
  funext t i
  cases i with
  | here => rfl
  | prior i =>
    change ((σ i).subst weaken).read (push ρ v) = (σ i).read ρ
    rw [Value.read_subst]
    rfl


def Plan.subst : {Γ Δ : Context} → {a : Ty} → Sub Γ Δ → Plan Γ a → Plan Δ a
  | _,_,_,σ,.ret v => .ret (v.subst σ)
  | _,_,_,_,.abort => .abort
  | _,_,_,σ,.localV v next => .localV (v.subst σ) (next.subst σ.under)
  | _,_,_,σ,.measure q next => .measure (q.subst σ) (next.subst σ.under)
  | _,_,_,σ,.seq p next => .seq (p.subst σ) (next.subst σ.under)
  | _,_,_,σ,.branch v p q => .branch (v.subst σ) (p.subst σ) (q.subst σ)

theorem Plan.compile_subst (p : Plan Γ a) (σ : Sub Γ Δ) (ρ : Env Δ) :
    (p.subst σ).compile ρ = p.compile (σ.env ρ) := by
  induction p generalizing Δ with
  | abort => rfl
  | ret v => simp only [subst,compile,Value.read_subst]
  | localV v next ih =>
    simp only [subst,compile,ih,Sub.push_env,Value.read_subst]
  | measure n next ih =>
    simp only [subst,compile,ih]
    rw [Value.read_subst n σ ρ]
    apply congrArg (Program.ask _)
    funext reply
    rw [Sub.push_env σ ρ (a := .bit) reply]
  | seq p next earlier later =>
    simp only [subst,compile,earlier,later,Sub.push_env]
  | branch v p q yes no =>
    simp only [subst,compile,yes,no]
    rw [Value.read_subst v σ ρ]

def replace (v : Value Γ a) : Sub (a :: Γ) Γ := fun {_} x => match x with
  | .here => v
  | .prior i => .var i

theorem Plan.open_argument (t : Plan (a :: Γ) b) (v : Value Γ a) (ρ : Env Γ) :
    (t.subst (replace v)).compile ρ = t.compile (push ρ (v.read ρ)) := by
  rw [Plan.compile_subst]
  congr 1
  funext t i
  cases i <;> rfl


/-- Rewrites of the typed guest. Branching selects one computation;
it does not sequence the discarded arm. -/
inductive Step : {Γ : Context} → {a : Ty} → Plan Γ a → Plan Γ a → Prop where
  | letBeta {Γ : Context} {a b : Ty} (v : Value Γ a) (p : Plan (a :: Γ) b) :
      Step (.localV v p) (p.subst (replace v))
  | returnBeta {Γ : Context} {a b : Ty} (v : Value Γ a) (p : Plan (a :: Γ) b) :
      Step (.seq (.ret v) p) (p.subst (replace v))
  | pass {Γ : Context} {a : Ty} (p q : Plan Γ a) : Step (.branch (.bit true) p q) p
  | fail {Γ : Context} {a : Ty} (p q : Plan Γ a) : Step (.branch (.bit false) p q) q
  | underLet {Γ : Context} {a b : Ty} (v : Value Γ a) {p q : Plan (a :: Γ) b} :
      Step p q → Step (.localV v p) (.localV v q)
  | underMeasure {Γ : Context} {a : Ty} (n : Value Γ .count) {p q : Plan (.bit :: Γ) a} :
      Step p q → Step (.measure n p) (.measure n q)
  | first {Γ : Context} {a b : Ty} {p q : Plan Γ a} (k : Plan (a :: Γ) b) :
      Step p q → Step (.seq p k) (.seq q k)
  | later {Γ : Context} {a b : Ty} (t : Plan Γ a) {p q : Plan (a :: Γ) b} :
      Step p q → Step (.seq t p) (.seq t q)
  | left {Γ : Context} {a : Ty} (v : Value Γ .bit) {p q : Plan Γ a} (t : Plan Γ a) :
      Step p q → Step (.branch v p t) (.branch v q t)
  | right {Γ : Context} {a : Ty} (v : Value Γ .bit) (t : Plan Γ a) {p q : Plan Γ a} :
      Step p q → Step (.branch v t p) (.branch v t q)


theorem Step.same {t u : Plan Γ a} (move : Step t u) (ρ : Env Γ) :
    t.compile ρ = u.compile ρ := by
  induction move with
  | letBeta v p | returnBeta v p => exact (p.open_argument v ρ).symm
  | pass | fail => rfl
  | underLet v _ ih => exact ih _
  | underMeasure n _ ih =>
    simp only [Plan.compile]
    exact congrArg (Program.ask _) (funext fun _ => ih _)
  | first _ _ ih => exact congrArg (continueWith _) (ih ρ)
  | later _ _ ih => exact congrArg (fun k => continueWith k _) (funext fun _ => ih _)
  | left v _ _ ih | right v _ _ ih => simp only [Plan.compile,ih]

theorem Step.behavior {t u : Plan Γ a} (move : Step t u) (ρ : Env Γ) (w : Policy) :
    t.run w ρ = u.run w ρ := by
  have before := compiled w t ρ
  rw [move.same ρ] at before
  exact Prod.ext (before.unique (compiled w u ρ)).1 (before.unique (compiled w u ρ)).2

/-- Valid after a source rewrite and an edit of the reported policy.
Aborts preserve all requests up to the point of failure. -/
theorem Step.revise {t u : Plan Γ a} (move : Step t u) (ρ : Env Γ) :
    u.run w' ρ = t.run w ρ ↔ Agrees w' (t.run w ρ).1 := by
  rw [← move.behavior ρ w', replay_iff]


namespace Controls

def strict : Policy := fun i => decide (2 ≤ i)
def lenient : Policy := fun i => decide (1 ≤ i)

/-- The policies differ at one reading. The visit may have been in
a discarded branch of the *source*, not in the actual run. -/
theorem border (t : Plan Γ a) (ρ : Env Γ) :
    t.run lenient ρ = t.run strict ρ ↔ 1 ∉ (t.run strict ρ).1.map Prod.fst := by
  rw [replay_iff]
  have prior := (compiled strict t ρ).reads
  constructor
  · intro changed mem
    obtain ⟨⟨n,b⟩,used,eq⟩ := List.mem_map.mp mem
    change n = 1 at eq
    subst n
    exact (by decide : lenient 1 ≠ strict 1) ((changed _ _ used).trans (prior _ _ used).symm)
  intro stable n b h
  have ne : n ≠ 1 := fun e => stable (List.mem_map.mpr ⟨(n,b),h,e⟩)
  rw [← prior _ _ h]
  simp only [lenient,strict,decide_eq_decide]
  omega

def one : Value Γ .count := .succ .zero
def two : Value Γ .count := .succ one

def adaptive : Plan [] (.pair .count .bit) :=
  .seq (.measure one (.branch (.var .here) (.ret two) (.ret .zero)))
    (.measure (.var .here) (.ret (.pair (.var (.prior .here)) (.var .here))))

def converge : Plan [] .count :=
  .measure one (.branch (.var .here) (.ret two)
    (.measure two (.branch (.var .here) (.ret two) (.ret .zero))))

def halted : Plan [] .count :=
  .seq (.measure one (.abort (a := .count))) (.ret .zero)

theorem stages :
    adaptive.run strict empty = ([(1,false),(0,false)],some ((0 : Nat),false)) ∧
    adaptive.run lenient empty = ([(1,true),(2,true)],some ((2 : Nat),true)) :=
  ⟨rfl,rfl⟩

theorem same_answer :
    (converge.run strict empty).2 = some (2 : Nat) ∧
    (converge.run lenient empty).2 = some (2 : Nat) ∧
    converge.run lenient empty ≠ converge.run strict empty := by
  refine ⟨rfl,rfl,?_⟩
  exact fun h => (border _ _).mp h List.mem_cons_self

theorem same_abort :
    halted.run strict empty = ([(1,false)],none) ∧
    halted.run lenient empty = ([(1,true)],none) ∧
    halted.run lenient empty ≠ halted.run strict empty := by
  refine ⟨rfl,rfl,?_⟩
  exact fun h => (border _ _).mp h List.mem_cons_self

def before : Plan [] (.pair .bit .bit) :=
  .measure one (.seq (.ret (.var .here))
    (.measure two (.ret (.pair (.var (.prior .here)) (.var .here)))))

def after : Plan [] (.pair .bit .bit) :=
  .measure one (.measure two (.ret (.pair (.var (.prior .here)) (.var .here))))

def captured : Plan [] (.pair .bit .bit) :=
  .measure one (.measure two (.ret (.pair (.var .here) (.var .here))))

theorem no_capture :
    Step before after ∧ ¬ Step before captured := by
  constructor
  · let t : Plan [.bit,.bit] (.pair .bit .bit) :=
      .measure two (.ret (.pair (.var (.prior .here)) (.var .here)))
    exact .underMeasure one (Step.returnBeta (.var .here) t)
  intro bad
  have wrong := congrArg Prod.snd (bad.behavior empty strict)
  have impossible : some (false,true) = some (true,true) := wrong
  contradiction

end Controls

end Mettapedia.Languages.MeTTa.Relay.ExperimentPlans
