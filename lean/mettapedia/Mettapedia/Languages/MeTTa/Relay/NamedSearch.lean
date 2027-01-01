module

public import Mettapedia.Languages.MeTTa.Relay.SearchEquations

/-!
# Resolving lexical choice in a scoped equation

An identifier can be a written name or a slot in the open record
containing a clause. Binding a value shadows that identifier in the
continuation alone. A name of the wrong sort cannot see through the
shadow to an earlier binding. The same rule handles chain and let.

The interpreter on names is defined independently of scope resolution.
The comparison works for any effects and any interpretation of the calls,
so the result can be used before answers to the guards are known.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ScopedSearch

open Mettapedia.OSLF.Binding TypeModel Kind

inductive Spelling where
  | letForm | chainForm

/-- Only the concrete presentation distinguishes the two spellings.
Both are one lexical binder with a producer and a scope. -/
inductive Phrase (Key : Type) : Kind → Type where
  | ref {s : Kind} (name : Key) : Phrase Key s
  | zero {s : Kind} (f : Word [] s) : Phrase Key s
  | one {a s : Kind} (f : Word [a] s) (x : Phrase Key a) : Phrase Key s
  | two {a b s : Kind} (f : Word [a,b] s) (x : Phrase Key a) (y : Phrase Key b) : Phrase Key s
  | three {a b c s : Kind} (f : Word [a,b,c] s)
      (x : Phrase Key a) (y : Phrase Key b) (z : Phrase Key c) : Phrase Key s
  | empty {s : Kind} : Phrase Key s
  | branch {s : Kind} (test : Phrase Key flag) (yes no : Phrase Key s) : Phrase Key s
  | localValue {a s : Kind} (form : Spelling) (name : Key)
      (source : Phrase Key a) (body : Phrase Key s) : Phrase Key s

namespace Phrase
variable {Key : Type} [DecidableEq Key] {Γ : List Kind} {s a : Kind} {F : Type → Type}

abbrev Names (Key : Type) (Γ : List Kind) := ∀ i, Key → Option (Var Γ i)

def noneBound : Names Key [] := fun _ _ => none

def push (a : Kind) (name : Key) (outer : Names Key Γ) : Names Key (a :: Γ) :=
  fun i k =>
    if k = name then
      if h : a = i then by subst i; exact some .zero else none
    else (outer i k).map .succ

def read {Γ : List Kind} (ctx : Names Key Γ) : {s : Kind} → Phrase Key s → Option (Body Γ s)
  | _, .ref x => (ctx _ x).map get
  | _, .zero f => some (op₀ f)
  | _, .one f x => (read ctx x).map (op₁ f)
  | _, .two f x y => do pure (op₂ f (← read ctx x) (← read ctx y))
  | _, .three f x y z => do pure (op₃ f (← read ctx x) (← read ctx y) (← read ctx z))
  | _, .empty => some ScopedSearch.empty
  | _, .branch test yes no => do
    pure (ScopedSearch.branch (← read ctx test) (← read ctx yes) (← read ctx no))
  | _, .localValue (a := a) _ x v t => do
    pure (letE (← read ctx v) (← read (push a x ctx) t))

/-- A direct evaluation environment. Values for unmentioned names are
arbitrary. The result below will establish their irrelevance. -/
abbrev Store (Key : Type) (F : Type → Type) := ∀ i, Key → F (Val i)

def update (E : Effects F) (ρ : Store Key F) (x : Key) (v : Val a) : Store Key F :=
  fun i k =>
    if k = x then
      if h : a = i then E.ret (h ▸ v) else E.fail
    else ρ i k

def run (E : Effects F) (δ : Methods F) (ρ : Store Key F) :
    {s : Kind} → Phrase Key s → F (Val s)
  | _, .ref x => ρ _ x
  | _, .zero f => link E δ f .unit
  | _, .one f x => E.feed (run E δ ρ x) fun i => link E δ f (i,.unit)
  | _, .two f x y => E.feed (run E δ ρ x) fun i =>
    E.feed (run E δ ρ y) fun j => link E δ f (i,j,.unit)
  | _, .three f x y z => E.feed (run E δ ρ x) fun i =>
    E.feed (run E δ ρ y) fun j =>
      E.feed (run E δ ρ z) fun k => link E δ f (i,j,k,.unit)
  | _, .empty => E.fail
  | _, .branch test yes no => E.feed (run E δ ρ test) fun b =>
    if b then run E δ ρ yes else run E δ ρ no
  | _, .localValue _ x v t => E.feed (run E δ ρ v) fun u => run E δ (update E ρ x u) t

def AgreesAt (ctx : Names Key Γ) (ρ : Store Key F) (env : Env dataModel F Γ) : Prop :=
  ∀ i k v, ctx i k = some v → ρ i k = env i v

theorem under (E : Effects F) {ctx : Names Key Γ} {ρ : Store Key F} {env : Env dataModel F Γ}
    (ok : AgreesAt ctx ρ env) (x : Key) (value : Val a) :
    AgreesAt (push a x ctx) (update E ρ x value) (.cons (E.ret value) env) := by
  intro i k v found
  by_cases eq : k = x
  · subst k
    by_cases same : a = i
    · subst i
      simp only [push, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at found
      subst v
      simp [update, Valuation.cons]
    · simp [push, same] at found
  · simp [push, eq] at found
    obtain ⟨w, hw, rfl⟩ := found
    simpa [update, eq, Valuation.cons] using ok _ _ _ hw

theorem resolved (E : Effects F) (δ : Methods F) (t : Phrase Key s)
    (ctx : Names Key Γ) (ρ : Store Key F) (env : Env dataModel F Γ) (code : Body Γ s)
    (found : read ctx t = some code) (ok : AgreesAt ctx ρ env) :
    run E δ ρ t = eval E (link E δ) code env := by
  induction t generalizing Γ ρ with
  | ref x =>
    simp [read] at found
    obtain ⟨v,h,rfl⟩ := found
    exact ok _ _ _ h
  | zero | empty =>
    simp [read] at found
    subst code
    rfl
  | one f x ih =>
    simp [read] at found
    obtain ⟨u,h,rfl⟩ := found
    rw [run, eval_unary, ih ctx ρ env u h ok]
  | two f x y ix iy =>
    rw [read] at found
    cases hx : read ctx x <;> cases hy : read ctx y <;> simp [hx,hy] at found
    subst code
    rw [run, eval_binary, ix ctx ρ env _ hx ok, iy ctx ρ env _ hy ok]
  | three f x y z ix iy iz =>
    rw [read] at found
    cases hx : read ctx x <;> cases hy : read ctx y <;> cases hz : read ctx z <;>
      simp [hx,hy,hz] at found
    subst code
    rw [run, eval_ternary, ix ctx ρ env _ hx ok, iy ctx ρ env _ hy ok, iz ctx ρ env _ hz ok]
  | branch test yes no it iy ineg =>
    rw [read] at found
    cases hx : read ctx test <;> cases hy : read ctx yes <;> cases hz : read ctx no <;>
      simp [hx,hy,hz] at found
    subst code
    rw [run, eval_branch, it ctx ρ env _ hx ok, iy ctx ρ env _ hy ok, ineg ctx ρ env _ hz ok]
  | @localValue a _ form x v t iv it =>
    rw [read] at found
    cases hv : read ctx v <;> cases ht : read (push a x ctx) t <;> simp [hv,ht] at found
    subst code
    rw [run, eval_let, iv ctx ρ env _ hv ok]
    apply congrArg
    funext u
    exact it _ _ _ _ ht (under E ok x u)

/-- Names in order of increasing distance from the body. -/
inductive Locals (Key : Type) : List Kind → Type where
  | nil : Locals Key []
  | cons {s : Kind} {Γ : List Kind} (name : Key) (rest : Locals Key Γ) : Locals Key (s :: Γ)

def Locals.append {Δ : List Kind} :
    {Γ : List Kind} → Locals Key Γ → Locals Key Δ → Locals Key (Γ ++ Δ)
  | _, .nil, ys => ys
  | _, .cons name xs, ys => .cons name (xs.append ys)

def Locals.keys : {Γ : List Kind} → Locals Key Γ → List Key
  | _, .nil => []
  | _, .cons x rest => x :: rest.keys

def Locals.scope : {Γ : List Kind} → Locals Key Γ → Names Key Γ
  | _, .nil => noneBound
  | _, .cons (s := s) x rest => push s x rest.scope

def Locals.store (E : Effects F) : {Γ : List Kind} →
    Locals Key Γ → Context Γ → Store Key F
  | _, .nil, _ => fun _ _ => E.fail
  | _, .cons (s := s) x rest, ρ =>
    update E (rest.store E fun i v => ρ i (.succ v)) x (ρ s .zero)

theorem Locals.bound (E : Effects F) :
    ∀ {Γ : List Kind} (keys : Locals Key Γ) (ρ : Context Γ),
      AgreesAt keys.scope (keys.store E ρ) (fun i v => E.ret (ρ i v))
  | _, .nil, _ => by intro i k v; cases v
  | _, .cons (s := s) x rest, ρ => by
    have same := under E (Locals.bound E rest (fun i v => ρ i (.succ v))) x (ρ s .zero)
    intro i k v eq
    have agree := same _ _ _ eq
    cases v <;> exact agree

/-- Linear head patterns. Repeated names would impose equality constraints,
so the reader rejects them instead of inventing a second parameter. -/
inductive Head (Key : Type) : List Kind → List Kind → Type where
  | done : Head Key [] []
  | var {xs Γ : List Kind} {s : Kind} (x : Key) (tail : Head Key xs Γ) :
      Head Key (s :: xs) (Γ ++ [s])
  | nil {xs Γ : List Kind} (tail : Head Key xs Γ) : Head Key (stack :: xs) Γ
  | cell {xs Γ : List Kind} (head tail : Key) (rest : Head Key xs Γ) :
      Head Key (stack :: xs) (Γ ++ [stack,num])

def Head.pattern : {xs Γ : List Kind} → Head Key xs Γ → Pattern xs Γ
  | _, _, .done => .done
  | _, _, .var _ p => .var p.pattern
  | _, _, .nil p => .nil p.pattern
  | _, _, .cell _ _ p => .cell p.pattern

def Head.locals : {xs Γ : List Kind} → Head Key xs Γ → Locals Key Γ
  | _, _, .done => .nil
  | _, _, .var x p => p.locals.append (.cons x .nil)
  | _, _, .nil p => p.locals
  | _, _, .cell h t p => p.locals.append (.cons t (.cons h .nil))

variable {xs : List Kind}

structure Row (Key : Type) (xs : List Kind) (s : Kind) where
  ctx : List Kind
  lhs : Head Key xs ctx
  rhs : Phrase Key s

def row (lhs : Head Key xs Γ) (rhs : Phrase Key s) : Row Key xs s := ⟨Γ,lhs,rhs⟩

def Row.read (cl : Row Key xs s) : Option (Equation xs s) :=
  if cl.lhs.locals.keys.Nodup then
    (Phrase.read cl.lhs.locals.scope cl.rhs).map (equation cl.lhs.pattern)
  else none

def Row.enter (E : Effects F) (δ : Methods F) (cl : Row Key xs s) (args : Inputs xs) :
    List (F (Val s)) :=
  (select cl.lhs.pattern args).map (fun ρ => run E δ (cl.lhs.locals.store E ρ) cl.rhs)

theorem Row.resolution (E : Effects F) (δ : Methods F) {cl : Row Key xs s}
    {code : Equation xs s} (ok : cl.read = some code) (args : Inputs xs) :
    cl.enter E δ args =
      (select code.pattern args).map fun ρ =>
        eval E (link E δ) code.body (fun i v => E.ret (ρ i v)) := by
  unfold Row.read at ok
  split at ok
  · obtain ⟨t, h, rfl⟩ := Option.map_eq_some_iff.mp ok
    apply List.map_congr_left
    intro ρ _
    exact resolved E δ _ _ _ _ t h (cl.lhs.locals.bound E ρ)
  · contradiction

/-- A direct reading of the written clause list, preserving failed
matches, repeated occurrences and the selected traversal convention. -/
def executeRows (E : Effects F) (δ : Methods F) (order : Order)
    (rows : List (Row Key xs s)) (args : Inputs xs) : List (F (Val s)) :=
  (order.arrange rows).flatMap fun c => c.enter E δ args

def compile : List (Row Key xs s) → Option (Equations xs s)
  | [] => some []
  | c :: cs => do pure ((← c.read) :: (← compile cs))

theorem compile_correct (E : Effects F) (δ : Methods F) (order : Order)
    (args : Inputs xs) : ∀ {rows : List (Row Key xs s)} {code : Equations xs s},
    compile rows = some code →
    executeRows E δ order rows args = instances E (link E δ) select order code args
  | [], _, h => by
    simp [compile] at h
    subst_vars
    cases order <;> rfl
  | c :: cs, _, h => by
    rw [compile] at h
    cases head : c.read <;> cases tail : compile cs <;> simp [head,tail] at h
    subst_vars
    have recur := compile_correct E δ order args tail
    have single := Row.resolution E δ head args
    cases order <;>
      simp only [executeRows, instances, Order.arrange, List.reverse_cons, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, single] at recur ⊢ <;>
      rw [recur]


abbrev Definitions (Key : Type) := ∀ {xs s}, Name xs s → List (Row Key xs s)

def atDepth (program : Definitions Key) (order : Order) (cut : Methods List) :
    Nat → Methods List
  | 0 => cut
  | d + 1 => fun name args =>
    (executeRows lists (atDepth program order cut d) order (program name) args).flatten

/-- Linking commutes with every recursive approximation. In particular
the observable depth does not depend on the written names of the slots. -/
theorem linked (program : Definitions Key) (target : Source)
    (readAll : ∀ {xs s} (name : Name xs s), compile (program name) = some (target name))
    (order : Order) (cut : Methods List) (depth : Nat) :
    @atDepth Key _ program order (@cut) depth = @unfoldCalls target order (@cut) depth := by
  induction depth with
  | zero => rfl
  | succ d ih =>
    funext xs s name args
    rw [atDepth, unfoldCalls]
    simp only [ih]
    exact congrArg List.flatten (compile_correct lists _ order args (readAll name))

/-- The producer of a shadowing binder still sees the incoming value.
In the body the same textual name refers to the new slot. -/
theorem shadow (k : Key) (form : Spelling) :
    read (push num k noneBound)
      (.localValue form k (.ref (s := num) k) (.ref (s := num) k)) =
        some (letE (get .zero) (get .zero)) := by
  simp [read, push]

/-- An inner declaration of a different sort also hides the outer one. -/
theorem bad_shadow (k : Key) (form : Spelling) :
    read (push num k noneBound)
      (.localValue form k (.zero (.bool true)) (.ref (s := num) k)) = none := by
  simp [read, push]

end Phrase

end Mettapedia.Languages.MeTTa.Relay.ScopedSearch

