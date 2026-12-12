module

public import Mettapedia.Languages.HOLLight.PrimitiveTransport
public import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaBinding

/-! # A shared, scope-indexed HOL syntax arena

A row can refer to any earlier row, with the sort and binder scope checked at
use. A binder is identified by its physical row address. A term passed from an
outer binder into an inner one uses explicit weakening. Substitution and beta
rows compute terms; logical inference and theory authority belong to the proof
receiver. Constants and type operators retain their OpenTheory provenance.
-/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

local instance : DecidableEq Ty := fun a b =>
  decidable_of_iff (Ty.same a b = true) (Ty.same_eq_true_iff a b)

abbrev Scope := List (Nat × Ty)

inductive Value where
  | ty (type : Ty)
  | op (symbol : TypeOp)
  | const (symbol : Const)
  | scope (binders : Scope)
  | term (binders : Scope) (body : DBTerm)
  | termMap (entry : SourceSubstitution.TermMaplet)
  | typeMap (entry : Ty × Ty)

abbrev Cache := Array Value

inductive Head where
  | tyVar (name : Name)
  | opSymbol (symbol : TypeOp)
  | constSymbol (symbol : Const)
  | tyApp
  | rootScope
  | binder
  | free (name : Name)
  | constant
  | bound (binder : Nat)
  | app
  | abs
  | weaken
  | beta
  | termMap
  | typeMap
  | inst
  | instType

structure Row where
  head : Head
  refs : List Nat

def readTy (cache : Cache) (i : Nat) : Option Ty := do
  let .ty t ← cache[i]? | none
  return t

def readOp (cache : Cache) (i : Nat) : Option TypeOp := do
  let .op o ← cache[i]? | none
  return o

def readConst (cache : Cache) (i : Nat) : Option Const := do
  let .const c ← cache[i]? | none
  return c

def readClosed (cache : Cache) (i : Nat) : Option CanonicalTerm := do
  let .term [] t ← cache[i]? | none
  CanonicalTerm.ofDB? t

/-- A partial operation paired with the relational reading of its result. -/
structure Reading (α : Type) where
  run : Option α
  means : α → Prop
  iff_means : ∀ a, run = some a ↔ means a

namespace Reading

def give (a : α) : Reading α :=
  ⟨some a, fun b => a = b, by simp⟩

def refuse : Reading α :=
  ⟨none, fun _ => False, by simp⟩

def bindR (p : Reading α) (next : α → Reading β) : Reading β where
  run := p.run.bind fun a => (next a).run
  means b := ∃ a, p.means a ∧ (next a).means b
  iff_means b := by simp only [Option.bind_eq_some_iff, p.iff_means, (next _).iff_means]

instance : Monad Reading where
  pure := give
  bind := bindR

def require (p : Prop) [Decidable p] : Reading Unit :=
  ⟨if p then some () else none, fun _ => p, by intro x; cases x; by_cases h : p <;> simp [h]⟩

def each (f : α → Reading β) : List α → Reading (List β)
  | [] => pure []
  | a :: as => do
    let x ← f a
    let xs ← each f as
    return x :: xs

def asTy : Value → Reading Ty
  | .ty t => pure t
  | _ => refuse

def asTermMap : Value → Reading SourceSubstitution.TermMaplet
  | .termMap e => pure e
  | _ => refuse

def asTypeMap : Value → Reading (Ty × Ty)
  | .typeMap e => pure e
  | _ => refuse

def closed (t : DBTerm) : Reading CanonicalTerm :=
  ⟨CanonicalTerm.ofDB? t, fun c => c.term = t, CanonicalTerm.ofDB?_eq_some_iff t⟩

def contract (t : CanonicalTerm) : Reading CanonicalTerm :=
  ⟨t.betaReduce?, CanonicalTerm.BetaReductionSemantics t, CanonicalTerm.betaReduce?_eq_some_iff t⟩

def substitution (entries : List SourceSubstitution.TermMaplet) : Reading TypeCorrectTermSubstitution where
  run := SourceSubstitution.admitTermSubstitution entries
  means σ := SourceSubstitution.TermMapletsAdmissible entries ∧
    σ.raw = SourceSubstitution.termSubstitution entries
  iff_means σ := by
    constructor
    · intro h
      exact ⟨(SourceSubstitution.admitTermSubstitution_isSome_iff entries).mp (by simp [h]),
        SourceSubstitution.admittedTermSubstitution_raw h⟩
    · rintro ⟨valid, raw⟩
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
        ((SourceSubstitution.admitTermSubstitution_isSome_iff entries).mpr valid)
      have same := (SourceSubstitution.admittedTermSubstitution_raw hs).trans raw.symm
      cases s; cases σ; cases same; exact hs

def term (s : Scope) (t : DBTerm) : Reading Value where
  run := if (t.inferType (s.map Prod.snd)).isSome then some (.term s t) else none
  means v := (∃ type, t.inferType (s.map Prod.snd) = some type) ∧ v = .term s t
  iff_means v := by
    cases h : t.inferType (s.map Prod.snd) <;> simp [eq_comm]

/-- A bound-variable address denotes the nearest binder with that physical identity. -/
def index (id : Nat) : Scope → Reading Nat
  | [] => refuse
  | (binder, _) :: rest => if binder = id then pure 0 else do return (← index id rest) + 1

end Reading

/-- A type instance changes binder annotations while retaining binder origins. -/
def instantiateScope (es : List (Ty × Ty)) (s : Scope) : Scope :=
  s.map fun (id,t) => (id,(SourceSubstitution.typeSubstitution es).apply t)

open Reading in
def interpret (pc : Nat) : Head → List Value → Reading Value
  | .tyVar n, [] => pure (.ty (.var n))
  | .opSymbol o, [] => pure (.op o)
  | .constSymbol c, [] => pure (.const c)
  | .tyApp, .op o :: args => do return .ty (.op o (← each asTy args))
  | .rootScope, [] => pure (.scope [])
  | .binder, [.scope s, .ty domain] => pure (.scope ((pc,domain) :: s))
  | .free name, [.scope s, .ty t] => pure (.term s (.free ⟨name,t⟩))
  | .constant, [.scope s, .const c, .ty t] => pure (.term s (.const c t))
  | .bound b, [.scope s] => do return .term s (.bound (← index b s))
  | .app, [.term s f, .term u a] => do require (s = u); term s (.app f a)
  | .abs, [.scope ((id,t) :: outer), .term s body] => do
    require (s = (id,t) :: outer); term outer (.abs t body)
  | .weaken, [.scope ((id,t) :: outer), .term s body] => do
    require (s = outer); term ((id,t) :: outer) (ReverseTranslation.shiftLoose 0 body)
  | .beta, [.term [] redex] => do return .term [] (← contract (← closed redex)).term
  | .beta, [.term (p :: outer) (.app (.abs d b) a)] => do
    let s := p :: outer
    require (((DBTerm.app (.abs d b) a).inferType (s.map Prod.snd)).isSome = true)
    term s (OpenBinding.substitute 0 a b)
  | .typeMap, [.ty replacement, .ty key] => pure (.typeMap (replacement,key))
  | .termMap, [.term [] replacement, .term [] (.free key)] => do
    return .termMap (PrimitiveTransport.checkedSource (← closed replacement), .var key.name key.ty)
  | .inst, .term [] input :: entries => do
    let target ← closed input
    let σ ← substitution (← each asTermMap entries)
    return .term [] (σ.apply target).term
  | .inst, .term (p :: outer) input :: entries => do
    let s := p :: outer
    require ((input.inferType (s.map Prod.snd)).isSome = true)
    let σ ← substitution (← each asTermMap entries)
    term s (σ.raw.applyDB input)
  | .instType, .term [] input :: entries => do
    let target ← closed input
    let σ := SourceSubstitution.typeOnlySubstitution (← each asTypeMap entries)
    return .term [] (σ.apply target).term
  | .instType, .term (p :: outer) input :: entries => do
    let s := p :: outer
    require ((input.inferType (s.map Prod.snd)).isSome = true)
    let es ← each asTypeMap entries
    term (instantiateScope es s) ((SourceSubstitution.typeOnlySubstitution es).raw.applyDB input)
  | .instType, .scope s :: entries => do return .scope (instantiateScope (← each asTypeMap entries) s)
  | _, _ => refuse

def step (cache : Cache) (row : Row) : Option Value :=
  (row.refs.mapM (fun i => cache[i]?)).bind (fun vs => (interpret cache.size row.head vs).run)

def replayFrom (cache : Cache) : List Row → Option Cache
  | [] => some cache
  | r :: rs => do replayFrom (cache.push (← step cache r)) rs

def replay := replayFrom #[]

/-- Declarative parent-occurrence selection in the persistent history. -/
inductive Select (past : List Value) : List Nat → List Value → Prop
  | nil : Select past [] []
  | cons {i is v vs} (found : past[i]? = some v) (rest : Select past is vs) :
    Select past (i::is) (v::vs)

theorem select_iff (cache : Cache) (ids : List Nat) (vs : List Value) :
    ids.mapM (fun i => cache[i]?) = some vs ↔ Select cache.toList ids vs := by
  induction ids generalizing vs with
  | nil =>
    constructor
    · intro h; cases h; constructor
    · intro h; cases h; rfl
  | cons i is ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs,hxs,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact .cons (by simpa using hv) ((ih _).mp hxs)
    · intro h
      cases h with
      | cons hv hrest =>
        have found := hv
        rw [Array.getElem?_toList] at found
        rw [found]
        simp [(ih _).mpr hrest]

inductive History : List Value → List Row → List Value → Prop
  | nil (past) : History past [] past
  | cons {past row rest parents value result}
      (selected : Select past row.refs parents)
      (formed : (interpret past.length row.head parents).means value)
      (later : History (past ++ [value]) rest result) :
      History past (row :: rest) result

theorem step_iff (cache : Cache) (row : Row) (v : Value) :
    step cache row = some v ↔ ∃ xs, Select cache.toList row.refs xs ∧
      (interpret cache.size row.head xs).means v := by
  simp only [step, Option.bind_eq_some_iff, select_iff, Reading.iff_means]

theorem replayFrom_iff (cache out : Cache) (rows : List Row) :
    replayFrom cache rows = some out ↔ History cache.toList rows out.toList := by
  induction rows generalizing cache with
  | nil =>
    change some cache = some out ↔ _
    constructor
    · intro h; cases h; constructor
    · intro h
      generalize h1 : cache.toList = xs at h
      generalize h2 : out.toList = ys at h
      cases h
      exact congrArg some (Array.toList_inj.mp (h1.trans h2.symm))
  | cons r rs ih =>
    change (step cache r).bind (fun v => replayFrom (cache.push v) rs) = some out ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v,hv,later⟩
      obtain ⟨parents,select,form⟩ := (step_iff ..).mp hv
      exact .cons select (by simpa using form) (by simpa using (ih _).mp later)
    · intro h
      cases h with
      | cons selected formed later =>
        exact ⟨_,(step_iff ..).mpr ⟨_,selected,by simpa using formed⟩,
          (ih _).mpr (by simpa using later)⟩

theorem replay_iff (rows : List Row) (out : Cache) :
    replay rows = some out ↔ History [] rows out.toList := replayFrom_iff #[] out rows

end Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena
