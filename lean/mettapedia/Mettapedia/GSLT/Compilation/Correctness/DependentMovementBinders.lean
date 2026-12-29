module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSources

/-!
# Recovering the domains of unannotated binding endpoints

Use the declared type of an operator applied to the bound variable.
Earlier operands specialize the dependent domain of the next operand.
Moving out through a binder succeeds only on the exact image of weakening.
The result is a proposal. Formation checks the entire application with its
arguments, including any that did not contribute a domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Binders

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleSource
open MovementTelescopes (Site)

variable {n : ℕ}

/-- Invert weakening. The instance used to obtain a candidate is
irrelevant to the result, since the weakening is checked again. -/
def lower (t : Term (n+1)) : Option (Term n) :=
  let v := inst0 (.lam (.var 0)) t
  if rename wk v = t then some v else none

theorem lower_iff (t : Term (n+1)) (v : Term n) :
    lower t = some v ↔ rename wk v = t := by
  constructor
  · intro h
    simp only [lower] at h
    split at h
    · cases h;assumption
    · contradiction
  · rintro rfl
    simp [lower]

/-- A block has a common domain and a result independent of its members.
The result may still mention variables from the enclosing context. -/
def repeatDomain : ℕ → {n : ℕ} → Term n → Term n → Term n
  | 0,_,_,b => b
  | k+1,_,a,b => .pi a (repeatDomain k (rename wk a) (rename wk b))

def peel : ℕ → {n : ℕ} → Term n → Term n → Option (Term n)
  | 0,_,_,b => some b
  | k+1,_,a,.pi d b => if d = a then (peel k (rename wk a) b).bind lower else none
  | _+1,_,_,_ => none

theorem peel_iff (k : ℕ) (a t b : Term n) :
    peel k a t = some b ↔ repeatDomain k a b = t := by
  induction k generalizing n with
  | zero => simp [peel,repeatDomain,eq_comm]
  | succ k ih =>
    cases t <;> simp only [peel,repeatDomain] <;> simp
    rw [Option.bind_eq_some_iff]
    simp only [ih,lower_iff]
    constructor
    · rintro ⟨rfl,z,ok,rfl⟩
      exact ⟨rfl,ok⟩
    · rintro ⟨rfl,ok⟩
      exact ⟨rfl,_,ok,rfl⟩

inductive Layer
  | single
  | group (width : ℕ)
  deriving DecidableEq, Repr

def layers : Pattern → List Layer
  | .lambda _ t => .single :: layers t
  | .multiLambda w _ t => .group w :: layers t
  | _ => []

def Layer.size : Layer → ℕ
  | .single => 1
  | .group k => k

variable (e : Entry)

/-- Only heads with a known declaration give hints. -/
def spine : {n : ℕ} → Term n → Option (Term n)
  | _,.const c => ((rules e).constantType c).map liftClosed
  | _,.app g a => do
    let some (.pi _ b) := spine g | none
    return inst0 a b
  | _,_ => none

def demands : {n : ℕ} → Fin n → Term n → List (Term n)
  | _,i,.app g a =>
    let here := match a, spine e g with
      | .var j,some (.pi d _) => if j = i then [d] else []
      | _,_ => []
    here ++ demands i g ++ demands i a
  | _,i,.lam b => (demands i.succ b).filterMap lower
  | _,_,_ => []

def domains : ℕ → {n : ℕ} → Term n → List (Term n)
  | 0,_,_ => []
  | k+1,_,.lam b => (demands e 0 b ++ domains k b).filterMap lower
  | _+1,_,_ => []

def abstractOver (next : Suggestions) :
    ℕ → {n : ℕ} → Context n → Term n → Term n → Option (Term n)
  | 0,_,Γ,_,t => next Γ t
  | k+1,_,Γ,a,.lam b =>
    (abstractOver next k (Γ.snoc a) (rename wk a) b).map (.pi a)
  | _+1,_,_,_,_ => none

def propose : List Layer → Suggestions
  | [] => synthesize e (allowance e)
  | p :: ps => fun Γ t => do
    let a :: more := domains e p.size t | none
    guard (more.all fun b => decide (b = a))
    let out ← abstractOver (propose ps) p.size Γ a t
    match p with
    | .single => pure out
    | .group k => do
      guard (peel k a out).isSome
      return out


theorem group_type (k : ℕ) (ps : List Layer) (Γ : Context n) (t out : Term n)
    (ok : propose e (.group k :: ps) Γ t = some out) :
    ∃ a b, repeatDomain k a b = out := by
  rw [propose] at ok
  simp only [Layer.size] at ok
  split at ok
  · rename_i a more _
    by_cases agree : (more.all fun b => decide (b = a)) = true
    · cases h : abstractOver (propose e ps) k Γ a t with
      | none => simp [agree,h] at ok
      | some v =>
        cases success : peel k a v with
        | none => simp [agree,h,success] at ok
        | some b =>
          have same : v = out := by simpa [agree,h,success] using ok
          exact ⟨a,b,((peel_iff ..).mp success).trans same⟩
    · simp [agree] at ok
  · contradiction

/-- Only use the spelling of this endpoint, in the scope of its
own clause. A different telescope can require a different grouping. -/
def atPattern (env : Environment) (Γ : Context n) (t : Term n) (p : Pattern) :
    Option (Term n) := do
  let someNames ← if h : env.size = n then some (h ▸ env.names : Names n) else none
  let x ← expression e someNames p
  guard (x = t)
  propose e (layers p) Γ t

def endpoint (site : Site) (Γ : Context n) (t : Term n) : Option (Term n) := do
  let current ← e.atPosition (some site.afterObjects)
  let c ← clause site.statement
  let p ← parameters current c.arguments
  match c.outcome with
  | .rewriting l r | .equation l r =>
    atPattern current p Γ t l <|> atPattern current p Γ t r
  | .judgment _ => none

/-- If neither endpoint contains an operator to determine its
domain, use the shared type at the selected source reading. -/
def projection (site : Site) (Γ : Context n) (t : Term n) : Option (Term n) := do
  let current ← e.atPosition (some site.afterObjects)
  let m ← IndCompiler.Contextual.Ordinary.ordinary site
  if let [(name,ty)] := m.context then
    guard (m.premises.isEmpty && n == 1)
    let other ← match m.left,m.right with
      | .fvar x,p | p,.fvar x => if x == name then some p else none
      | _,_ => none
    let names : Names n := fun _ => none
    guard (expression current names other = some t)
    let s : Scope n := ⟨Γ,names,fun x => (types current x).map liftClosed,fun _ => 0⟩
    return ← s.sort ty
  guard (n = 0)
  guard (m.context.isEmpty && m.premises.isEmpty)
  let sorts := current.view.filterMap fun v =>
    if v.source.available && v.source.kind == .family && v.source.fields.isEmpty then
      some (Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr.base v.source.label)
    else none
  let alternatives := IndCompiler.Contextual.Ordinary.alternatives sorts m
  let ty ← alternatives[site.origin.reading]?
  let names : Names n := fun _ => none
  guard (expression current names m.left = some t || expression current names m.right = some t)
  let s : Scope n := ⟨Γ,names,fun x => (types current x).map liftClosed,fun _ => 0⟩
  s.sort ty

def advise : Advice := fun e site {_} Γ t =>
  infer e site Γ t <|> endpoint e site Γ t <|> projection e site Γ t

theorem conservative (site : Site) (Γ : Context n) (t a : Term n)
    (prior : infer e site Γ t = some a) : advise e site Γ t = some a := by
  simp [advise,prior]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Binders
