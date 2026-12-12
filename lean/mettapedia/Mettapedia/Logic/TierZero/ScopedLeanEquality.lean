module

public import Mettapedia.Logic.TierZero.ScopedTransform
public import Mettapedia.Languages.Lean.Lean4LeanRungZeroDecision
public import Lean4Lean.Theory.Typing.Basic
public import Lean4Lean.Theory.LevelDecide
import all Mettapedia.Logic.TierZero.ScopedTransform
import all Mettapedia.Languages.Lean.Lean4LeanRungZeroDecision

@[expose] public section

/-! # The Lean4Lean typed equality judgment as scoped inference

Every constructor of the selected Lean4Lean `VEnv.IsDefEq` judgment has a
corresponding rule schema or local-variable reference. Lookup lifts the type
through every crossed binder. Application and beta instantiate their dependent
codomains. Universe equivalence uses Lean4Lean's verified decision procedure.
Checking is relative to the selected environment and universe parameter count.
The finite snapshot below gives a concrete executable environment interface.
Declaration admission is a separate judgment from typed definitional equality.
-/

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.LeanEquality
open Lean4Lean
open Mettapedia.Languages.Lean.Lean4LeanRungZeroDecision (vExprStructEq vExprStructEq_eq_true_iff)
open Mettapedia.Logic.TierZero

scoped instance exprDecidableEq : DecidableEq VExpr := fun a b => decidable_of_iff (vExprStructEq a b = true)
  (vExprStructEq_eq_true_iff a b)

def constKey (ci : VConstant) := (ci.uvars,ci.type)
local instance : DecidableEq VConstant := fun a b =>
  decidable_of_iff (constKey a = constKey b) (by cases a; cases b; simp [constKey])
def eqKey (df : VDefEq) := (df.uvars,df.lhs,df.rhs,df.type)
local instance : DecidableEq VDefEq := fun a b =>
  decidable_of_iff (eqKey a = eqKey b) (by cases a; cases b; simp [eqKey])

def snapshot (constants : List (Lean.Name × VConstant)) (equations : List VDefEq) : VEnv :=
  ⟨fun name => constants.lookup name,fun df => df ∈ equations⟩

instance snapshotMembership (constants : List (Lean.Name × VConstant)) (equations : List VDefEq) :
    DecidablePred (snapshot constants equations).defeqs := fun df => inferInstanceAs (Decidable (df ∈ equations))

abbrev Judgment := VExpr × VExpr × VExpr
abbrev Entry := List VExpr × Judgment
abbrev Row := List Entry × Judgment

def atCaller (s : Judgment) : Entry := ([],s)
def inBinder (a : VExpr) (s : Judgment) : Entry := ([a],s)
def typed (e a : VExpr) : Judgment := (e,e,a)

def lookupTy : List VExpr → Nat → Option VExpr
  | [],_ => none
  | a :: _,0 => some a.lift
  | _ :: Γ,i+1 => (lookupTy Γ i).map VExpr.lift

theorem lookupTy_iff (Γ : List VExpr) (i : Nat) (a : VExpr) :
    lookupTy Γ i = some a ↔ Lookup Γ i a := by
  constructor
  · intro h
    induction Γ generalizing i a with
    | nil => contradiction
    | cons b Γ ih =>
      cases i with
      | zero => cases h; exact .zero
      | succ i =>
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
        exact .succ ((ih i b) hb)
  · intro h
    induction h with
    | zero => rfl
    | succ _ ih => simp [lookupTy,ih]

inductive Rule where
  | sym (a b ty : VExpr)
  | trans (a b c ty : VExpr)
  | sort (l m : VLevel)
  | const (name : Lean.Name) (ci : VConstant) (ls ms : List VLevel)
  | app (f f' a a' dom cod : VExpr)
  | lam (dom dom' body body' cod : VExpr) (u : VLevel)
  | pi (dom dom' body body' : VExpr) (u v : VLevel)
  | conv (a b x y : VExpr) (u : VLevel)
  | beta (a e b x : VExpr)
  | eta (e a b : VExpr)
  | irrel (p h h' : VExpr)
  | extra (df : VDefEq) (ls : List VLevel)

def shape : Rule → Row
  | .sym a b t => ([atCaller (a,b,t)],(b,a,t))
  | .trans a b c t => ([atCaller (a,b,t),atCaller (b,c,t)],(a,c,t))
  | .sort l m => ([],(.sort l,.sort m,.sort (.succ l)))
  | .const n ci ls ms => ([],(.const n ls,.const n ms,ci.type.instL ls))
  | .app f f' a a' dom cod =>
    ([atCaller (f,f',.forallE dom cod),atCaller (a,a',dom)],(.app f a,.app f' a',cod.inst a))
  | .lam a a' e e' b u =>
    ([atCaller (a,a',.sort u),inBinder a (e,e',b)],(.lam a e,.lam a' e',.forallE a b))
  | .pi a a' b b' u v =>
    ([atCaller (a,a',.sort u),inBinder a (b,b',.sort v)],(.forallE a b,.forallE a' b',.sort (.imax u v)))
  | .conv a b x y u => ([atCaller (a,b,.sort u),atCaller (x,y,a)],(x,y,b))
  | .beta a e b x =>
    ([inBinder a (typed e b),atCaller (typed x a)],(.app (.lam a e) x,e.inst x,b.inst x))
  | .eta e a b => ([atCaller (typed e (.forallE a b))],(.lam a (.app e.lift (.bvar 0)),e,.forallE a b))
  | .irrel p h h' => ([atCaller (typed p (.sort .zero)),atCaller (typed h p),atCaller (typed h' p)],(h,h',p))
  | .extra df ls => ([],(df.lhs.instL ls,df.rhs.instL ls,df.type.instL ls))

def enabled (env : VEnv) (uvars : Nat) : Rule → Prop
  | .sort l m => l.WF uvars ∧ m.WF uvars ∧ l ≈ m
  | .const n ci ls ms => env.constants n = some ci ∧ (∀ l ∈ ls, l.WF uvars) ∧
      (∀ m ∈ ms, m.WF uvars) ∧ ls.length = ci.uvars ∧ List.Forall₂ (· ≈ ·) ls ms
  | .extra df ls => env.defeqs df ∧ (∀ l ∈ ls, l.WF uvars) ∧ ls.length = df.uvars
  | _ => True

instance enabledDecision (env : VEnv) [DecidablePred env.defeqs] (uvars : Nat) :
    DecidablePred (enabled env uvars) := by
  intro r; cases r <;> unfold enabled <;> infer_instance

abbrev theory (env : VEnv) [DecidablePred env.defeqs] (uvars : Nat) : Theory where
  Decl := VExpr
  J := Judgment
  Rule := Rule
  lookupLocal Γ i := (lookupTy Γ i).map fun a => typed (.bvar i) a
  instanceAt _ r := if enabled env uvars r then some (shape r) else none

private def Valid (env : VEnv) (u : Nat) (s : List VExpr × Judgment) :=
  env.IsDefEq u s.1 s.2.1 s.2.2.1 s.2.2.2

private theorem shape_sound (env : VEnv) (u : Nat) (Γ : List VExpr) (r : Rule)
    (ok : enabled env u r)
    (children : ∀ p ∈ (shape r).1, Valid env u (p.1 ++ Γ,p.2)) :
    Valid env u (Γ,(shape r).2) := by
  cases r <;> simp [shape,Valid,atCaller,inBinder,typed] at children ⊢
  case sym => exact .symm children
  case trans => exact .trans children.1 children.2
  case sort => exact .sortDF ok.1 ok.2.1 ok.2.2
  case const => exact .constDF ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
  case app => exact .appDF children.1 children.2
  case lam => exact .lamDF children.1 children.2
  case pi => exact .forallEDF children.1 children.2
  case conv => exact .defeqDF children.1 children.2
  case beta => exact .beta children.1 children.2
  case eta => exact .eta children
  case irrel => exact .proofIrrel children.1 children.2.1 children.2.2
  case extra => exact .extra ok.1 ok.2.1 ok.2.2

private theorem admitShape {env : VEnv} [DecidablePred env.defeqs] {u : Nat} {Γ : List VExpr}
    (r : Rule) (ok : enabled env u r)
    (children : ∀ p ∈ (shape r).1, Derives (theory env u) [] (p.1 ++ Γ,p.2)) :
    Derives (theory env u) [] (Γ,(shape r).2) :=
  .applyRule (r := r) (ps := (shape r).1) (by simp [theory,ok]) children

theorem judgment_iff (env : VEnv) [DecidablePred env.defeqs] (u : Nat) (Γ : List VExpr)
    (a b ty : VExpr) :
    Derives (theory env u) [] (Γ,(a,b,ty)) ↔ env.IsDefEq u Γ a b ty := by
  constructor
  · intro h
    refine Derives.rec (T := theory env u) (lib := []) (motive := fun s _ => Valid env u s)
      (fun m => False.elim (List.not_mem_nil m)) ?_ ?_ h
    · intro ctx i j hit
      obtain ⟨t,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact VEnv.IsDefEq.bvar ((lookupTy_iff _ _ _).mp read)
    · intro ctx r ps c hit _ ih
      change (if enabled env u r then some (shape r) else none) = some (ps,c) at hit
      split at hit
      · rename_i ok
        obtain row := Option.some.inj hit
        exact (row ▸ shape_sound env u ctx r ok) ih
      · contradiction
  · intro h
    induction h with
    | @bvar ctx i t hit => exact .localAt (i := i) (by simp [theory,(lookupTy_iff ctx i t).mpr hit,typed])
    | symm _ ih => exact admitShape (.sym _ _ _) trivial (by simpa [shape,atCaller] using ih)
    | trans _ _ left right => exact admitShape (.trans _ _ _ _) trivial (by simpa [shape,atCaller] using And.intro left right)
    | sortDF hl hm equiv => exact admitShape (.sort _ _) ⟨hl,hm,equiv⟩ (by simp [shape])
    | constDF hc hl hm len eq => exact admitShape (.const _ _ _ _) ⟨hc,hl,hm,len,eq⟩ (by simp [shape])
    | appDF _ _ f x => exact admitShape (.app _ _ _ _ _ _) trivial (by simpa [shape,atCaller] using And.intro f x)
    | lamDF _ _ a b => exact admitShape (.lam _ _ _ _ _ _) trivial (by simpa [shape,atCaller,inBinder] using And.intro a b)
    | forallEDF _ _ a b => exact admitShape (.pi _ _ _ _ _ _) trivial (by simpa [shape,atCaller,inBinder] using And.intro a b)
    | defeqDF _ _ a b => exact admitShape (.conv _ _ _ _ _) trivial (by simpa [shape,atCaller] using And.intro a b)
    | beta _ _ body arg => exact admitShape (.beta _ _ _ _) trivial (by simpa [shape,atCaller,inBinder,typed] using And.intro body arg)
    | eta _ e => exact admitShape (.eta _ _ _) trivial (by simpa [shape,atCaller,typed] using e)
    | proofIrrel _ _ _ p h h' => exact admitShape (.irrel _ _ _) trivial (by simpa [shape,atCaller,typed] using And.intro p (And.intro h h'))
    | extra permit wf len => exact admitShape (.extra _ _) ⟨permit,wf,len⟩ (by simp [shape])

/-- Observation in the ground occurrence machine is equivalent to typed equality,
for every context and every fixed environment with decidable equation membership. -/
theorem transform_iff (env : VEnv) [DecidablePred env.defeqs] (u : Nat) (Γ : List VExpr)
    (a b ty : VExpr) :
    (∃ keys, Physical.Observes (Flat.install (theory env u) keys) [] (Γ,(a,b,ty))) ↔
      env.IsDefEq u Γ a b ty :=
  (Physical.scoped_iff (T := theory env u) [] _).trans (judgment_iff env u Γ a b ty)

abbrev emptyKernel := theory (snapshot [] []) 0
def propSort : VExpr := .sort .zero
def inner : VExpr := .lam (.bvar 0) (.bvar 0)
def innerType : VExpr := .forallE (.bvar 0) (.bvar 1)
def polyId := VExpr.lam propSort inner
def polyIdType := VExpr.forallE propSort innerType

/-- The inner binder types the variable at the lifted outer type. -/
def identityGraph (bodyParent : Nat) : Graph emptyKernel :=
  [(.applyRule (.sort .zero .zero),[],[]),
   (.localAt 0,[propSort],[]),
   (.localAt 0,[.bvar 0,propSort],[]),
   (.applyRule (.lam (.bvar 0) (.bvar 0) (.bvar 0) (.bvar 0) (.bvar 1) .zero),
     [propSort],[.node 1,.node bodyParent]),
   (.applyRule (.lam propSort propSort inner inner innerType (.succ .zero)),[],[.node 0,.node 3])]

theorem dependent_identity_checked :
    checkGraph [] (identityGraph 2) (.node 4) ([],typed polyId polyIdType) = true := by decide

theorem wrong_body_context_refused :
    checkGraph [] (identityGraph 1) (.node 4) ([],typed polyId polyIdType) = false := by decide


end Mettapedia.Logic.TierZero.Scoped.LeanEquality

end
