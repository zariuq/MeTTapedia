module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphOperations
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphScopeCheck

import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphOperations
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphScopeCheck
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphBinding
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCheck
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationGrowth
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCanonical
import all Mettapedia.Languages.OpenTheory.CanonicalTyping
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphDemands
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Div.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.List.Basic
import all Init.Data.List.Impl
import all Init.Data.List.TakeDrop
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Decode
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.String.Pattern.String
import all Init.Data.ByteArray.Basic
import all Init.Data.Option.Basic
import all Init.Data.Bool

public section

/-! Binding links at occurrences of shared HOL terms. A root is an existing
use handle. Application ports distinguish the two children. Descending through
an abstraction introduces a binder at that particular place. Scope rows outside
the root retain their physical addresses. -/

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph.Places
open Mettapedia.Languages.OpenTheory

inductive Port | fn | arg | body deriving Repr, DecidableEq

inductive Place where
  | root (use : Id)
  | child (parent : Place) (port : Port)
  deriving Repr, DecidableEq

inductive Owner where
  | external (scope : Id)
  | localBinder (place : Place)
  deriving Repr, DecidableEq

/-- Old root occurrences stay addressable. Local endpoints of the new root
have the new use handle and the same sequence of ports. -/
def Place.atRoot : Place → Id → Place
  | .root _, use => .root use
  | .child parent port, use => .child (parent.atRoot use) port

def Owner.atRoot : Owner → Id → Owner
  | .external scope, _ => .external scope
  | .localBinder place,use => .localBinder (place.atRoot use)

structure Binder where
  owner : Owner
  domain : Id
  deriving Repr, DecidableEq

/-- An authored incidence. The route and owner are separately observable. -/
structure Link where
  rootUse : Id
  route : List Port
  owner : Owner
  deriving Repr, DecidableEq

def domains (env : List Binder) := env.map Binder.domain

def outer? (g : Graph) : Nat → Id → Option (List Binder)
  | _, 0 => some []
  | 0, _+1 => none
  | fuel+1, i+1 => do
    let row ← g.scopes[i]?
    guard (row.parent < i+1 ∧ row.domain < g.types.size)
    let rest ← outer? g fuel row.parent
    return ⟨.external (i+1),row.domain⟩ :: rest

/-- Agreement with the existing graph's physical context judgment. -/
theorem outer_complete {g : Graph} {s : Id} {ctx : List Id} (valid : ScopeAt g s ctx) :
    ∀ fuel, s ≤ fuel → ∃ env, outer? g fuel s = some env ∧ domains env = ctx := by
  induction valid with
  | root => intro fuel _; cases fuel <;> exact ⟨[],rfl,rfl⟩
  | @push ctx pc row read older live _ ih =>
    intro fuel enough
    cases fuel with
    | zero => exact (Nat.not_succ_le_zero _ enough).elim
    | succ fuel =>
      obtain ⟨env,found,meaning⟩ := ih fuel (Nat.le_trans (Nat.le_of_lt_succ older) (Nat.le_of_succ_le_succ enough))
      exact ⟨⟨.external (pc+1),row.domain⟩::env, by simp [outer?,read,older,live,found],
        by simp [domains] at meaning ⊢; exact meaning⟩

theorem outer_sound {g : Graph} {fuel s : Nat} {env : List Binder} (ok : outer? g fuel s = some env) :
    ScopeAt g s (domains env) := by
  induction fuel generalizing s env with
  | zero =>
    cases s <;> simp [outer?] at ok
    cases ok; exact .root
  | succ fuel ih =>
    cases s with
    | zero => simp [outer?] at ok; cases ok; exact .root
    | succ i =>
      obtain ⟨row,read,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨older,live⟩ : row.parent < i+1 ∧ row.domain < g.types.size := by
        simpa [guard] using (Option.isSome_iff_exists.mpr ⟨_,guarded⟩)
      obtain ⟨tail,found,done⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj done
      exact .push read older live (ih found)

structure AtPlace where
  place : Place
  env : List Binder
  node : Id
  deriving Repr, DecidableEq

private def down (atP : AtPlace) (port : Port) (node : Id) (env := atP.env) : AtPlace :=
  ⟨.child atP.place port,env,node⟩

private def entered (atP : AtPlace) (d : Id) : List Binder := ⟨.localBinder atP.place,d⟩ :: atP.env

def locate? (g : Graph) (atP : AtPlace) : List Port → Option AtPlace
  | [] => do let _ ← g.terms[atP.node]?; return atP
  | port :: rest => do
    match port, ← keyAt? g atP.node with
    | .fn,.app f _ => locate? g (down atP .fn f) rest
    | .arg,.app _ a => locate? g (down atP .arg a) rest
    | .body,.lam d b => do
      guard (d < g.types.size)
      locate? g (down atP .body b (entered atP d)) rest
    | _,_ => none

def start? (g : Graph) (rootUse : Id) : Option AtPlace := do
  let row ← g.uses[rootUse]?
  let env ← outer? g g.scopes.size row.scope
  return ⟨.root rootUse,env,row.term⟩

def boundOwner? (g : Graph) (leaf : AtPlace) : Option Owner := do
  let .bound index ty ← keyAt? g leaf.node | none
  let b ← leaf.env[index]?
  guard (b.domain = ty)
  return b.owner

def resolve? (g : Graph) (rootUse : Id) (route : List Port) : Option Owner := do
  boundOwner? g (← locate? g (← start? g rootUse) route)

def checkLink (g : Graph) (l : Link) : Bool := resolve? g l.rootUse l.route == some l.owner

/-- The independent tree observation has no graph IDs for syntax nodes. Its
binders are the enclosing abstraction occurrences. -/
def treeOwner? (here : Place) (env : List Owner) (t : DBTerm) : List Port → Option Owner
  | [] => match t with | .bound i => env[i]? | _ => none
  | p :: ps => match t,p with
    | .app f _,.fn => treeOwner? (.child here p) env f ps
    | .app _ a,.arg => treeOwner? (.child here p) env a ps
    | .abs _ b,.body => treeOwner? (.child here p) (.localBinder here :: env) b ps
    | _,_ => none

def walkOwner? (g : Graph) (atP : AtPlace) (route : List Port) := do
  boundOwner? g (← locate? g atP route)

private theorem walk_nil (read : keyAt? g atP.node = some key) :
    walkOwner? g atP [] = boundOwner? g atP := by
  obtain ⟨_,node,_⟩ := Option.map_eq_some_iff.mp read
  simp [walkOwner?,locate?,node]

private theorem bound_readback {atP : AtPlace} (read : keyAt? g atP.node = some (.bound k ty))
    (slot : (domains atP.env)[k]? = some ty) :
    boundOwner? g atP = (atP.env.map Binder.owner)[k]? := by
  cases cell : atP.env[k]? with
  | none => simp [domains,List.getElem?_map,cell] at slot
  | some binder =>
    simp [domains,List.getElem?_map,cell] at slot
    simp [boundOwner?,read,cell,slot,List.getElem?_map]

theorem walk_agrees {g : Graph} {τ : Id → Ty} {κ : Id → Const} (route : List Port)
    (atP : AtPlace) {t : DBTerm} (located : Located τ κ g (domains atP.env) atP.node t) :
    walkOwner? g atP route = treeOwner? atP.place (atP.env.map Binder.owner) t route := by
  induction route generalizing atP t with
  | nil =>
    cases located with
    | bound read slot =>
      rw [walk_nil read]
      exact bound_readback read slot
    | const read _ | free read _ | app read _ _ | lam read _ _ =>
      rw [walk_nil read]; simp [treeOwner?,boundOwner?,read]
  | cons p ps ih =>
    cases located with
    | const read _ | free read _ | bound read _ => cases p <;> simp [walkOwner?,locate?,read,treeOwner?]
    | app read left right =>
      cases p with
      | fn => simpa [walkOwner?,locate?,read,treeOwner?,down] using ih (down atP .fn _) left
      | arg => simpa [walkOwner?,locate?,read,treeOwner?,down] using ih (down atP .arg _) right
      | body => simp [walkOwner?,locate?,read,treeOwner?]
    | @lam _ d b bt _ read live body =>
      cases p with
      | fn | arg => simp [walkOwner?,locate?,read,treeOwner?]
      | body => simpa [walkOwner?,locate?,read,treeOwner?,down,entered,live] using ih (down atP .body b (entered atP d)) body

/-- The active binder links at the end of a well-shaped route depend only
on the root and the ordered ports. The domains still come from the graph. -/
def ownersAlong (here : Place) (env : List Owner) : List Port → List Owner
  | [] => env
  | p :: rest => ownersAlong (.child here p) (if p == .body then .localBinder here :: env else env) rest

private theorem owners_reroot (use : Id) (ps : List Port) (place : Place) (env : List Owner) :
    ownersAlong (place.atRoot use) (env.map (·.atRoot use)) ps =
      (ownersAlong place env ps).map (·.atRoot use) := by
  induction ps generalizing place env with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | fn => exact ih (.child place .fn) env
    | arg => exact ih (.child place .arg) env
    | body => exact ih (.child place .body) (.localBinder place :: env)

private theorem located_owners (found : locate? g atP path = some leaf) :
    leaf.env.map Binder.owner = ownersAlong atP.place (atP.env.map Binder.owner) path := by
  induction path generalizing atP with
  | nil =>
    obtain ⟨_,_,endOfPath⟩ := Option.bind_eq_some_iff.mp found
    cases Option.some.inj endOfPath; rfl
  | cons p ps ih =>
    obtain ⟨key,_,step⟩ := Option.bind_eq_some_iff.mp found
    cases p <;> cases key <;> simp [ownersAlong,down,entered] at step ⊢
    all_goals first | exact ih step |
      obtain ⟨_,_,below⟩ := Option.bind_eq_some_iff.mp step
      exact ih below

private theorem outer_later {g h : Graph} (same : h.scopes = g.scopes) (types : g.types.size ≤ h.types.size)
    (read : outer? g fuel s = some env) : outer? h fuel s = some env := by
  induction fuel generalizing s env with
  | zero => cases s <;> exact read
  | succ fuel ih =>
    cases s with
    | zero => simpa [outer?] using read
    | succ i =>
      obtain ⟨row,r,tail⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,guarded,tree⟩ := Option.bind_eq_some_iff.mp tail
      have ⟨older,live⟩ : row.parent < i+1 ∧ row.domain < g.types.size := by
        simpa [guard] using (Option.isSome_iff_exists.mpr ⟨_,guarded⟩)
      obtain ⟨earlier,below,done⟩ := Option.bind_eq_some_iff.mp tree
      cases Option.some.inj done
      simp [outer?,same,r,older,lt_of_lt_of_le live types,ih below]

private theorem outer_reroot (use : Id) (read : outer? g fuel s = some env) :
    (env.map Binder.owner).map (·.atRoot use) = env.map Binder.owner := by
  induction fuel generalizing s env with
  | zero => cases s <;> simp [outer?] at read; cases read; rfl
  | succ fuel ih =>
    cases s with
    | zero => simp [outer?] at read; cases read; rfl
    | succ i =>
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,tree⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨earlier,below,done⟩ := Option.bind_eq_some_iff.mp tree
      cases Option.some.inj done
      simpa only [List.map_cons, Owner.atRoot,List.cons.injEq,true_and] using congrArg (List.cons (.external (i+1))) (ih below)

/-- A single-place replacement in ordinary HOL syntax, with the original
and replacement indices pointing to equal types in their exact local context. -/
inductive ChangedAt : List Ty → List Port → Nat → DBTerm → DBTerm → Prop where
  | leaf {Γ : List Ty} {i j : Nat} {ty : Ty} :
      Γ[i]? = some ty → Γ[j]? = some ty → ChangedAt Γ [] j (.bound i) (.bound j)
  | fn {Γ ps j f f' a} : ChangedAt Γ ps j f f' → ChangedAt Γ (.fn::ps) j (.app f a) (.app f' a)
  | arg {Γ ps j f a a'} : ChangedAt Γ ps j a a' → ChangedAt Γ (.arg::ps) j (.app f a) (.app f a')
  | body {Γ ps j d b b'} : ChangedAt (d::Γ) ps j b b' → ChangedAt Γ (.body::ps) j (.abs d b) (.abs d b')

theorem ChangedAt.infer_eq (edit : ChangedAt Γ ps j t u) : u.inferType Γ = t.inferType Γ := by
  induction edit with
  | leaf old new => simp [DBTerm.inferType,old,new]
  | fn _ ih | arg _ ih | body _ ih => simp only [DBTerm.inferType,ih]

private theorem ChangedAt.destination (edit : ChangedAt Γ ps j t u) :
    ∀ here env, treeOwner? here env u ps = (ownersAlong here env ps)[j]? := by
  induction edit with
  | leaf => intros; rfl
  | fn _ ih | arg _ ih | body _ ih => intros; simp only [treeOwner?,ownersAlong]; apply ih

def subtree? (t : DBTerm) : List Port → Option DBTerm
  | [] => some t
  | port :: ps => match t,port with
    | .app f _,.fn => subtree? f ps
    | .app _ a,.arg => subtree? a ps
    | .abs _ b,.body => subtree? b ps
    | _,_ => none

def diverges : List Port → List Port → Bool
  | p :: ps, q :: qs => p != q || diverges ps qs
  | _,_ => false

theorem ChangedAt.other_place (edit : ChangedAt Γ ps j t u) :
    ∀ qs, diverges ps qs = true → subtree? u qs = subtree? t qs := by
  induction edit with
  | leaf => intro qs nonempty; cases qs <;> contradiction
  | fn _ ih | arg _ ih | body _ ih =>
    intro qs diff
    cases qs with
    | nil => contradiction
    | cons p rest => cases p <;> simp_all [diverges,subtree?]

/-- Physical readback of an address down a sequence of stored ports. -/
def addressAt? (g : Graph) (node : Id) : List Port → Option Id
  | [] => some node
  | p :: ps => do
    match p, ← keyAt? g node with
    | .fn,.app f _ => addressAt? g f ps
    | .arg,.app _ a => addressAt? g a ps
    | .body,.lam _ b => addressAt? g b ps
    | _,_ => none

private theorem address_later (e : Extends g h) (found : addressAt? g i ps = some j) :
    addressAt? h i ps = some j := by
  induction ps generalizing i with
  | nil => exact found
  | cons p ps ih =>
    obtain ⟨key,read,step⟩ := Option.bind_eq_some_iff.mp found
    have read' := e.key read
    cases p <;> cases key <;> simp [addressAt?,read'] at step ⊢
    all_goals exact ih step

/-- Each constructor records the identical sibling address passed to the
new parent. At the edited leaf, the binder type is kept. -/
inductive CopiedPath (g h : Graph) : Id → Id → List Port → Prop where
  | leaf (old : keyAt? g i = some (.bound k ty)) (new : keyAt? h j = some (.bound k' ty)) :
      CopiedPath g h i j []
  | fn (old : keyAt? g i = some (.app f a)) (new : keyAt? h j = some (.app f' a))
      (child : CopiedPath g h f f' ps) : CopiedPath g h i j (.fn::ps)
  | arg (old : keyAt? g i = some (.app f a)) (new : keyAt? h j = some (.app f a'))
      (child : CopiedPath g h a a' ps) : CopiedPath g h i j (.arg::ps)
  | body (old : keyAt? g i = some (.lam d b)) (new : keyAt? h j = some (.lam d b'))
      (child : CopiedPath g h b b' ps) : CopiedPath g h i j (.body::ps)

private theorem CopiedPath.later (trace : CopiedPath g h i j ps) (e : Extends h h') : CopiedPath g h' i j ps := by
  induction trace with
  | leaf old new => exact .leaf old (e.key new)
  | fn old new _ ih => exact .fn old (e.key new) ih
  | arg old new _ ih => exact .arg old (e.key new) ih
  | body old new _ ih => exact .body old (e.key new) ih

theorem CopiedPath.other_address (trace : CopiedPath g h i j route) (ext : Extends g h) :
    ∀ q addr, diverges route q = true → addressAt? g i q = some addr → addressAt? h j q = some addr := by
  induction trace with
  | leaf => intro q a diff; cases q <;> contradiction
  | fn old new _ ih | arg old new _ ih | body old new _ ih =>
    intro q a diff found
    cases q with
    | nil => contradiction
    | cons p ps =>
      cases p <;> simp [addressAt?,old,new,diverges] at diff found ⊢
      all_goals first | exact ih _ _ diff found | exact address_later ext found

private structure KeepsOwners (g h : Graph) : Prop where
  scopes : h.scopes = g.scopes
  uses : h.uses = g.uses

private theorem KeepsOwners.trans (a : KeepsOwners g h) (b : KeepsOwners h k) : KeepsOwners g k :=
  ⟨b.scopes.trans a.scopes,b.uses.trans a.uses⟩

private theorem putNode_bound (g : Graph) (node : TermNode) :
    (putNode g node).1.terms.size ≤ g.terms.size+1 := by
  cases found : g.terms.findIdx? (fun n => decide (n.key = node.key)) <;>
    simp [putNode,internBy,found]

private structure ConstructorResult (g h : Graph) : Prop where
  keeps : KeepsOwners g h
  bound : h.terms.size ≤ g.terms.size+1

private theorem app_keeps (ok : appCode g f a = some (h,i)) : ConstructorResult g h := by
  unfold appCode at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done
  exact ⟨⟨rfl,rfl⟩,putNode_bound ..⟩

private theorem lam_keeps (ok : lambdaCode g d b = some (h,i)) : ConstructorResult g h := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨g',_⟩,arrow,done⟩ := Option.bind_eq_some_iff.mp rest
  unfold mkArrow mkType at arrow
  split at arrow <;> try contradiction
  cases Option.some.inj arrow
  cases Option.some.inj done
  exact ⟨⟨rfl,rfl⟩,putNode_bound ..⟩

/-- Every checked edit retains the old address space and agrees on readback
with the single-place operation. Proof fields erase from the executable. -/
structure Edit (g : Graph) (atP : AtPlace) (route : List Port) (expected replacement : Owner) where
  graph : Graph
  term : Id
  index : Nat
  extendsGraph : Extends g graph
  termBound : graph.terms.size ≤ g.terms.size + route.length + 1
  copied : CopiedPath g graph atP.node term route
  private keptOwners : KeepsOwners g graph
  scopeChecked : ∃ leaf, locate? g atP route = some leaf ∧ boundOwner? g leaf = some expected ∧
    ∃ ty, leaf.env[index]? = some ⟨replacement,ty⟩
  correct {τ : Id → Ty} {κ : Id → Const} {t : DBTerm}
    (input : Located τ κ g (domains atP.env) atP.node t) :
    ∃ u, ChangedAt ((domains atP.env).map τ) route index t u ∧ Located τ κ graph (domains atP.env) term u

private theorem app_inv (input : Located τ κ g Γ i t) (read : keyAt? g i = some (.app f a)) :
    ∃ l r, t = .app l r ∧ Located τ κ g Γ f l ∧ Located τ κ g Γ a r := by
  cases input <;> simp_all

private theorem lam_inv (input : Located τ κ g Γ i t) (read : keyAt? g i = some (.lam d b)) :
    d < g.types.size ∧ ∃ x, t = .abs (τ d) x ∧ Located τ κ g (d::Γ) b x := by
  cases input <;> simp_all

private theorem bound_inv (input : Located τ κ g Γ i t) (read : keyAt? g i = some (.bound k ty)) :
    t = .bound k ∧ Γ[k]? = some ty := by
  cases input <;> simp_all

private def writeLink (g : Graph) (atP : AtPlace) (expected replacement : Owner) :
    Option (Edit g atP [] expected replacement) :=
  match read : keyAt? g atP.node with
  | some (.bound i ty) =>
    if oldLink : atP.env[i]? = some ⟨expected,ty⟩ then
      let j := (atP.env.map Binder.owner).idxOf replacement
      if chosen : atP.env[j]? = some ⟨replacement,ty⟩ then
        let fresh : TermNode := ⟨.bound j ty,ty,j+1⟩
        some ⟨(putNode g fresh).1,(putNode g fresh).2,j,putNode_extends g fresh, putNode_bound g fresh, .leaf read (putNode_key g fresh), ⟨rfl,rfl⟩, by
          obtain ⟨_,node,_⟩ := Option.map_eq_some_iff.mp read
          exact ⟨atP,by simp [locate?,node],by simp [boundOwner?,read,oldLink],ty,chosen⟩, by
          intro τ κ t input
          obtain ⟨rfl,old⟩ := bound_inv input read
          have newSlot : (domains atP.env)[j]? = some ty := by simp [domains,List.getElem?_map,chosen]
          exact ⟨.bound j,.leaf (ty := τ ty) (by simp [List.getElem?_map,old]) (by simp [List.getElem?_map,newSlot]),
            .bound (putNode_key g fresh) newSlot⟩⟩
      else none
    else none
  | _ => none

/-- Rebuild the ancestors of one bound use. Each untouched application
operand is passed to the existing graph constructor at its original address. -/
def change? (g : Graph) (atP : AtPlace) (expected replacement : Owner) :
    (route : List Port) → Option (Edit g atP route expected replacement)
  | [] => writeLink g atP expected replacement
  | port :: rest => do
    match read : keyAt? g atP.node with
    | some (.app f a) =>
      match hp : port with
      | .fn => do
        let child ← change? g (down atP .fn f) expected replacement rest
        match made : appCode child.graph child.term a with
        | some (h,i) =>
          let ⟨e,row⟩ := appCode_result made
          return ⟨h,i,child.index,child.extendsGraph.trans e,by
                have limit := (app_keeps made).bound
                have prior := child.termBound
                simp only [List.length_cons]; omega,by subst port; exact .fn read row (child.copied.later e),
              child.keptOwners.trans (app_keeps made).keeps,by
            obtain ⟨leaf,found,owners⟩ := child.scopeChecked
            exact ⟨leaf,by simpa [locate?,hp,read] using found,owners⟩, by
            subst port
            intro τ κ t input
            obtain ⟨l,r,rfl,left,right⟩ := app_inv input read
            obtain ⟨l',changed,loc⟩ := child.correct left
            exact ⟨.app l' r,.fn changed,.app row (loc.later e) (right.later (child.extendsGraph.trans e))⟩⟩
        | none => none
      | .arg => do
        let child ← change? g (down atP .arg a) expected replacement rest
        match made : appCode child.graph f child.term with
        | some (h,i) =>
          let ⟨e,row⟩ := appCode_result made
          return ⟨h,i,child.index,child.extendsGraph.trans e,by
                have limit := (app_keeps made).bound
                have prior := child.termBound
                simp only [List.length_cons]; omega,by subst port; exact .arg read row (child.copied.later e),
              child.keptOwners.trans (app_keeps made).keeps,by
            obtain ⟨leaf,found,owners⟩ := child.scopeChecked
            exact ⟨leaf,by simpa [locate?,hp,read] using found,owners⟩, by
            subst port
            intro τ κ t input
            obtain ⟨l,r,rfl,left,right⟩ := app_inv input read
            obtain ⟨r',changed,loc⟩ := child.correct right
            exact ⟨.app l r',.arg changed,.app row (left.later (child.extendsGraph.trans e)) (loc.later e)⟩⟩
        | none => none
      | .body => none
    | some (.lam d b) =>
      match hp : port with
      | .body => do
        if liveDomain : d < g.types.size then
          let child ← change? g (down atP .body b (entered atP d)) expected replacement rest
          match made : lambdaCode child.graph d child.term with
          | some (h,i) =>
            let ⟨e,row⟩ := lambdaCode_result made
            return ⟨h,i,child.index,child.extendsGraph.trans e,by
                  have limit := (lam_keeps made).bound
                  have prior := child.termBound
                  simp only [List.length_cons]; omega,by subst port; exact .body read row (child.copied.later e),
                child.keptOwners.trans (lam_keeps made).keeps,by
              obtain ⟨leaf,found,owners⟩ := child.scopeChecked
              exact ⟨leaf,by simpa [locate?,hp,read,liveDomain] using found,owners⟩, by
              subst port
              intro τ κ t input
              obtain ⟨live,x,rfl,body⟩ := lam_inv input read
              obtain ⟨x',changed,loc⟩ := child.correct body
              exact ⟨.abs (τ d) x',.body changed,.lam row (lt_of_lt_of_le live (child.extendsGraph.trans e).types_size_le) (loc.later e)⟩⟩
          | none => none
        else none
      | _ => none
    | _ => none

private theorem putUse_read (g : Graph) (scope term : Id) :
    let (h,use) := putUse g scope term
    h.uses[use]? = some ⟨scope,term⟩ := by
  simpa [putUse,intern] using internBy_key id g.uses (Occurrence.mk scope term)

/-- The new root use is published in the old physical scope. The previous
occurrences continue to address their original syntax. This publishes a
syntax occurrence for a subsequent HOL inference. -/
structure Publication (g : Graph) (l : Link) (next : Owner) where
  graph : Graph
  use : Id
  scope : Id
  oldTerm : Id
  term : Id
  index : Nat
  context : List Id
  original : g.uses[l.rootUse]? = some ⟨scope,oldTerm⟩
  published : graph.uses[use]? = some ⟨scope,term⟩
  termBound : graph.terms.size ≤ g.terms.size + l.route.length + 1
  copied : CopiedPath g graph oldTerm term l.route
  validScope : ScopeAt g scope context
  checked : checkLink g l = true
  extendsGraph : Extends g graph
  sameScopes : graph.scopes = g.scopes
  oldUses {i : Id} {prior : Occurrence} : g.uses[i]? = some prior → graph.uses[i]? = some prior
  destination : ∃ env, start? g l.rootUse = some ⟨.root l.rootUse,env,oldTerm⟩ ∧ start? graph use = some ⟨.root use,env,term⟩ ∧ domains env = context ∧
    (ownersAlong (.root l.rootUse) (env.map Binder.owner) l.route)[index]? = some next ∧
    (env.map Binder.owner).map (·.atRoot use) = env.map Binder.owner
  meaning {τ : Id → Ty} {κ : Id → Const} {t : DBTerm} :
    Located τ κ g context oldTerm t →
    ∃ u, ChangedAt (context.map τ) l.route index t u ∧ Located τ κ graph context term u

def relink? (g : Graph) (l : Link) (next : Owner) : Option (Publication g l next) := do
  match read : g.uses[l.rootUse]? with
  | none => none
  | some original =>
    match envRead : outer? g g.scopes.size original.scope with
    | none => none
    | some env =>
      let root : AtPlace := ⟨.root l.rootUse,env,original.term⟩
      let edit ← change? g root l.owner next l.route
      let result := putUse edit.graph original.scope edit.term
      have publishedGrowth : Extends edit.graph result.1 := ⟨rfl,id,id⟩
      return {
        graph := result.1, use := result.2, scope := original.scope, oldTerm := original.term,
        term := edit.term, index := edit.index, context := domains env, original := read,
        published := putUse_read .., termBound := edit.termBound, copied := edit.copied.later publishedGrowth, validScope := outer_sound envRead,
        checked := by
          obtain ⟨leaf,routed,owner,_⟩ := edit.scopeChecked
          simpa [checkLink,resolve?,start?,read,envRead,root] using
            (show (do boundOwner? g (← locate? g root l.route)) == some l.owner from by simp [routed,owner]),
        extendsGraph := edit.extendsGraph.trans publishedGrowth, sameScopes := edit.keptOwners.scopes,
        oldUses := by
          intro i prior old
          exact internBy_retains id _ _ (edit.keptOwners.uses ▸ old),
        destination := by
          obtain ⟨leaf,routed,_,ty,slot⟩ := edit.scopeChecked
          have sh : result.1.scopes = g.scopes := edit.keptOwners.scopes
          have env' := outer_later sh (edit.extendsGraph.trans publishedGrowth).types_size_le envRead
          have start : start? result.1 result.2 = some ⟨.root result.2,env,edit.term⟩ := by
            have row : result.1.uses[result.2]? = some ⟨original.scope,edit.term⟩ := putUse_read ..
            simp [start?,row,sh,env']
          exact ⟨env,by simp [start?,read,envRead],start,rfl,by rw [← located_owners routed]; simp [List.getElem?_map,slot],outer_reroot _ envRead⟩,
        meaning := by
          intro τ κ t input
          obtain ⟨u,changed,located⟩ := edit.correct input
          exact ⟨u,changed,located.later publishedGrowth⟩ }

/-- The requested binder is the one found at the edited use after rerooting. -/
theorem Publication.resolves_to {next : Owner} (result : Publication g l next) {τ : Id → Ty} {κ : Id → Const} {t : DBTerm}
    (input : Located τ κ g result.context result.oldTerm t) :
    resolve? result.graph result.use l.route = some (next.atRoot result.use) := by
  obtain ⟨u,changed,tree⟩ := result.meaning input
  obtain ⟨env,_,start,ctx,slot,outer⟩ := result.destination
  have observed := walk_agrees l.route (τ := τ) (κ := κ) (g := result.graph)
    (⟨.root result.use,env,result.term⟩ : AtPlace) (ctx ▸ tree)
  change (do walkOwner? result.graph (← start? result.graph result.use) l.route) = _
  rw [start]
  change walkOwner? result.graph (⟨.root result.use,env,result.term⟩ : AtPlace) l.route = _
  rw [observed,changed.destination]
  change (ownersAlong (.root result.use) (env.map Binder.owner) l.route)[result.index]? = _
  have owners := owners_reroot result.use l.route (.root l.rootUse) (env.map Binder.owner)
  rw [outer] at owners
  change ownersAlong (.root result.use) (env.map Binder.owner) l.route = _ at owners
  simp [owners,List.getElem?_map,slot]

/-- No successful relinking can accept a submitted source edge with the
wrong binder owner. -/
theorem wrong_link_refused (g : Graph) (l : Link) (next : Owner) (wrong : checkLink g l = false) :
    relink? g l next = none := by
  cases h : relink? g l next with
  | none => rfl
  | some p => cases wrong.symm.trans p.checked

/-- The source occurrence determines its accessible owners. This test also
rejects an otherwise identically typed owner in a sibling branch. -/
theorem outside_refused {g : Graph} {l : Link} {initial : AtPlace} (next : Owner)
    (started : start? g l.rootUse = some initial)
    (outside : next ∉ ownersAlong initial.place (initial.env.map Binder.owner) l.route) :
    relink? g l next = none := by
  cases r : relink? g l next with
  | none => rfl
  | some pub =>
    obtain ⟨env,oldStart,_,_,found,_⟩ := pub.destination
    cases Option.some.inj (started.symm.trans oldStart)
    exact (outside (List.mem_of_getElem? found)).elim

theorem Publication.preserves_type_and_other_places (pub : Publication g l next)
    {τ : Id → Ty} {κ : Id → Const} {t : DBTerm}
    (input : Located τ κ g pub.context pub.oldTerm t) :
    ∃ u, Located τ κ pub.graph pub.context pub.term u ∧
      u.inferType (pub.context.map τ) = t.inferType (pub.context.map τ) ∧
      ∀ p, diverges l.route p = true → subtree? u p = subtree? t p := by
  obtain ⟨u,changed,out⟩ := pub.meaning input
  exact ⟨u,out,changed.infer_eq,changed.other_place⟩

namespace Controls

private def diamonds (join : Id) (g : Graph) (leaf : Id) : Nat → Option (Graph × Id)
  | 0 => some (g,leaf)
  | depth+1 => do
    let (h,prev) ← diamonds join g leaf depth
    let (h,left) ← mkApp h join prev
    mkApp h left prev

private def sharedRoot (depth : Nat) : Option (Graph × Id × Id) := do
  let (g,ty) := boolTy {}
  let (g,outer) ← pushScope g 0 ty
  let (g,inner) ← pushScope g outer ty
  let (g,body) ← boundUse g inner inner
  let (g,b) ← absUse g inner body
  let (g,openRoot) ← absUse g outer b
  let template ← g.uses[openRoot]?
  let lamTy ← typeOf? g template.term
  let (g,half) ← mkArrow g lamTy lamTy
  let (g,bin) ← mkArrow g lamTy half
  let (g,join) ← mkFree g (Name.global "combine") bin
  let (g,root) ← diamonds join g template.term depth
  let (g,use) := putUse g 0 root
  return (g,use,template.term)

private def leftPlace (r : Id) := ((Place.root r).child .fn).child .arg
private def rightPlace (r : Id) := (Place.root r).child .arg
private def firstBody := [Port.fn,.arg,.body,.body]
private def secondBody := [Port.arg,.body,.body]

private def termAtPath (g : Graph) (root : Id) (ps : List Port) := do
  let start ← start? g root
  return (← locate? g start ps).node

structure SharedObservation where
  sameLambda : Bool
  sameVariable : Bool
  distinctBinders : Bool
  siblingRefused : Bool
  wrongSourceRefused : Bool
  newLeftLinksOuter : Bool
  rightStillLinksInner : Bool
  rightStillUsesOldLambda : Bool
  oldLeftStillLinksInner : Bool
  leafIndices : Nat × Nat
  deriving Repr, DecidableEq

/-- Two occurrences of λx. λy. y share the same template. Only the first
body is rewired to x, giving λx. λy. x on that side. -/
def sharedEdit : Option SharedObservation := do
  let (g,r,lam) ← sharedRoot 1
  let l := leftPlace r
  let right := rightPlace r
  let old := Owner.localBinder (l.child .body)
  let sibling := Owner.localBinder (right.child .body)
  let link : Link := ⟨r,firstBody,old⟩
  let update ← relink? g link (.localBinder l)
  let h := update.graph
  let nr := update.use
  let .bound i _ ← keyAt? h (← termAtPath h nr firstBody) | none
  let .bound j _ ← keyAt? h (← termAtPath h nr secondBody) | none
  return {
    sameLambda := (← termAtPath g r [.fn,.arg]) == (← termAtPath g r [.arg]),
    sameVariable := (← termAtPath g r firstBody) == (← termAtPath g r secondBody),
    distinctBinders := checkLink g link && checkLink g ⟨r,secondBody,sibling⟩ && old != sibling,
    siblingRefused := (relink? g link sibling).isNone,
    wrongSourceRefused := (relink? g {link with owner := sibling} (.localBinder l)).isNone,
    newLeftLinksOuter := checkLink h ⟨nr,firstBody,.localBinder (leftPlace nr)⟩,
    rightStillLinksInner := checkLink h ⟨nr,secondBody,.localBinder ((rightPlace nr).child .body)⟩,
    rightStillUsesOldLambda := (← termAtPath h nr [.arg]) == lam,
    oldLeftStillLinksInner := checkLink h link, leafIndices := (i,j) }

theorem shared_edit_checked :
    sharedEdit = some ⟨true,true,true,true,true,true,true,true,true,(1,0)⟩ := by decide +kernel

/-- Starting at a physically open use, scope rows remain available as
targets. Equal types alone cannot authorize an unrelated scope, and an
ancestor of the wrong type cannot accept the link. -/
def physicalEdit : Option (Bool × Bool × Bool × Bool) := do
  let (g,ty) := boolTy {}
  let (g,otherTy) ← mkArrow g ty ty
  let (g,outer) ← pushScope g 0 ty
  let (g,sibling) ← pushScope g 0 ty
  let (g,mid) ← pushScope g outer otherTy
  let (g,inner) ← pushScope g mid ty
  let (g,use) ← boundUse g inner inner
  let link : Link := ⟨use,[],.external inner⟩
  let changed ← relink? g link (.external outer)
  return (checkLink g link,checkLink changed.graph ⟨changed.use,[],.external outer⟩,
    (relink? g link (.external sibling)).isNone,(relink? g link (.external mid)).isNone)

theorem physical_edit_checked : physicalEdit = some (true,true,true,true) := by decide +kernel

/-- The selected lambda is reachable by 2^depth application paths. The
measurement counts resident term rows, independently of the unrolled tree. -/
def sharedFootprint (depth : Nat) : Option (Nat × Nat × Nat) := do
  let (g,root,_) ← sharedRoot depth
  let toLam := (List.replicate depth [Port.fn,.arg]).flatten
  let place := toLam.foldl Place.child (.root root)
  let route := toLam ++ [.body,.body]
  let pub ← relink? g ⟨root,route,.localBinder (place.child .body)⟩ (.localBinder place)
  return (g.terms.size,pub.graph.terms.size,route.length)

theorem footprint_depth16 : sharedFootprint 16 = some (36,71,34) := by decide +kernel

end Controls
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph.Places
