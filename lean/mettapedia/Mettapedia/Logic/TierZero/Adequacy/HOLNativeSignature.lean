module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCheck
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMachine
public import Mettapedia.Languages.OpenTheory.SignatureFormation

/-! Receiver-owned declarations for the graph-resident HOL kernel. Source
variables can have arbitrary instantiations. Every repeated schema address
must receive a single target address. The search uses only type rows and
integer ports. OpenTheory types occur only in the interpretation theorems. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeSignature
open Mettapedia.Languages.OpenTheory
open HOLNativeTermGraph

structure Registry where
  arities : Array Nat
  schemes : Array Id

structure Assignment where
  targets : Array (Option Id)
  bindings : List (Name × Id) := []

def Assignment.target (p : Assignment) (i : Id) := (p.targets[i]?).join

def requireAt (p : Assignment) (i j : Id) : Option Assignment := do
  match ← p.targets[i]? with
  | none => return {p with targets := p.targets.set! i (some j)}
  | some old => guard (old = j); return p

def children (i : Id) : List Id → List Id → Assignment → Option Assignment
  | [], [], p => some p
  | x :: xs, y :: ys, p => do
    guard (x < i)
    children i xs ys (← requireAt p x y)
  | _,_,_ => none

def visit (g : Graph) (p : Assignment) (i : Id) : Option Assignment := do
  let some j := p.target i | return p
  let shape ← g.types[i]?
  let actual ← g.types[j]?
  match shape with
  | .var n =>
    match p.bindings.lookup n with
    | none => return {p with bindings := (n,j)::p.bindings}
    | some old => guard (old = j); return p
  | .op k xs =>
    let .op other ys := actual | none
    guard (k = other)
    children i xs ys p

def gather (g : Graph) (schema actual : Id) : Option Assignment := do
  guard (schema < g.types.size ∧ actual < g.types.size)
  let initial ← requireAt ⟨Array.replicate (schema+1) none,[]⟩ schema actual
  (List.range (schema+1)).reverse.foldlM (visit g) initial

def edges (p : Assignment) (i : Id) : List Id → List Id → Bool
  | [],[] => true
  | x :: xs, y :: ys => decide (x < i) && (p.target x == some y) && edges p i xs ys
  | _,_ => false

def agreesAt (g : Graph) (p : Assignment) (i j : Id) : Bool :=
  match g.types[i]?,g.types[j]? with
  | some (.var n),some _ => p.bindings.lookup n == some j
  | some (.op k xs),some (.op other ys) => k == other && edges p i xs ys
  | _,_ => false

def consistent (g : Graph) (p : Assignment) : Bool :=
  (List.range p.targets.size).all fun i => (p.target i).all (agreesAt g p i)

def matchType (g : Graph) (schema actual : Id) : Option Assignment := do
  let p ← gather g schema actual
  guard (p.target schema = some actual ∧ consistent g p = true)
  return p

def subst (τ : Id → Ty) (p : Assignment) : TypeSubst :=
  ⟨p.bindings.map fun (name,i) => (name,τ i)⟩

private theorem lookup_meaning (τ : Id → Ty) (vs : List (Name × Id)) (n : Name) :
    (vs.map fun (name,i) => (name,τ i)).lookup n = (vs.lookup n).map τ := by
  induction vs with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨k,i⟩ := h
    cases tag : n == k <;> simp [List.lookup,tag,ih]

private theorem at_consistent {g : Graph} {p : Assignment} (ok : consistent g p = true)
    (atRow : p.target i = some j) : agreesAt g p i j = true := by
  have bound : i < p.targets.size := by
    by_contra no
    simp [Assignment.target,Array.getElem?_eq_none (Nat.le_of_not_gt no)] at atRow
  have yes := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  simpa [atRow] using yes

private theorem edges_meaning (τ : Id → Ty) (p : Assignment) (i : Id) (xs ys : List Id)
    (ih : ∀ x < i, ∀ y, p.target x = some y → (subst τ p).apply (τ x) = τ y)
    (ok : edges p i xs ys = true) :
    (xs.map τ).map (subst τ p).apply = ys.map τ := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [edges]
  | cons x xs h =>
    cases ys with
    | nil => simp [edges] at ok
    | cons y ys =>
      obtain ⟨⟨lt,atX⟩,tail⟩ := (show (x<i ∧ p.target x = some y) ∧ edges p i xs ys = true by simpa [edges] using ok)
      simp [ih x lt y atX,h ys tail]

theorem consistent_meaning (τ : Id → Ty) (operators : Id → TypeOp) (model : TypeModel g operators τ)
    (p : Assignment) (ok : consistent g p = true) (i j : Id) (assignment : p.target i = some j) :
    (subst τ p).apply (τ i) = τ j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    have here := at_consistent ok assignment
    cases l : g.types[i]? with
    | none => simp [agreesAt,l] at here
    | some left =>
      cases r : g.types[j]? with
      | none => cases left <;> simp [agreesAt,l,r] at here
      | some right =>
        cases left with
        | var n =>
          have found : p.bindings.lookup n = some j := by simpa [agreesAt,l,r] using here
          rw [model i _ l]
          simp [TypeSubst.lookup,subst,lookup_meaning,found]
        | op k xs =>
          cases right with
          | var n => simp [agreesAt,l,r] at here
          | op k' ys =>
            obtain ⟨rfl,childrenOk⟩ := (show k = k' ∧ edges p i xs ys = true by simpa [agreesAt,l,r] using here)
            rw [model i _ l,model j _ r]
            simp [edges_meaning τ p i xs ys (fun x hx y hy => ih x hx y hy) childrenOk]

theorem matched_instance (τ : Id → Ty) (operators : Id → TypeOp) (model : TypeModel g operators τ)
    {schema actual : Id} {p : Assignment} (ok : matchType g schema actual = some p) :
    (subst τ p).apply (τ schema) = τ actual := by
  obtain ⟨built,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  by_cases valid : built.target schema = some actual ∧ consistent g built = true
  · have eq : built = p := by simpa [guard,valid] using tail
    subst p
    exact consistent_meaning τ operators model built valid.2 schema actual valid.1
  · simp [guard,valid] at tail

def typeLicensed (reg : Registry) : TyKey → Bool
  | .var _ => true
  | .op symbol children => reg.arities[symbol]? == some children.length

def termLicensed (reg : Registry) (g : Graph) (row : TermNode) : Bool :=
  match row.key with
  | .const symbol actual => (reg.schemes[symbol]?).any (fun schema => (matchType g schema actual).isSome)
  | _ => true

structure Interprets (reg : Registry) (signature : SignatureFormation.Signature)
    (operators : Id → TypeOp) (constants : Id → Const) (τ : Id → Ty) : Prop where
  arity : ∀ i a, reg.arities[i]? = some a → signature.typeOperators (operators i) = some a
  schema : ∀ i s, reg.schemes[i]? = some s → signature.constants (constants i) = some (τ s)

theorem licensed_instance (authority : Interprets reg sig ops consts τ) (model : TypeModel g ops τ)
    (row : TermNode) (shape : row.key = .const c a) (ok : termLicensed reg g row = true) :
    SignatureFormation.ConstantInstance sig (consts c) (τ a) := by
  simp only [termLicensed,shape,Option.any_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨schema,registered,p,matched⟩ := ok
  exact ⟨τ schema,subst τ p,authority.schema c schema registered,matched_instance τ ops model matched⟩

theorem licensed_types (authority : Interprets reg sig ops consts τ) (model : TypeModel g ops τ)
    (older : TypeOrder g) (license : ∀ (i : Id) (row : TyKey), g.types[i]? = some row → typeLicensed reg row = true)
    {i : Id} {ty : TyKey} (atType : g.types[i]? = some ty) : SignatureFormation.TypeFormed sig (τ i) := by
  induction i using Nat.strong_induction_on generalizing ty with
  | ind i ih =>
    cases ty with
    | var n => rw [model i _ atType]; simp [SignatureFormation.TypeFormed]
    | op k xs =>
      have ar : reg.arities[k]? = some xs.length := by simpa [typeLicensed] using license i _ atType
      rw [model i _ atType,SignatureFormation.TypeFormed]
      refine ⟨by simpa using authority.arity k _ ar,?_⟩
      intro t ht
      obtain ⟨child,m,rfl⟩ := List.mem_map.mp ht
      have h := older i k xs atType child m
      have bound := (Array.getElem?_eq_some_iff.mp atType).1
      exact ih child h (Array.getElem?_eq_getElem (lt_trans h bound))

#print axioms licensed_instance
#print axioms licensed_types
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeSignature
