module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeReachable

/-! Address-only simultaneous substitutions on a topologically ordered HOL
graph. Each original row is visited once. Substitutions retain the first
applicable source maplet and never recurse into a replacement. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory (Name)
open HOLNativeTermGraph (Graph Id TyKey TermKey TermNode)

abbrev Maplets := List (Id × Id)

def references (m : Array Id) (xs : List Id) : Option (List Id) :=
  xs.mapM fun i => m[i]?

/-- All supplied type addresses must exist; HOL ignores a non-variable type key. -/
def validTypeMap (g : Graph) (es : Maplets) : Bool :=
  es.all fun (value,key) => value < g.types.size && key < g.types.size

/-- HOL validates shadowed term maplets as well. A term key is a *free*
variable with the same type as its closed replacement. -/
def validTermMap (g : Graph) (es : Maplets) : Bool := es.all fun (value,key) => Id.run do
  let some ⟨.free _ kt,kty,0⟩ := g.terms[key]? | return false
  let some v := g.terms[value]? | return false
  return kt == kty && kty == v.ty && v.need == 0

def firstType (g : Graph) (es : Maplets) (n : Name) : Option Id :=
  es.findSome? fun (value,key) => do
    let .var other ← g.types[key]? | none
    guard (other = n)
    return value

def firstTerm (g : Graph) (es : Maplets) (n : Name) (ty : Id) : Option Id :=
  es.findSome? fun (value,key) => do
    let ⟨.free other kt,_,_⟩ ← g.terms[key]? | none
    guard (other = n ∧ kt = ty)
    return value

abbrev reachable := HOLNativeReachable.compute

def termChildren (g : Graph) (i : Id) : List Id :=
  match g.terms[i]? with
  | some ⟨.app f x,_,_⟩ => [f,x]
  | some ⟨.lam _ body,_,_⟩ => [body]
  | _ => []

def termMask (g : Graph) (roots : List Id) : Option (Array Bool) :=
  reachable g.terms.size (termChildren g) roots

def typeRoots (g : Graph) (live : Array Bool) : List Id :=
  (g.terms.toList.zipIdx.reverse).flatMap fun (row,i) =>
    if live[i]?.getD false then
      match row.key with
      | .lam d _ => [d,row.ty]
      | _ => [row.ty]
    else []

def typeChildren (g : Graph) (i : Id) : List Id :=
  match g.types[i]? with | some (.op _ args) => args | _ => []

def typeMask (g : Graph) (live : Array Bool) : Option (Array Bool) :=
  reachable g.types.size (typeChildren g) (typeRoots g live)

/-- Rewrite one active node after its children have been transformed. -/
def rewriteNode (source out : Graph) (typeId : Id → Option Id) (es : Maplets)
    (ids : Array Id) (i : Id) (row : TermNode) : Option (Graph × Id) := do
  match row.key with
  | .free n ty =>
    let mapped ← typeId ty
    if let some value := firstTerm source es n ty then return (out,value)
    if mapped = ty then return (out,i)
    HOLNativeTermGraph.mkFree out n mapped
  | .const c ty =>
    let mapped ← typeId ty
    if mapped = ty then return (out,i)
    HOLNativeTermGraph.mkConst out c mapped
  | .bound position ty =>
    let mapped ← typeId ty
    if mapped = ty then return (out,i)
    return HOLNativeTermGraph.putNode out ⟨.bound position mapped,mapped,position+1⟩
  | .app f x =>
    let f' ← ids[f]?
    let x' ← ids[x]?
    if f = f' ∧ x = x' then return (out,i)
    HOLNativeTermGraph.appCode out f' x'
  | .lam ty body =>
    let mapped ← typeId ty
    let body' ← ids[body]?
    if mapped = ty ∧ body' = body then return (out,i)
    HOLNativeTermGraph.lambdaCode out mapped body'

def rewriteRow (source : Graph) (typeId : Id → Option Id) (es : Maplets) (live : Array Bool)
    (state : Graph × Array Id) (row : TermNode) : Option (Graph × Array Id) := do
  let (out,ids) := state
  let i := ids.size
  if !(live[i]?.getD false) then return (out,ids.push i)
  let (next,id) ← rewriteNode source out typeId es ids i row
  return (next,ids.push id)

def rewriteTerms (source initial : Graph) (typeId : Id → Option Id) (es : Maplets) (live : Array Bool) :
    Option (Graph × Array Id) :=
  source.terms.foldlM (rewriteRow source typeId es live) (initial,#[])

private theorem listFold_induct {α β : Type} (f : α → β → Option α) (rows : List β)
    (P : Nat → α → Prop) (pc : Nat) (s out : α) (begin : P pc s)
    (advance : ∀ i row before after, rows[i]? = some row → P (pc+i) before →
      f before row = some after → P (pc+i+1) after)
    (done : rows.foldlM f s = some out) : P (pc+rows.length) out := by
  induction rows generalizing pc s with
  | nil => cases done; simpa using begin
  | cons row rest ih =>
    obtain ⟨next,stepped,later⟩ := Option.bind_eq_some_iff.mp done
    have first : P (pc+1) next := by simpa using advance 0 row s next rfl (by simpa using begin) stepped
    have fin := ih (pc+1) next first (fun i r b a read inv ok => by
      have := advance (i+1) r b a (by simpa using read)
        (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using inv) ok
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using this) later
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using fin

/-- Induction rule for the actual array fold, shared by ordinary and type
instantiation. The index identifies the original physical occurrence. -/
theorem rewriteTerms_induct {source initial out : Graph} {typeId : Id → Option Id} {es : Maplets}
    {live : Array Bool} {resultIds : Array Id} (P : Nat → Graph → Array Id → Prop)
    (start : P 0 initial #[]) (advance : ∀ i current ids row next ids',
      source.terms[i]? = some row → P i current ids →
      rewriteRow source typeId es live (current,ids) row = some (next,ids') → P (i+1) next ids')
    (ok : rewriteTerms source initial typeId es live = some (out,resultIds)) :
    P source.terms.size out resultIds := by
  unfold rewriteTerms at ok
  rw [← Array.foldlM_toList] at ok
  have final := listFold_induct (rewriteRow source typeId es live) source.terms.toList
    (fun n st => P n st.1 st.2) 0 (initial,#[]) (out,resultIds) start (by
      rintro i row ⟨current,ids⟩ ⟨next,ids'⟩ read inv step
      simpa using advance i current ids row next ids' (by simpa using read) (by simpa using inv) step) ok
  simpa using final

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
