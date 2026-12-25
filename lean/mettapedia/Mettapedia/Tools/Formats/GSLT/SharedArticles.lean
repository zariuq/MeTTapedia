module

public import Mettapedia.Tools.Formats.GSLT.NamedArticles

/-!
# Shared syntax in judgment articles

A reference supplies a term, not a proof, a variable binding or
an authority. The proof and instance tables have separate scopes.
Each node carries the size of the syntax it represents so that a
receiver can bound the cost of exposing the two articles before
walking repeated branches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.GSLT.SharedArticles

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)

structure Entry where
  term : Atom
  cost : Nat
  exactCost : cost = term.size

namespace Entry

def raw (x : Atom) : Entry := ⟨x,x.size,rfl⟩

def symbol (s : String) : Entry := raw (.sym s)

def node (children : List Entry) : Entry where
  term := .expr (children.map Entry.term)
  cost := 1 + (children.map Entry.cost).sum
  exactCost := by
    rw [Atom.size,List.map_map]
    have eq : Entry.cost = Atom.size ∘ Entry.term := funext Entry.exactCost
    rw [eq]

def twice (e : Entry) := node [e,e]

def double (e : Entry) : Nat → Entry
  | 0 => e
  | n+1 => twice (double e n)

theorem repeated (e : Entry) (n : Nat) :
    (double e n).cost + 1 = 2^n * (e.cost+1) := by
  induction n with
  | zero => simp [double]
  | succ n ih =>
    rw [double,Nat.pow_succ,Nat.mul_right_comm,← ih]
    simp only [twice,node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

end Entry

abbrev Decode := Except String
abbrev Table := Array (Entry × Bool)
abbrev Read := StateT Table Decode

def natural : Atom → Decode Nat
  | .gnd (.int (.ofNat i)) => .ok i
  | _ => .error "expected a natural"

def ref (i : Atom) : Read Entry := do
  let k+1 ← natural i | throw "zero is not a table reference"
  let xs ← get
  if valid : k < xs.size then
    let (t,used) := xs[k]
    unless used do set (xs.set k (t,true))
    return t
  else throw "reference outside the earlier terms"

def entry : Atom → Read Entry
  | .gnd (.str s) => return .raw (.gnd (.str s))
  | .expr [.sym "name",i] => do
    let k ← natural i
    unless k + 1 < UInt32.size do throw "invalid local name"
    return .symbol s!"@{k}"
  | .expr [.sym "bound",i] => return .symbol s!"^{← natural i}"
  | .expr [.sym "lam",i] => return .node [.symbol "lam",← ref i]
  | .expr (.sym "app" :: .gnd (.str "@tuple") :: xs) => return .node (← xs.mapM ref)
  | .expr [.sym "app",.gnd (.str "arguments")] => return .symbol "arguments"
  | .expr (.sym "app" :: .gnd (.str "arguments") :: xs) =>
    return .node (.symbol "arguments" :: (← xs.mapM ref))
  | _ => throw "outside the shared judgment grammar"

def table {α : Type} (header : Atom) (body : Read α) : Decode α := do
  let .expr (.sym "terms" :: cells) := header | throw "missing term table"
  let action : Read α := do
    for cell in cells do
      let v ← entry cell
      modify (·.push (v,false))
    body
  let (result,state) ← action.run #[]
  unless state.all Prod.snd do throw "unreferenced shared term"
  return result

def field : Atom → Read Entry
  | .expr [.sym "binding",k,ty] => return .node [.symbol "binding",← ref k,← ref ty]
  | .expr [.sym "hypothesis",tag,k,xs,ys] =>
    return .node [.symbol "hypothesis",.raw tag,.raw k,← ref xs,← ref ys]
  | _ => throw "malformed local context"

def sequent : Atom → Read Entry
  | .expr [.sym "sequent",j,xs,ys,.expr (.sym "context"::ctx)] =>
    return .node [.symbol "sequent",.raw j,← ref xs,← ref ys,
      .node (.symbol "context" :: (← ctx.mapM field))]
  | _ => throw "missing shared sequent"

def step : Atom → Read Entry
  | .expr (op::q::rest) => return .node (.raw op :: (← sequent q) :: rest.map Entry.raw)
  | _ => throw "missing proof step"

def supply : Atom → Read Entry
  | .expr [name,key] => return .node [.raw name,← ref key]
  | _ => throw "missing assignment"

def values : Atom → Read Entry
  | .expr [.sym "instance",i,r,.expr fields] =>
    return .node [.symbol "instance",.raw i,.raw r,.node (← fields.mapM supply)]
  | _ => throw "missing rule instance"

structure Packet where
  proof : Entry
  conclusion : Entry
  substitutions : Entry

def read (derivation sub : Atom) : Decode Packet := do
  let .expr (.sym "derivation"::ts::steps) := derivation | throw "missing derivation"
  let .expr [.sym "Shared",us,root,.expr (.sym "instances"::inst)] := sub
    | throw "missing shared substitutions"
  let proof ← table ts do
    return Entry.node (.symbol "derivation" :: (← steps.mapM step))
  let (q,assignments) ← table us do
    return (← sequent root, Entry.node (.symbol "instances" :: (← inst.mapM values)))
  return ⟨proof,q,assignments⟩

def Packet.cost (p : Packet) : Nat :=
  p.proof.cost + p.conclusion.cost + p.substitutions.cost

theorem Packet.exactCost (p : Packet) :
    p.cost = p.proof.term.size + p.conclusion.term.size + p.substitutions.term.size := by
  rw [cost,p.proof.exactCost,p.conclusion.exactCost,p.substitutions.exactCost]

def Packet.agrees (p : Packet) : Bool := Id.run do
  let .expr (.sym "derivation"::steps) := p.proof.term | return false
  let some (.expr (_ :: root :: _)) := steps.getLast? | return false
  return root == p.conclusion.term

inductive Failure where
  | outside (reason : String)
  | expansion (needed : Nat)
  | wrongConclusion
  deriving Repr

def expose (limit : Nat) (p : Packet) : Except Failure (Atom × Atom) :=
  if limit < p.cost then .error (.expansion p.cost)
  else if p.agrees then .ok (p.proof.term,p.substitutions.term)
  else .error .wrongConclusion

theorem expose_iff (limit : Nat) (p : Packet) (x y : Atom) :
    expose limit p = .ok (x,y) ↔
      x = p.proof.term ∧ y = p.substitutions.term ∧ p.agrees = true ∧
        x.size + p.conclusion.term.size + y.size ≤ limit := by
  constructor
  · intro ok
    unfold expose at ok
    split at ok
    · contradiction
    · rename_i h
      split at ok
      · rename_i same
        cases ok
        exact ⟨rfl,rfl,same,by rw [← Packet.exactCost]; exact Nat.not_lt.mp h⟩
      · contradiction
  · rintro ⟨rfl,rfl,same,room⟩
    have bound : p.cost ≤ limit := by rw [Packet.exactCost]; exact room
    simp [expose,Nat.not_lt.mpr bound,same]

def resolve (limit : Nat) (proof sub : Atom) : Except Failure (Atom × Atom) :=
  match sub with
  | .expr (.sym "Shared" :: _) => do
    let p ← (read proof sub).mapError .outside
    expose limit p
  | _ => .ok (proof,sub)

theorem accepted {limit : Nat} {proof a x y : Atom} {tail : List Atom}
    (shared : a = .expr (.sym "Shared" :: tail))
    (ok : resolve limit proof a = .ok (x,y)) :
    ∃ p, read proof a = .ok p ∧ x = p.proof.term ∧
      y = p.substitutions.term ∧ p.agrees = true ∧
      x.size + p.conclusion.term.size + y.size ≤ limit := by
  subst a
  rw [resolve] at ok
  cases h : read proof (.expr (.sym "Shared" :: tail)) with
  | error reason => rw [h] at ok; contradiction
  | ok p =>
    refine ⟨p,rfl,(expose_iff _ _ _ _).mp ?_⟩
    rw [h] at ok
    exact ok

end Mettapedia.Tools.Formats.GSLT.SharedArticles
