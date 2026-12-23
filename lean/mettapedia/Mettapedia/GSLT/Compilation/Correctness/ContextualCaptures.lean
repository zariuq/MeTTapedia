module

public import Mettapedia.GSLT.Compilation.Correctness.BinderArguments
public import Mettapedia.GSLT.Compilation.Correctness.DependentCalls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead

/-!
# Shared binder slots of ordinary clauses

A formal applied explicitly already has its function sort. For a bare
body the binder slots available at every use determine its arity.
A step or path on a body runs at its binding place. Its reply is
then available in that scope to subsequent premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Captures

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open CoreReduction (Binding bindingSites)
open LbnfDecode (Decode)
open ParametricDecode (Hypothesis)
open DependentJudgments (remainderHead scopeSlot)

abbrev Env := List Binding

def lookup (env : Env) (x : String) := env.find? (·.name == x)

def ofSource (env : Env) : Pattern → Option Binding
  | .fvar x => lookup env x
  | _ => none

/-- Scope travels in the order of the premises, including intermediate
answers that occur on neither side of the movement. -/
def replies (ctx : List (String × TypeExpr)) (env : Env) :
    List (Hypothesis TypeExpr) → Env
  | [] => env
  | .proving _ [] _ (.fvar x) (.fvar y) :: ps =>
    let next := match lookup env x, lookup env y, ctx.lookup y with
      | some b,none,some a => {b with name := y, result := a} :: env
      | _,_,_ => env
    replies ctx next ps
  | _ :: ps => replies ctx env ps

def uses (names : List (Option String)) (p : Pattern) : List (String × Nat) :=
  (bindingSites .left names p).map (fun s => (s.name,s.names.length))

def support (env : Env) : Hypothesis TypeExpr → List (String × Nat)
  | .call c => c.args.flatMap (uses [])
  | .assuming c ps => c.args.flatMap (uses []) ++ ps.flatMap (support env)
  | .fresh x _ ps => (ps.flatMap (support env)).filter (·.1 != x)
  | .each _ x p => (support env p).filter (·.1 != x)
  | .absent x _ => [(x,0)]
  | .proving _ bs _ a b =>
    let names := if bs.isEmpty then ((ofSource env a).map (·.names)).getD []
      else List.replicate bs.length none
    uses names a ++ uses names b

def restrict (ps : List (String × Nat)) (b : Binding) : Binding :=
  let n := ps.foldl (fun d q => if q.1 == b.name then min d q.2 else d) b.sorts.length
  if n == b.sorts.length then b else
    -- Keep the same outer slots in both telescopes. A shadowed spelling
    -- cannot identify a slot after the intervening binder disappears.
    let outer := b.names.drop (b.names.length - n)
    let labels := outer.map fun name => if b.names.count name == 1 then name else none
    {b with names := labels, sorts := b.sorts.drop (b.sorts.length - n)}

theorem restrict_result (ps : List (String × Nat)) (b : Binding) :
    (restrict ps b).result = b.result ∧ (restrict ps b).name = b.name := by
  unfold restrict
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

/-- Narrowing keeps an outer telescope. Even a single shadowed label
can require a positional slot among named dependencies. Only use that
telescope if every shared label agrees with its position. A complete
named exchange still goes through the ordinary argument selector. -/
def slots (source target : BinderPositions.Scope) : Option (List Nat) :=
  if source.length > target.length then none
  else if source.any (fun x => x.isSome && target.count x > 1) then none
  else if source.contains none && BinderPositions.aligned source target then
    some (BinderPositions.positions source.length target.length)
  else BinderPositions.select source target

variable {source target : BinderPositions.Scope} {indices : List Nat}

/-- Every projected slot is in scope. Distinct formal slots remain
distinct when their source labels are unambiguous. -/
theorem slots_spec (ok : slots source target = some indices) :
    indices.length = source.length ∧ (∀ j ∈ indices, j < target.length) ∧
      (BinderPositions.Unambiguous source → indices.Nodup) := by
  unfold slots at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · cases ok
    refine ⟨by simp [BinderPositions.positions], ?_, fun _ => BinderArguments.positional_distinct _ _⟩
    intro j mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    have := List.mem_range.mp hi
    omega
  · exact ⟨(BinderArguments.bounds ok).1, (BinderArguments.bounds ok).2,
      BinderArguments.distinct ok⟩

/-- Positional narrowing and named exchange agree on every retained
name that is visible at the use site. -/
theorem slots_shared (ok : slots source target = some indices)
    {x : String} {i j : Nat} (declared : source[i]? = some (some x))
    (visible : BinderPositions.index target x = some j) :
    indices[i]? = some j := by
  unfold slots at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · rename_i h
    cases ok
    have aligned := (Bool.and_eq_true_iff.mp h).2
    have equal := List.all_eq_true.mp aligned (some x, i)
      (List.mem_zipIdx_iff_getElem?.mpr declared)
    simp [visible] at equal
    have hi := (List.getElem?_eq_some_iff.mp declared).choose
    simp [BinderPositions.positions, hi, equal]
  · exact BinderArguments.shared ok declared visible

/-- A shadowed dependency can select the same binder twice. Distinguish
that collision from a missing dependency or a partial exchange, even
when the scope check rejects the application before returning indices. -/
def placementError (source target : BinderPositions.Scope) (x : String) : String :=
  match BinderPositions.named source target with
  | some args =>
    if args.Nodup then s!"cannot place the dependencies of {x} in this scope"
    else s!"repeated binder arguments for {x}"
  | none => s!"cannot place the dependencies of {x} in this scope"

example : placementError [some "i",some "i"] [some "i",some "i"] "p" =
    "repeated binder arguments for p" := by decide

example : placementError [some "j",some "i"] [some "k",some "j"] "p" =
    "cannot place the dependencies of p in this scope" := by decide

/-- The order of the sorts is nearest first. An occurrence under a
permutation uses the corresponding projections in that same order. -/
def applyBody (env : Env) (names : List (Option String)) (x : String) : Decode Pattern := do
  if names.contains (some x) then return .fvar x
  let some b := lookup env x | return .fvar x
  let some indices := slots b.names names
    | throw (placementError b.names names x)
  let args := indices.map Pattern.bvar
  unless args.Nodup do throw s!"repeated binder arguments for {x}"
  return DeclaredApplications.applyAt x args

def term (env : Env) (names : List (Option String)) : Pattern → Decode Pattern
  | .fvar x => applyBody env names x
  | .bvar i => return .bvar i
  | .apply f xs => return .apply f (← xs.mapM (term env names))
  | .lambda x b => return .lambda x (← term env (x :: names) b)
  | .multiLambda n xs b => do
    let ns := if xs.length == n then xs.reverse.map some else List.replicate n none
    return .multiLambda n xs (← term env (ns ++ names) b)
  | .subst b x => return .subst (← term env (none :: names) b) (← term env names x)
  | .collection k xs r => do
    let items ← xs.mapM (term env names)
    if let some x := r then
      if (lookup env x).isSome then
        let tail ← applyBody env names x
        return .collection k (.apply remainderHead [tail] :: items) none
    return .collection k items r

def openScope (env : Env) (x : String) : Env := env.filter (·.name != x)

/-- A freshness test can look under a local binder in its subject.
Open only the outer slots not already supplied by that binder. -/
def missing (env : Env) (t : Pattern) : List (Option String × TypeExpr) := Id.run do
  let mut extra := []
  for site in bindingSites .left [] t do
    let some b := lookup env site.name | continue
    if (slots b.names (site.names ++ extra.map Prod.fst)).isSome then continue
    for (name,ty) in b.names.zip b.sorts do
      if name.isSome && (site.names ++ extra.map Prod.fst).contains name then continue
      extra := extra ++ [(name,ty)]
  return extra

def premise (env : Env) : Hypothesis TypeExpr → Decode (Hypothesis TypeExpr)
  | .call c => return .call {c with args := ← c.args.mapM (term env [])}
  | .assuming c ps =>
    return .assuming {c with args := ← c.args.mapM (term env [])} (← ps.mapM (premise env))
  | .fresh x a ps => return .fresh x a (← ps.mapM (premise (openScope env x)))
  | .each c x p => do
    let q := Hypothesis.each c x (← premise (openScope env x) p)
    let some b := lookup env c | return q
    return b.sorts.zipIdx.foldl (fun h i => .fresh (scopeSlot i.2) i.1 [h]) q
  | .proving k bs ends a b => do
    let domains := if bs.isEmpty then ((ofSource env a).map (·.sorts)).getD [] else bs
    let read := term env (List.replicate domains.length none)
    return .proving k domains ends (← read a) (← read b)
  | .absent x t => do
    let slots := missing env t
    let subject ← term env (slots.map Prod.fst) t
    return slots.zipIdx.foldl (fun p i => .fresh (scopeSlot i.2) i.1.2 [p])
      (.absent x subject)

def read (l : LanguageDef) (m : Movements.Movement) : Decode Movements.Movement := do
  let canonical := CoreReduction.coreSpelling l (CoreReduction.slotDepths l 0 m.left)
  let left := canonical m.left
  let right := canonical m.right
  let sides := bindingSites .left [] left ++ bindingSites .right [] right
  let plain := uses [] left ++ uses [] right
  let mut homes : Env := []
  for (x,_) in m.context do
    if plain.contains (x,0) then continue
    let some site := sides.find? (·.name == x) | continue
    let pattern := if site.site == .left then left else right
    let some b := CoreReduction.bindingAt l m.context [] [] (CoreReduction.resolve [] pattern) site
      | throw s!"cannot infer the binder types for {x} in {m.label}"
    homes := b :: homes
  let env := replies m.context homes m.premises
  let ps := plain ++ m.premises.flatMap (support env)
  let env := (env.map (restrict ps)).filter (!·.sorts.isEmpty)
  if env.isEmpty then return m
  let context := m.context.map fun (x,t) =>
    (x,((lookup env x).map fun b => b.sorts.foldr TypeExpr.arrow t).getD t)
  return {m with
    context
    left := CoreReduction.resolve [] (← term env [] m.left)
    right := CoreReduction.resolve [] (← term env [] m.right)
    premises := ← m.premises.mapM (premise env)}

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Captures
