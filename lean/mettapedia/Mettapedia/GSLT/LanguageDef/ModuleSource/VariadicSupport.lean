module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicFields
public import Std.Data.String.ToNat

/-!
# Finite support for an arity-indexed judgment family

A family is declared once. The finite formation problem uses those
telescopes requested by the rules and by any further submitted calls.
The key is the authored judgment and its field shapes. Values, binder
names and the positions of equal requests play no role in the key.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextualOperationDeclarations (Argument)
open JudgmentTelescopes (Header Library)
open LbnfDecode (Decode node list)
open ParametricDecode (Hypothesis)
open MovementTelescopes (Statement Site Declarations Origin)

inductive Family
  | fixed (header : Header)
  | indexed (declaration : Judgments.Declaration)

abbrev Key := String × List Shape

def Family.name : Family → String
  | .fixed h => h.name
  | .indexed j => j.name

def family (raw : Atom) : Decode Family := do
  let (kind,_) ← node (← Judgments.Notation.signature raw)
  if kind == "JTelescope" || kind == "JTelescopeOutputs" then
    return .fixed (← JudgmentTelescopes.header raw)
  let d ← Judgments.Decode.declaration raw
  if (d.inputs ++ d.outputs).any varying then return .indexed d
  return .fixed (← JudgmentTelescopes.header raw)

/-- Select the arity from each indicated field of this call. -/
def Family.atUse (h : Family) (args : List Pattern) : Option Key := do
  match h with
  | .fixed v =>
    guard (v.fields.length = args.length)
    return (v.name,[])
  | .indexed d =>
    let fields := d.inputs ++ d.outputs
    guard (fields.length = args.length)
    return (d.name,← (fields.zip args).mapM fun (t,p) => shape t p)

theorem Family.belong {d : Family} {args : List Pattern} {k : Key}
    (ok : d.atUse args = some k) : k.1 = d.name := by
  cases d <;> simp only [atUse,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  · obtain ⟨_,_,rfl⟩ := ok; rfl
  · obtain ⟨_,_,_,_,rfl⟩ := ok; rfl

def Family.atShape (d : Family) (sh : List Shape) : Decode Header := do
  match d with
  | .fixed h =>
    unless sh.isEmpty do throw "unexpected arity on a fixed telescope"
    return h
  | .indexed j =>
    let ts := j.inputs ++ j.outputs
    unless ts.length == sh.length do throw "wrong number of judgment fields"
    let args ← (ts.zip sh).mapM fun (ty,q) => do
      let a ← specialize ty q
      pure (⟨"",[],a⟩ : Argument)
    return {
      name := j.name
      inputs := args.take j.inputs.length
      outputs := args.drop j.inputs.length
      observation := j.observation
    }

def Family.keys (d : Family) (uses : List Judgments.Call) : Decode (List Key) := do
  match d with
  | .fixed h => return [(h.name,[])]
  | .indexed _ =>
    let calls := uses.filter fun c => c.head == d.name
    let some keys := calls.mapM fun c => d.atUse c.args
      | throw s!"incompatible binder group at {d.name}"
    if keys.isEmpty then throw s!"no width supplied at {d.name}"
    return keys.eraseDups

def position (ks : List Key) (k : Key) := (ks.idxOf k).repr

theorem position_injective {ks : List Key} {k k' : Key} (h : k ∈ ks) :
    position ks k = position ks k' ↔ k = k' := by
  exact ⟨fun eq => (List.idxOf_inj h).mp (Nat.repr_injective eq), by rintro rfl;rfl⟩

structure Support where
  families : List Family
  keys : List Key
  names : (families.map Family.name).Nodup
  unique : keys.Nodup

def support (fs : List Family) (calls : List Judgments.Call) : Decode Support := do
  if names : (fs.map Family.name).Nodup then
    let keys := (← fs.mapM (·.keys calls)).flatten
    if unique : keys.Nodup then return ⟨fs,keys,names,unique⟩
    else throw "duplicate family specialization"
  else throw "duplicate judgment family"

namespace Support

variable (s : Support)

def locate (c : Judgments.Call) : Option Key := do
  let d ← s.families.find? fun d => d.name == c.head
  let k ← d.atUse c.args
  guard (k ∈ s.keys)
  return k

theorem located {c : Judgments.Call} {k : Key} (h : s.locate c = some k) :
    k ∈ s.keys ∧ k.1 = c.head := by
  simp only [locate,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨d,found,k,seen,_,inside,rfl⟩ := h
  have key := List.find?_some found
  refine ⟨?_,(Family.belong seen).trans (eq_of_beq key)⟩
  by_contra absent
  simp [absent] at inside

def call (c : Judgments.Call) : Decode Judgments.Call := do
  let some k := s.locate c | throw s!"no checked profile for {c.head}"
  return ⟨position s.keys k,c.args⟩

theorem retains {c b : Judgments.Call} (h : s.call c = .ok b) :
    b.args = c.args ∧ ∃ k ∈ s.keys, k.1 = c.head ∧ s.locate c = some k ∧ b.head = position s.keys k := by
  cases eq : s.locate c with
  | none => simp [call,eq] at h
  | some k =>
    have same : (⟨position s.keys k,c.args⟩ : Judgments.Call) = b := by
      simp [call,eq] at h
      exact Except.ok.inj h
    subst b
    exact ⟨rfl,k,(s.located eq).1,(s.located eq).2,rfl,rfl⟩

theorem reflects {a b x y : Judgments.Call} (l : s.call a = .ok x) (r : s.call b = .ok y) :
    x.head = y.head ↔ s.locate a = s.locate b := by
  obtain ⟨_,u,hu,_,p,h⟩ := s.retains l
  obtain ⟨_,v,_,_,q,g⟩ := s.retains r
  rw [h,g,p,q,Option.some.injEq,position_injective hu]

theorem faithful (x y z : Judgments.Call) (a : s.call x = .ok z)
    (b : s.call y = .ok z) : x = y := by
  obtain ⟨hx,u,_,name,k,_⟩ := s.retains a
  obtain ⟨hy,v,_,name',k',_⟩ := s.retains b
  have eq := (s.reflects a b).mp rfl
  rw [k,k',Option.some.injEq] at eq
  subst v
  cases x;cases y
  exact congrArg₂ Judgments.Call.mk (name.symm.trans name') (hx.symm.trans hy)

end Support

end Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic
