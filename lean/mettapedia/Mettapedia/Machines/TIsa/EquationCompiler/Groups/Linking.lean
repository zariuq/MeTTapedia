module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Names
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Arguments

/-!
# Linking calls in a lexical group

Callee names live in the enclosing function scope. A self transfer
takes its target from the definition being translated. An explicit
call names its target, including a forward reference. No operation on
a callee name other than identity is required. Only the eventual
dispatch table assigns concrete word labels.

The command tree is shared with the one-function compiler. The
transfer port now carries a target-dependent argument vector. Linking
checks every alternative, even one that no test takes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Tree Env Path)

structure Signature (F : Type) where
  main : F
  names : List F
  defined : ∀ f, f ∈ names
  once : names.Nodup
  arity : F → Nat

variable {F : Type} {sig : Signature F} {d : Nat}

def maximum (measure : F → Nat) : List F → Nat
  | [] => 0
  | f::rest => max (measure f) (maximum measure rest)

theorem maximum_iff (measure : F → Nat) (members : List F) (bound : Nat) :
    maximum measure members ≤ bound ↔ ∀ f ∈ members, measure f ≤ bound := by
  induction members with
  | nil => simp [maximum]
  | cons _ _ ih => simp [maximum,max_le_iff,ih]

def width (sig : Signature F) := maximum sig.arity sig.names

theorem arity_le (sig : Signature F) (f : F) : sig.arity f ≤ width sig :=
  (maximum_iff sig.arity sig.names (width sig)).mp le_rfl _ (sig.defined f)

theorem minimal (sig : Signature F) (n : Nat) :
    width sig ≤ n ↔ ∀ f, sig.arity f ≤ n := by
  rw [width,maximum_iff]
  exact ⟨fun h f => h f (sig.defined f),fun h f _ => h f⟩

structure Request (F : Type) (d : Nat) where
  name : Option F
  args : List (Expr (Fin d) Word)

structure Transfer (sig : Signature F) (d : Nat) where
  target : F
  args : Fin (sig.arity target) → Expr (Fin d) Word

abbrev Source (F : Type) := Tree (Request F)
abbrev Code (sig : Signature F) := Tree (Transfer sig)
abbrev Family (sig : Signature F) := (f : F) → Code sig (sig.arity f)
abbrev Definitions (sig : Signature F) := (f : F) → Source F (sig.arity f)

def resolve (sig : Signature F) (owner : F) (c : Request F d) : Option (Transfer sig d) :=
  if eq : c.args.length = sig.arity (c.name.getD owner) then
    some ⟨c.name.getD owner,fun i => c.args.get (i.cast eq.symm)⟩
  else none

theorem resolve_iff (sig : Signature F) (owner : F) (c : Request F d) :
    (resolve sig owner c).isSome ↔ c.args.length = sig.arity (c.name.getD owner) := by
  unfold resolve
  split <;> simp_all

theorem named_self (sig : Signature F) (owner : F) (args : List (Expr (Fin d) Word)) :
    resolve sig owner ⟨none,args⟩ = resolve sig owner ⟨some owner,args⟩ := by
  unfold resolve
  simp

def link (sig : Signature F) (owner : F) : {d : Nat} → Source F d → Option (Code sig d)
  | _, .answer e => some (.answer e)
  | _, .other => some .other
  | _, .again c => (resolve sig owner c).map .again
  | _, .choose t truth a b => do
    return .choose t truth (← link sig owner a) (← link sig owner b)
  | _, .assign v b => (link sig owner b).map (.assign v)
  | _, .wait a b => do
    return .wait (← link sig owner a) (← link sig owner b)

def demands (owner : F) : {d : Nat} → Source F d → List (F × Nat)
  | _, .answer _ | _, .other => []
  | _, .again c => [(c.name.getD owner,c.args.length)]
  | _, .choose _ _ a b => demands owner a ++ demands owner b
  | _, .assign _ b => demands owner b
  | _, .wait a b => demands owner a ++ demands owner b

def Well (sig : Signature F) (owner : F) (b : Source F d) :=
  ∀ c ∈ demands owner b, c.2 = sig.arity c.1

theorem link_iff (sig : Signature F) (owner : F) (input : Source F d) :
    (link sig owner input).isSome ↔ Well sig owner input := by
  induction input with
  | answer | other => simp [link,Well,demands]
  | again => simp [link,Well,demands,resolve_iff]
  | assign _ _ ih => simpa only [link,Option.isSome_map,Well,demands] using ih
  | choose _ _ a b ha hb | wait a b ha hb =>
    rw [link]
    simp only [Well,demands,List.forall_mem_append] at *
    rw [← ha,← hb]
    cases link sig owner a <;> cases link sig owner b <;> simp

/-- Linking a call records the same callee and the same operands in
order. In particular a smaller active prefix is never padded by a read. -/
theorem operands_preserved (owner : F) (c : Request F d) {call : Transfer sig d}
    (ok : resolve sig owner c = some call) :
    call.target = c.name.getD owner ∧
      (List.finRange (sig.arity call.target)).map call.args = c.args := by
  unfold resolve at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    rename_i sizes
    refine ⟨rfl,List.ext_getElem (by simp [sizes]) ?_⟩
    intro i hi hj
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  · contradiction

theorem whole_iff (sig : Signature F) (source : Definitions sig) :
    (∃ code : Family sig, ∀ f, link sig f (source f) = some (code f)) ↔
      ∀ f, Well sig f (source f) := by
  constructor
  · rintro ⟨code,ok⟩ f
    exact (link_iff ..).mp (by rw [ok];rfl)
  · intro well
    have present (f : F) := (link_iff sig f (source f)).mpr (well f)
    exact ⟨fun f => (link sig f (source f)).get (present f),fun _ => (Option.some_get _).symm⟩

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
