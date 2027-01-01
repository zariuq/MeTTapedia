module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Linking

/-!
# A single self-calling definition keeps its original code

Embed the old function in a group. Link every call by the same
name and arity check as for a group, then specialize self transfers
back to the argument-only port. This round trip is exact as syntax,
so it commutes with any subsequent command generator and cost model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Phrase Tree)

variable {F : Type} {sig : Signature F} {d : Nat}

def liftBody (sig : Signature F) (f : F) (named : Bool) :
    {d : Nat} → Phrase (sig.arity f) d → Source F d
  | _, .answer e => .answer e
  | _, .other => .other
  | _, .again args =>
    .again ⟨if named then some f else none, (List.finRange _).map args⟩
  | _, .choose t truth a b => .choose t truth (liftBody sig f named a) (liftBody sig f named b)
  | _, .assign v b => .assign v (liftBody sig f named b)
  | _, .wait a b => .wait (liftBody sig f named a) (liftBody sig f named b)

variable [DecidableEq F]

def direct (f : F) (c : Transfer sig d) : Option (Phrase (sig.arity f) d) :=
  if eq : c.target = f then
    some (.again (fun i => c.args (i.cast (congrArg sig.arity eq.symm))))
  else none

def single (f : F) : {d : Nat} → Code sig d → Option (Phrase (sig.arity f) d)
  | _, .answer e => some (.answer e)
  | _, .other => some .other
  | _, .again c => direct f c
  | _, .choose t truth a b => do return .choose t truth (← single f a) (← single f b)
  | _, .assign v b => (single f b).map (.assign v)
  | _, .wait a b => do return .wait (← single f a) (← single f b)

theorem same_args (sig : Signature F) (f : F)
    (args : Fin (sig.arity f) → Expr (Fin d) Word) (named : Bool) :
    (resolve sig f ⟨if named then some f else none,(List.finRange _).map args⟩).bind
      (direct f) = some (.again args) := by
  have r : (if named then some f else none).getD f = f := by cases named <;> rfl
  simp only [resolve,r,List.length_map,List.length_finRange,↓reduceDIte,Option.bind_some,direct]
  congr 2
  funext i
  simp

theorem same_syntax (sig : Signature F) (f : F) (named : Bool)
    (b : Phrase (sig.arity f) d) :
    (link sig f (liftBody sig f named b)).bind (single f) = some b := by
  induction b with
  | answer | other => rfl
  | again args =>
    rw [liftBody,link]
    have round := same_args sig f args named
    generalize resolve sig f _ = linkTo at round ⊢
    cases linkTo <;> exact round
  | assign v b ih =>
    obtain ⟨dest,linked,solo⟩ := Option.bind_eq_some_iff.mp ih
    rw [liftBody,link,linked,Option.map_some,Option.bind_some,single,solo,Option.map_some]
  | choose t test a b left right | wait a b left right =>
    obtain ⟨x,first,soloX⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨y,second,soloY⟩ := Option.bind_eq_some_iff.mp right
    simp [liftBody,link,first,second,single,soloX,soloY]

theorem same_image {R : Type*} (sig : Signature F) (f : F)
    (compile : Phrase (sig.arity f) d → R) (named : Bool) (b : Phrase (sig.arity f) d) :
    ((link sig f (liftBody sig f named b)).bind (single f)).map compile = some (compile b) := by
  rw [same_syntax,Option.map_some]

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
