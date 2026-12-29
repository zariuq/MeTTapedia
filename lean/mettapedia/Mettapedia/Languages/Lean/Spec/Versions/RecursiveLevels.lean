module

public import Mettapedia.Languages.Lean.Spec.SignatureSupport
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionEquations

/-!
# The actual universe arguments of recursive calls

Although the signature is independent of every recursive name in the group, the equations use those names in the head and under the binders of recursive fields. They always use the declared vector of parameters, including in mutual families.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.RecursiveLevels

open SignatureSupport (Clear Input FreshField)
open Expr
open Lean4Lean (VLevel)
open _root_.Lean (Name)
open Recursors (Policy)

variable {d : InductDecl} {i j k : Nat} {xs ys : List Expr} {ns : List Name}
    {x : Expr} {c : Constructor} {p : Policy} {ls : List VLevel}

/-- Restrict just the occurrences of certain names. This is
invariant under term binders. A projection's owner is a record
name, never a recursor application. -/
def Uniform (ns : List Name) (ls : List VLevel) : Expr → Prop
  | .const n us => n ∈ ns → us = ls
  | .app f a => Uniform ns ls f ∧ Uniform ns ls a
  | .lam A b | .forallE A b => Uniform ns ls A ∧ Uniform ns ls b
  | .letE A v b => Uniform ns ls A ∧ Uniform ns ls v ∧ Uniform ns ls b
  | .proj _ _ z => Uniform ns ls z
  | .sort _ | .bvar _ | .lit _ => True

theorem absent (free : x.mentions ns = false) : Uniform ns ls x := by
  induction x with
  | const n us =>
    rw [mentions,any_nameEqB] at free
    intro seen
    exact (Bool.false_ne_true (free.symm.trans (List.contains_iff_mem.mpr seen))).elim
  | app _ _ f a | lam _ _ f a | forallE _ _ f a =>
    rw [mentions,Bool.or_eq_false_iff] at free
    exact ⟨f free.1,a free.2⟩
  | letE _ _ _ a b c =>
    simp only [mentions,Bool.or_eq_false_iff] at free
    exact ⟨a free.1.1,b free.1.2,c free.2⟩
  | proj _ _ _ ih => exact ih free
  | bvar | sort | lit => trivial

theorem specialize (seen : Uniform ns ls x) (us : List VLevel) :
    Uniform ns (ls.map (VLevel.inst us)) (x.instL us) := by
  induction x with
  | const n vs => exact fun m => congrArg (List.map (VLevel.inst us)) (seen m)
  | app _ _ f a | lam _ _ f a | forallE _ _ f a =>
    exact ⟨f seen.1,a seen.2⟩
  | letE _ _ _ a b c => exact ⟨a seen.1,b seen.2.1,c seen.2.2⟩
  | proj _ _ _ ih => exact ih seen
  | bvar | sort | lit => trivial

theorem instantiate (seen : Uniform ns (VLevel.params k) x) (len : ls.length = k) :
    Uniform ns ls (x.instL ls) := by
  have eq := specialize seen ls
  rwa [VLevel.inst_map_id len] at eq

theorem apply_args (head : Uniform ns ls x) (args : ∀ a ∈ xs, Uniform ns ls a) :
    Uniform ns ls (x.appN xs) := by
  induction xs generalizing x with
  | nil => exact head
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp args
    exact ih ⟨head,first⟩ tail

theorem apply_clear (head : Uniform ns ls x) (args : Clear ns xs) : Uniform ns ls (x.appN xs) :=
  apply_args head (fun e h => absent (args e h))

theorem abstracted (domains : Clear ns xs) (body : Uniform ns ls x) :
    Uniform ns ls (lamTel xs x) := by
  induction xs with
  | nil => exact body
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp domains
    exact ⟨absent first,ih tail⟩

theorem call (ns : List Name) (d : InductDecl) (p : Policy) (i k : Nat) :
    Uniform ns (VLevel.params (p.arity d)) (p.head d i k) := by
  apply apply_clear
  · intro _
    rfl
  · exact SignatureSupport.append
      (SignatureSupport.append (SignatureSupport.vars _ _ _) (SignatureSupport.vars _ _ _))
      (SignatureSupport.vars _ _ _)

variable (support : Input ns d)
include support

theorem recursive (p : Policy) (entry : (i,c) ∈ d.ctors) (n : Nat)
    {pos : Nat × List Expr × Nat × List Expr} (hit : pos ∈ InductDecl.recFields c.fields) :
    Uniform ns (VLevel.params (p.arity d)) (p.recursiveField d true n pos) := by
  obtain ⟨k,xs,j,is⟩ := pos
  obtain ⟨lt,kind⟩ := InductDecl.mem_recFields hit
  have fresh := support.fields _ entry _ (List.getElem_mem lt)
  change FreshField ns (c.fields[k]) at fresh
  change c.fields[k].kind = .recursive xs j is at kind
  rw [FreshField,kind] at fresh
  rw [Policy.recursiveField]
  apply abstracted
  · exact SignatureSupport.lift (SignatureSupport.lift (SignatureSupport.levels fresh.1 _ _) _ _) _ _
  · refine ⟨apply_clear (call ..) ?_,apply_clear (x := .bvar _) trivial (SignatureSupport.vars _ _ _)⟩
    intro e mem
    obtain ⟨x,ok,rfl⟩ := List.mem_map.mp mem
    rw [mentions_liftN,mentions_liftN]
    exact SignatureSupport.levels fresh.2 _ _ _ ok

variable (valid : d.Scoped) (fits : ∀ i c, (i,c) ∈ d.ctors →
    c.fields.map Field.type = ConstructorTelescopes.domains d 0 c.fields)
include valid fits

theorem binders (p : Policy) (entry : (i,c) ∈ d.ctors) :
    Clear ns (p.prefixTel d ++ liftTel (d.ntypes + d.nminors) 0
      (c.fields.map fun f => p.liftLevels d f.type)) := by
  have fields : Clear ns (c.fields.map Field.type) := by
    rw [fits _ _ entry]
    exact SignatureSupport.domains support (valid.fields _ entry) (support.fields _ entry) _
  refine SignatureSupport.append (SignatureSupport.prefixTel support valid fits p)
    (SignatureSupport.lift ?_ _ _)
  simpa only [List.map_map,Function.comp_def] using SignatureSupport.levels fields p d

theorem result (p : Policy) (entry : (i,c) ∈ d.ctors) (m : Nat) :
    Uniform ns (VLevel.params (p.arity d)) (p.rhs d m c) := by
  refine abstracted (binders support valid fits p entry) ?_
  apply apply_args (x := .bvar _) trivial
  intro a hit
  rcases List.mem_append.mp hit with localVar | member
  · exact absent (SignatureSupport.vars _ _ _ _ localVar)
  · obtain ⟨_,pos,rfl⟩ := List.mem_map.mp member
    exact recursive support p entry _ pos

/-- All recursive names in either side use one vector of
parameters. The result type has no recursive names at all. -/
theorem equation (p : Policy) (entry : (i,c) ∈ d.ctors) (m : Nat) :
    let eq := p.equation d m i c
    let vector := VLevel.params (p.arity d)
    Uniform ns vector eq.lhs ∧ Uniform ns vector eq.rhs ∧ eq.type.mentions ns = false := by
  have indices : Clear ns ((c.ret.map (p.liftLevels d)).map fun e =>
      e.liftN (d.ntypes + d.nminors) c.fields.length) :=
    SignatureSupport.shifted (SignatureSupport.levels (support.returns _ entry) p d) _ _
  rw [List.map_map] at indices
  have obj := SignatureSupport.constructed support entry
    (c.fields.length + d.nminors + d.ntypes) (SignatureSupport.vars _ 0 c.fields.length)
  have target : (p.liftLevels d _).mentions ns = false :=
    (mentions_instL _ _ _).trans obj
  have tel := binders support valid fits p entry
  refine ⟨abstracted tel ⟨apply_clear (call ..) indices,absent target⟩,result support valid fits p entry m,?_⟩
  apply SignatureSupport.telescope.mpr
  refine ⟨tel,?_⟩
  rw [mentions,Bool.or_eq_false_iff,Nested.mentions_appN]
  exact ⟨⟨rfl,indices⟩,target⟩

omit support valid fits in
theorem changed {n : Name} (hit : n ∈ ns) {us : List VLevel} (different : us ≠ ls) :
    ¬ Uniform ns ls (.const n us) := fun kept => different (kept hit)

end Mettapedia.Languages.Lean.Spec.Revision.RecursiveLevels
