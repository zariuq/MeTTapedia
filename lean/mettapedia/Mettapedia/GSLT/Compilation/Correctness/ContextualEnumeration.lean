module

public import Mettapedia.GSLT.Compilation.Correctness.PresentationSearch
public import Mathlib.Logic.Encodable.Pi

/-!
# An effective supply for contextual rule instances

A grammar can have countably many operations at a sort. Each operation
specifies the sorts it binds in each argument. At a requested sort the
reader either chooses a variable from the context or reads the children
of an operation under those extensions. The sort discipline is intrinsic.

A rule with finitely many contextual parameters therefore admits an
exhaustive supply of assignments. There can be infinitely many sites.
The numbering serves search only. The terms in an instance and the
rules of the compiled presentation retain their binding signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualEnumeration

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open PresentationSearch (Choice Supply Covers)

variable {S : Signature} {s : S.Srt} {Γ : Ctx S}

def index {α : Type} {a : α} {xs : List α} : Var xs a → Nat
  | .zero => 0
  | .succ v => index v + 1

def variableAt {α : Type} [DecidableEq α] (a : α) : (xs : List α) → Nat → Option (Var xs a)
  | [], _ => none
  | b :: _, 0 => if same : b = a then some (same.symm ▸ Var.zero) else none
  | _ :: xs, n+1 => (variableAt a xs n).map Var.succ

theorem variableAt_index {α : Type} [DecidableEq α] {a : α} {xs : List α} (v : Var xs a) :
    variableAt a xs (index v) = some v := by
  induction v with
  | zero => simp [index,variableAt]
  | succ v ih => simp [index,variableAt,ih]

variable [∀ t, Encodable (S.Op t)]

mutual
def height {Γ s} : Term S Γ s → Nat
  | .var _ => 1
  | .op _ xs => width xs + 1

def width {ports Γ} : Args S ports Γ → Nat
  | .nil => 1
  | .cons x xs => max (height x) (width xs) + 1
end

mutual
def term {Γ s} : Term S Γ s → Nat
  | .var v => Encodable.encode (Sum.inl (index v) : Nat ⊕ (Nat × Nat))
  | .op o xs => Encodable.encode (Sum.inr (Encodable.encode o, arguments xs) : Nat ⊕ (Nat × Nat))

def arguments {ports Γ} : Args S ports Γ → Nat
  | .nil => 0
  | .cons x xs => Encodable.encode (term x, arguments xs)
end

variable [DecidableEq S.Srt]

mutual
def readTerm (Γ : Ctx S) (s : S.Srt) : Nat → Nat → Option (Term S Γ s)
  | 0, _ => none
  | n+1, k => do
    let choice ← (Encodable.decode k : Option (Nat ⊕ (Nat × Nat)))
    match choice with
    | .inl i => return .var (← variableAt s Γ i)
    | .inr (op, children) =>
      let o ← (Encodable.decode op : Option (S.Op s))
      return .op o (← readArgs Γ (S.arity o) n children)

def readArgs (Γ : Ctx S) (ports : List (MetaArity S)) : Nat → Nat → Option (Args S ports Γ)
  | 0, _ => none
  | n+1, k =>
    match ports with
    | [] => some .nil
    | (bs, t) :: more => do
      let (x,xs) ← (Encodable.decode k : Option (Nat × Nat))
      return .cons (← readTerm (bs ++ Γ) t n x) (← readArgs Γ more n xs)
end

mutual
theorem term_exact {Γ s} (x : Term S Γ s) (n : Nat) (enough : height x ≤ n) :
    readTerm Γ s n (term x) = some x := by
  cases n with
  | zero => cases x <;> simp [height] at enough
  | succ n =>
    cases x with
    | var i =>
      rw [term,readTerm,Encodable.encodek]
      simp [variableAt_index]
    | op o xs =>
      simp only [height,Nat.add_le_add_iff_right] at enough
      rw [term,readTerm,Encodable.encodek]
      simp [arguments_exact xs n enough]
termination_by n

theorem arguments_exact {ports Γ} (xs : Args S ports Γ) (n : Nat) (enough : width xs ≤ n) :
    readArgs Γ ports n (arguments xs) = some xs := by
  cases n with
  | zero => cases xs <;> simp [width] at enough
  | succ n =>
    cases xs with
    | nil => rfl
    | cons x tail =>
      simp only [width, Nat.add_le_add_iff_right, max_le_iff] at enough
      rw [arguments, readArgs]
      simp [term_exact x n enough.1, arguments_exact tail n enough.2]
termination_by n
end

scoped instance terms : Encodable (Term S Γ s) where
  encode x := Encodable.encode (height x,term x)
  decode n := (Encodable.decode n : Option (Nat × Nat)).bind fun p => readTerm Γ s p.1 p.2
  encodek x := by
    rw [Encodable.encodek]
    exact term_exact x _ le_rfl

#print axioms term_exact

variable (B : Frame S) [Encodable B.Names]

@[instance_reducible] def parameter (s : S.Srt) : Encodable (Operator B.arity s) where
  encode x := Encodable.encode x.key
  decode n := do
    let x ← (Encodable.decode n : Option B.Names)
    if h : (B.arity x).2 = s then return h ▸ Operator.mk x
    else none
  encodek x := by
    cases x with
    | mk x => simp [Operator.key]

/-- A site's list of metavariable positions can have any ordering. -/
structure Slots (A : Frame S) where
  count : Nat
  nameAt : Fin count ≃ A.Names

@[instance_reducible] def assignments (A : Frame S) (order : Slots A) :
    Encodable (Assignment A.arity B.arity) := by
  letI : ∀ t, Encodable ((signature S B.arity).Op t) := fun t => by
    letI := parameter B t
    exact inferInstanceAs (Encodable (S.Op t ⊕ Operator B.arity t))
  let value := fun x : A.Names => Term (signature S B.arity) (A.arity x).1 (A.arity x).2
  letI : ∀ x : A.Names, Encodable (value x) := fun _ => terms
  exact Encodable.ofEquiv _ (Equiv.piCongrLeft value order.nameAt).symm

variable {Head : Type} {arity : Head → List (Ctx S × S.Srt)}
  (G : Presentation arity) [Encodable G.Site]
  (order : ∀ i, Slots (G.rule i).frame)

@[instance_reducible] def choices : Encodable (Choice G B) := by
  letI : ∀ i : G.Site, Encodable (Assignment (G.rule i).frame.arity B.arity) :=
    fun i => assignments B _ (order i)
  exact Encodable.ofEquiv (Σ i : G.Site, Assignment (G.rule i).frame.arity B.arity)
    ⟨fun r => ⟨r.site,r.values⟩,fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩

def supply : Supply G B := (choices B G order).decode

theorem covers : Covers (supply B G order) :=
  PresentationSearch.of_onto _ fun r =>
    ⟨(choices B G order).encode r, (choices B G order).encodek r⟩

variable [DecidableEq Head] [∀ t, DecidableEq (S.Op t)] [DecidableEq B.Names]
  {Request Value : Type} [DecidableEq Value] (label : Request → Value → Judgment arity B)

local instance : DecidableEq (Judgment arity B) := PresentationSearch.judgmentEq arity B

/-- All well-sorted choices at every site are covered. Only the syntax
and the declaration frames need effective descriptions. -/
theorem search_iff (guide : PresentationSearch.Guide) (cost : PresentationSearch.Code → Nat)
    (labels : ∀ j, ∃ q v, label q v = j) (q : Request) (v : Value) :
    (G.firings label).calls.leastModel q v ↔
      ∃ n, (PresentationSearch.search (supply B G order) guide cost (label q v) n).isSome :=
  PresentationSearch.transform_iff _ guide cost label labels (covers B G order) q v

#print axioms covers
#print axioms search_iff

theorem directed_iff (guide : PresentationSearch.Guide) (cost : PresentationSearch.Code → Nat)
    (labels : ∀ j, ∃ q v, label q v = j)
    {I : Type} [Nonempty I] (stage : I → Set G.Site)
    (directed : Directed (· ⊆ ·) stage) (all : ∀ i, ∃ k, i ∈ stage k)
    (q : Request) (v : Value) :
    (∃ n, (PresentationSearch.search (supply B G order) guide cost (label q v) n).isSome) ↔
      ∃ k, ((G.restrict (stage k)).firings label).calls.leastModel q v :=
  PresentationSearch.directed_iff _ guide cost label labels (covers B G order)
    stage directed all q v

namespace Examples

/-- Two sorts and a binding operator. Each true operation opens one
object variable of the first sort in its only field. -/
abbrev sig : Signature :=
  ⟨Bool,fun _ => Bool,fun op => if op then [([false],false)] else []⟩

local instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Bool)
local instance : ∀ t, Encodable (sig.Op t) := fun _ => inferInstanceAs (Encodable Bool)
local instance : ∀ t, DecidableEq (sig.Op t) := fun _ => inferInstanceAs (DecidableEq Bool)

def outer : Term sig [false] false :=
  .op true (.cons (.var (.succ .zero)) .nil)

def inner : Term sig [false] false :=
  .op true (.cons (.var .zero) .nil)

theorem preserve_owner :
    readTerm (S := sig) [false] false (height outer) (term outer) = some outer ∧
    readTerm (S := sig) [false] false (height outer) (term outer) ≠ some inner ∧
    readTerm (S := sig) [true] false (height outer) (term outer) = none ∧
    readTerm (S := sig) [] false (height outer) (term outer) = none := by
  refine ⟨term_exact outer _ le_rfl, ?_, ?_, ?_⟩
  · rw [term_exact outer _ le_rfl]
    intro h
    cases h
  · decide +kernel
  · decide +kernel

/-- The parameter takes the variable it is allowed to use as an
argument. The reader reconstructs the body in exactly that context. -/
abbrev one : Frame sig := ⟨Fin 1, fun _ => ([false],false)⟩
abbrev closed : Frame sig := ⟨Empty, Empty.elim⟩
abbrev slots : Slots one := ⟨1, Equiv.refl _⟩

def takeOuter : Assignment one.arity closed.arity :=
  fun _ => .op (.inl true) (.cons (.var (.succ .zero)) .nil)

theorem read_assignment :
    let E := assignments closed one slots
    E.decode (E.encode takeOuter) = some takeOuter :=
  (assignments closed one slots).encodek _

end Examples

#print axioms directed_iff
#print axioms Examples.preserve_owner
#print axioms Examples.read_assignment

end Mettapedia.GSLT.Compilation.Correctness.ContextualEnumeration
