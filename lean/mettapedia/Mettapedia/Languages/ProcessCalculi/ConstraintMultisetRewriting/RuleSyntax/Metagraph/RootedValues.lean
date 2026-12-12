module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PersistentParts

/-! # Membership, part addresses and sharing
A present occurrence names one root. Node addresses may also be reached through
ordered ports, regardless of the number of roots at that node. Redirecting
one root does not replace an immutable child of a different occurrence.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
variable {O : Type*} [DecidableEq O]

structure Roots (O : Type*) (Address : Type*) where
  live : Finset O
  target : O → Address

def Roots.retarget {N : Type*} (roots : Roots O N) (o : O) (node : N) : Roots O N :=
  {roots with target := Function.update roots.target o node}

def Roots.read (roots : Roots O Nat) (values : List Tree) (o : O) :=
  if o ∈ roots.live then values[roots.target o]? else none

def Roots.multiplicity (roots : Roots O Nat) (i : Nat) :=
  (roots.live.filter fun o => roots.target o = i).card

def Roots.take (roots : Roots O Nat) (o : O) : Roots O Nat := {roots with live := roots.live.erase o}

theorem take_observation (roots : Roots O Nat) (vs : List Tree) (o q : O) :
    (roots.take o).read vs q = if q = o then none else roots.read vs q := by
  by_cases eq : q = o <;> simp [Roots.read,Roots.take,eq]

def follow? (h : Heap) (i : Nat) : Path → Option Nat
  | [] => if i < h.length then some i else none
  | k::ks => do
    let .node _ ids ← h[i]? | none
    let child ← ids[k]?
    follow? h child ks

def observe? (h : Heap) (root : Roots O Nat) (vs : List Tree) (o : O) (p : Path) := do
  if o ∉ root.live then none else do
    let i ← follow? h (root.target o) p
    vs[i]?

theorem follow_exact {h : Heap} {vs : List Tree} (layout : Layout h vs) {i : Nat} {t : Tree}
    (root : vs[i]? = some t) (p : Path) :
    (follow? h i p).bind (fun j => vs[j]?) = part? t p := by
  induction p generalizing i t with
  | nil =>
    have lt := (List.getElem?_eq_some_iff.mp root).choose
    simpa only [follow?,part?,layout.length_eq,lt,ite_true,Option.bind_some] using root
  | cons k ks ih =>
    have lt : i < h.length := layout.length_eq ▸ (List.getElem?_eq_some_iff.mp root).choose
    obtain ⟨v,hv,rv⟩ := layout.record (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (root.symm.trans hv)
    cases shape : h[i] with
    | leaf bs =>
      simp [shape,resolve] at rv
      subst t
      simp [follow?, List.getElem?_eq_getElem lt,shape,part?]
    | node tag ids =>
      cases gs : gather vs ids with
      | none => simp [shape,resolve,gs] at rv
      | some ts =>
        simp [shape,resolve,gs] at rv
        subst t
        have port := gather_port gs k
        cases get : ids[k]? with
        | none =>
          simp only [get,Option.bind_none] at port
          simp [follow?, List.getElem?_eq_getElem lt,shape,get,part?,port]
        | some j =>
          have childLt : k < ts.length := by
            rw [gather_length vs ts ids gs]; exact (List.getElem?_eq_some_iff.mp get).choose
          rw [List.getElem?_eq_getElem childLt,get] at port
          have child : vs[j]? = some ts[k] := port.symm
          simpa [follow?, List.getElem?_eq_getElem lt,shape,get,part?,List.getElem?_eq_getElem childLt]
            using ih child

def replaceRoot? (h : Heap) (roots : Roots O Nat) (o : O) (p : Path) (dst : Nat) : Option (Heap × Roots O Nat) :=
  if o ∉ roots.live then none else
    match copy? h (roots.target o) p dst with
    | none => none
    | some (h',i) => some (h', roots.retarget o i)

theorem edit_observation {h : Heap} {vs : List Tree} (layout : Layout h vs) (roots : Roots O Nat)
    {o : O} (live : o ∈ roots.live) {t u v : Tree} {dst : Nat}
    (entry : vs[roots.target o]? = some t) (replacement : vs[dst]? = some u) {p : Path}
    (legal : Edit t p u v) (valid : ∀ q ∈ roots.live, roots.target q < vs.length) :
    ∃ h' roots' vs', replaceRoot? h roots o p dst = some (h',roots') ∧ Layout h' vs' ∧
      ∀ q, roots'.read vs' q = if q = o then some v else roots.read vs q := by
  have sim := copy_exact layout entry replacement p
  rw [(replace_exact ..).2 legal] at sim
  cases run : copy? h (roots.target o) p dst with
  | none => simp [run] at sim
  | some pair =>
    rcases pair with ⟨heap,j⟩
    rw [run] at sim
    obtain ⟨_,vals,_,_,layout',arr⟩ := sim
    refine ⟨heap,{roots with target := Function.update roots.target o j},vs++vals,
      by simp [replaceRoot?,Roots.retarget,live,run],layout',?_⟩
    intro q
    by_cases same : q = o
    · subst q; simp [Roots.read,live,arr]
    · by_cases present : q ∈ roots.live
      · simp [Roots.read,same,present,Function.update_of_ne,
          List.getElem?_append_left (valid q present)]
      · simp [Roots.read,same,present]

/-- Queries made solely from the value of a part cannot distinguish physical
sharing. This quantifies over observers of that value, not address observers. -/
theorem value_queries {U : Type*} (ask : Option Tree → U) {h₁ h₂ : Heap} {v₁ v₂ : List Tree}
    (a : Layout h₁ v₁) (b : Layout h₂ v₂) (r₁ r₂ : Roots O Nat)
    (live : r₁.live = r₂.live) (total₁ : ∀ o ∈ r₁.live, r₁.target o < v₁.length)
    (total₂ : ∀ o ∈ r₂.live, r₂.target o < v₂.length)
    (same : ∀ o ∈ r₁.live, v₁[r₁.target o]? = v₂[r₂.target o]?) (o : O) (p : Path) :
    ask (observe? h₁ r₁ v₁ o p) = ask (observe? h₂ r₂ v₂ o p) := by
  apply congrArg ask
  by_cases mem : o ∈ r₁.live
  · have mem' := live ▸ mem
    have read := List.getElem?_eq_getElem (total₁ o mem)
    have read' := List.getElem?_eq_getElem (total₂ o mem')
    simp only [observe?,mem,mem',not_true_eq_false,ite_false,Option.bind_eq_bind]
    rw [follow_exact a read,follow_exact b read']
    have eq := same o mem
    rw [read,read',Option.some.injEq] at eq
    exact congrArg (part? · p) eq
  · have mem' : o ∉ r₂.live := live ▸ mem
    simp [observe?,mem,mem']

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
