module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceInterchange
/-! # A declaration-driven strategy at the actual firing boundary
Reading a declaration is part of the strategy, not an unconditional toll on
storage. The read list contains both successful and currently missing
lookups at known addresses. A change to a declaration may alter permission
even when every candidate redex is byte-for-byte unchanged. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveFiringPolicy
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication Interchange
variable {O : Type} [DecidableEq O]

structure Strategy (O : Type) where
  consult : List (Address O)
  descend : List (Option Tree) → Policy
  contracts : List (Option Tree) → Tree → Bool

def inputs (policy : Strategy O) (s : Store O) := policy.consult.map s.read
def mode (policy : Strategy O) (s : Store O) := policy.descend (inputs policy s)
def authorized (policy : Strategy O) (s : Store O) (dst : Address O) :=
  if dst.1 ∈ s.live then (probe (mode policy s) (s.label dst.1) dst.2).any (policy.contracts (inputs policy s))
  else false

def readyValue? (policy : Strategy O) (store : Store O) (at_ : Address O) : Option Tree :=
  let decls := inputs policy store
  if at_.1 ∈ store.live then
    (probe (policy.descend decls) (store.label at_.1) at_.2).filter (policy.contracts decls)
  else none

private theorem physical (m : Policy) (t : Tree) (p : Path) (v : Tree)
    (hit : probe m t p = some v) : part? t p = some v := by
  induction p generalizing t with
  | nil => exact hit
  | cons i p ih =>
    cases t with
    | leaf => cases hit
    | node tag xs =>
      cases perm : m tag xs i <;> cases child : xs[i]? <;> simp [probe,perm,child] at hit
      simpa [part?,child] using ih _ hit

theorem ready_value_iff (policy : Strategy O) (store : Store O) (at_ : Address O) (value : Tree) :
    readyValue? policy store at_ = some value ↔
      authorized policy store at_ = true ∧ store.read at_ = some value := by
  by_cases live : at_.1 ∈ store.live
  · cases h : probe (policy.descend (inputs policy store)) (store.label at_.1) at_.2 with
    | none => simp [readyValue?,authorized,mode,live,h]
    | some tree =>
      have phys := physical _ _ _ _ h
      cases active : policy.contracts (inputs policy store) tree <;>
        simp [readyValue?,authorized,mode,Store.read,live,h,active,phys] <;> grind
  · simp [readyValue?,authorized,live]

theorem input_stable {s t : Store O} {can es} (policy : Strategy O) (batch : Batch can s es t)
    (apart : ∀ a ∈ policy.consult, ∀ e ∈ es, separated e.address a = true) :
    inputs policy t = inputs policy s := by
  apply List.map_congr_left; exact fun a h => read_batch batch a (apart a h)

/-- The entire selected host is a sound coarse dependency for a policy that
may inspect siblings. A client with a finer proven footprint can do less. -/
theorem authorization_stable {s t : Store O} {can es} (policy : Strategy O) (dst : Address O)
    (batch : Batch can s es t) (apart : ∀ a ∈ (dst.1,[]) :: policy.consult, ∀ e ∈ es, separated e.address a = true) :
    authorized policy t dst = authorized policy s dst := by
  have cfg := input_stable policy batch (fun a h => apart a (.tail _ h))
  have host := read_batch batch (dst.1,[]) (apart _ (.head _))
  unfold authorized mode; rw [cfg]
  by_cases a : dst.1 ∈ s.live <;> by_cases b : dst.1 ∈ t.live <;>
    simp [Store.read,part?,a,b] at host ⊢
  rw [host]

variable {Obj : Type} {H : Obj → Obj → Type} (X : Interface.Frames (@Values Obj) H) {a : Obj} {ds : Rules Obj}

/-- A proposal must name an actual selected input. Readiness is evaluated
on the entry state of the commit, not assumed from the time of selection. -/
def Commit (policy : Strategy O) (dst : Address O) (k : EquationStore Tree)
    (s out : Store O) (p : Prepared X ds O a) (can : Write O → Bool) :=
  Slot.site dst ∈ p.event.selection.taken ++ p.event.selection.read ∧
  authorized policy s dst = true ∧ Ready X (mode policy s) k s p ∧ Batch can s p.edits out

theorem exact_at_commit (policy : Strategy O) (dst : Address O) (k : EquationStore Tree)
    (s out : Store O) (p : Prepared X ds O a) (can : Write O → Bool) (go : Commit X policy dst k s out p can) :
    Fires (E := Extensions.identity.{0,0,0,0} X) (.parts (mode policy s) ds) X (state a k s)
      (state a (k ++ contribution X (mode policy s) s p.event) out) can :=
  fires_of_ready X _ _ _ _ _ _ go.2.2.1 go.2.2.2

def on_ : Tree := .leaf [true]
def off_ : Tree := .leaf [false]
def sample : Strategy Nat :=
  ⟨[(1,[])],fun opts => match opts with
    | [some (.leaf [true])] => anywhere | _ => top,
    fun opts t => match opts,t with
    | [some (.leaf [true])], .leaf _ => true | _,_ => false⟩
def first : Store Nat := ⟨{0,1},fun i => if i=1 then on_ else .node [] [off_]⟩
def second : Store Nat := {first with label := Function.update first.label 1 off_}

theorem changed_permission :
    apply? first (.put (1,[]) off_) = some second ∧ first.read (0,[0]) = second.read (0,[0]) ∧
    authorized sample first (0,[0]) = true ∧ authorized sample second (0,[0]) = false ∧
    (probe (mode sample first) (first.label 0) []).isSome ∧ authorized sample first (0,[]) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveFiringPolicy
