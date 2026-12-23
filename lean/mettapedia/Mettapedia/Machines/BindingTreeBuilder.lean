module

public import Mettapedia.Machines.BindingTreeOpening

/-!
# Deferred abstraction by levels

A builder takes its lexical frame when demanded. Attaching a field
adds a frame extension to that demand. The saved value can be shared
across parents with distinct lexical frames.

A frame stores the innermost introduction level for each key. Pushing
a key writes one level. Reading a symbol converts that level to an
index in the current frame. The representation theorem also applies
to a field that introduces several binders at once.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

variable {H K : Type} [DecidableEq K]

structure Frame (K : Type) where
  depth : Nat
  level : K → Option Nat

namespace Frame

def empty : Frame K := ⟨0,fun _ => none⟩

def push (F : Frame K) (key : K) : Frame K :=
  ⟨F.depth+1, fun k => if k = key then some F.depth else F.level k⟩

def enter (F : Frame K) (keys : List K) : Frame K :=
  keys.foldr (fun k frame => frame.push k) F

def place (F : Frame K) (key : K) :=
  (F.level key).map (fun n => F.depth-1-n)

structure Represents (F : Frame K) (xs : List K) : Prop where
  length : F.depth = xs.length
  bound : ∀ k i, F.level k = some i → i < F.depth
  locate : ∀ k, F.place k = find k xs

variable {F : Frame K} {xs : List K}

theorem represents_empty : Represents (empty : Frame K) [] := by
  constructor
  · rfl
  · intro _ _ hit; contradiction
  · intro k; rfl

theorem Represents.push (rep : Represents F xs) (key : K) :
    Represents (F.push key) (key::xs) := by
  constructor
  · simp [Frame.push,rep.length]
  · intro k i hit
    dsimp [Frame.push] at hit ⊢
    split at hit
    · cases hit; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (rep.bound k i hit)
  · intro k
    rw [find,← rep.locate k]
    by_cases same : k = key
    · simp [place,Frame.push,same]
    · cases hit : F.level k with
      | none => simp [place,Frame.push,same,hit]
      | some i =>
        have below := rep.bound _ _ hit
        simp [place,Frame.push,same,hit]
        omega

theorem Represents.enter (rep : Represents F xs) (keys : List K) :
    Represents (F.enter keys) (keys ++ xs) := by
  induction keys with
  | nil => exact rep
  | cons key more ih => exact ih.push key

theorem from_names (keys : List K) : Represents (empty.enter keys) keys := by
  simpa using represents_empty.enter keys

end Frame

abbrev Builder (H K : Type) := Frame K → Syntax H K
abbrev FieldBuilder (H K : Type) := Frame K → Children H K

namespace Builder

def ambient (i : Nat) : Builder H K := fun F => .idx (i + F.depth)

def named (key : K) : Builder H K := fun F =>
  match F.place key with
  | none => free key
  | some i => .idx i

def node (h : H) (fs : FieldBuilder H K) : Builder H K :=
  fun F => .node (.inl h) (fs F)

def nil : FieldBuilder H K := fun _ => .nil

def cons (keys : List K) (body : Builder H K) (rest : FieldBuilder H K) : FieldBuilder H K :=
  fun F => .cons keys.length (body (F.enter keys)) (rest F)

def Realizes (p : Builder H K) (e : Syntax H K) : Prop :=
  ∀ ⦃F : Frame K⦄ ⦃xs : List K⦄, F.Represents xs → p F = close xs 0 e

def RealizesFields (p : FieldBuilder H K) (fs : Children H K) : Prop :=
  ∀ ⦃F : Frame K⦄ ⦃xs : List K⦄, F.Represents xs → p F = closeFields xs 0 fs

theorem ambient_ok (i : Nat) : Realizes (ambient (H := H) (K := K) i) (.idx i) := by
  intro F xs rep
  simp [ambient,rep.length,close]

theorem named_ok (key : K) : Realizes (named (H := H) key) (free key) := by
  intro F xs rep
  rw [named,rep.locate,free,close,resolve]
  cases find key xs <;> simp [free]

theorem nil_ok : RealizesFields (nil (H := H) (K := K)) .nil := by
  intro F xs rep; rfl

variable {p : Builder H K} {q : FieldBuilder H K} {e : Syntax H K} {fs : Children H K}

theorem node_ok (op : H) (fields : RealizesFields q fs) :
    Realizes (node op q) (.node (.inl op) fs) := by
  intro F xs rep
  rw [node,fields rep,close]

theorem cons_ok (keys : List K) (body : Realizes p e) (rest : RealizesFields q fs) :
    RealizesFields (cons keys p q) (.cons keys.length (close keys 0 e) fs) := by
  intro F xs rep
  rw [cons,body (rep.enter keys),rest rep,closeFields,fuse]

theorem Realizes.read (h : Realizes p e) : p .empty = e := by
  rw [h Frame.represents_empty,close_empty]

theorem Realizes.opened (h : Realizes p e) {xs : List K} {ρ : List (Syntax H K)}
    (arity : ρ.length = xs.length) :
    fill ρ 0 (p (Frame.empty.enter xs)) = replaceNames (lookup xs ρ) 0 e := by
  rw [h (Frame.from_names xs),open_close arity]

end Builder

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction

