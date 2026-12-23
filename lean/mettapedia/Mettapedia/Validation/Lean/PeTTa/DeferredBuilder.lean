module

public import Mettapedia.Validation.Lean.PeTTa.DeferredOpening

/-!
# PeTTa image builders

A child builder is a function of its eventual lexical frame.
A binding branch extends the frame only for its body. The argument
of an application is a sibling. This distinction includes Typed and Let.
The regular tree is produced at the boundary that demands it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed
open Mettapedia.Machines.Delayed.BindingTrees.Abstraction (Frame)
open Abstraction (Slot)


abbrev Build := Frame Key → Tree

def resolve (F : Frame Key) (d n ty : Nat) : Tree :=
  match F.place (n,ty) with
  | none => .leaf (.localAt n ty)
  | some i => .leaf (.bound (d+i))

def delay (d : Nat) : Tree → Build
  | .leaf (.localAt n ty) => fun F => resolve F d n ty
  | .leaf l => fun _ => .leaf l
  | .fork k a b => fun F => .fork k (delay d a F) (delay (d+k.under) b F)

def pair (k : Branch) (a b : Build) : Build := fun F => .fork k (a F) (b F)

def abstract (k : Branch) (v : Slot) (a b : Build) : Build :=
  fun F => .fork k (a F) (b (F.push (key v)))

def atSlots (b : Build) (xs : List Slot) := b (Frame.empty.enter (xs.map key))

structure Represents (b : Build) (x : Tree) : Prop where
  closed : x.extent ≤ 0
  read : BindingTrees.Abstraction.Builder.Realizes (fun F => encode (b F)) (encode x)

variable {a b : Build} {k : Branch} {x y : Tree} {d : Nat} {xs : List Slot}
  {F G : Frame Key} {ks ls : List Key}

theorem close_branch (ks : List Key) (d : Nat) (k : Branch) (x y : E) :
    BindingTrees.Abstraction.close ks d (branch k x y) =
      branch k (BindingTrees.Abstraction.close ks d x)
        (BindingTrees.Abstraction.close ks (d+k.under) y) := rfl

theorem delay_eq (small : x.extent ≤ d) (frame : F.Represents ks) :
    encode (delay d x F) = BindingTrees.Abstraction.close ks d (encode x) := by
  induction x generalizing d with
  | leaf l =>
    cases l with
    | bound i =>
      have lt : i < d := small
      simp [delay,encode,atom,BindingTrees.Abstraction.close,lt]
    | localAt n ty =>
      simp only [delay,resolve,frame.locate,encode,atom,BindingTrees.Abstraction.free,
        BindingTrees.Abstraction.close,BindingTrees.Abstraction.resolve]
      cases BindingTrees.Abstraction.find (n,ty) ks <;> rfl
    | _ => rfl
  | fork k a b l r =>
    rw [Tree.extent,max_le_iff] at small
    rw [delay,encode,l small.1,r (Nat.sub_le_iff_le_add.mp small.2),encode,close_branch]

theorem delay_ok (small : x.extent ≤ 0) : Represents (delay 0 x) x :=
  ⟨small,fun _ _ h => delay_eq small h⟩

theorem pair_ok (plain : k.under = 0) (l : Represents a x) (r : Represents b y) :
    Represents (pair k a b) (.fork k x y) := by
  constructor
  · rw [Tree.extent,plain,Nat.sub_zero]
    exact max_le l.closed r.closed
  · intro F ks frame
    change encode (.fork k (a F) (b F)) = _
    rw [encode,encode,close_branch,plain]
    exact congrArg₂ (branch k) (l.read frame) (r.read frame)

theorem abstract_ok (binding : k.under = 1) (v : Slot)
    (l : Represents a x) (r : Represents b y) :
    Represents (abstract k v a b) (.fork k x (y.close v.level v.ty 0)) := by
  constructor
  · rw [Tree.extent,binding,max_le_iff,Nat.sub_le_iff_le_add]
    exact ⟨l.closed,extent_close r.closed _ _⟩
  · intro F ks frame
    change encode (.fork k (a F) (b (F.push (key v)))) = _
    rw [encode,encode,close_branch,binding,close_one r.closed]
    exact congrArg₂ (branch k) (l.read frame)
      ((r.read (frame.push (key v))).trans (BindingTrees.Abstraction.fuse [key v] ks 0 _))

theorem Represents.force (good : Represents b x) : b Frame.empty = x :=
  injective good.read.read

theorem Represents.immediate (good : Represents b x) (xs : List Slot) :
    atSlots b xs = Abstraction.close xs 0 x :=
  injective ((good.read (Frame.from_names _)).trans (close good.closed xs).symm)

theorem Represents.table (good : Represents b x) {first : Nat} {types : Array Nat}
    (names : xs.map key = BindingTrees.Abstraction.Table.keys first types) :
    b (BindingTrees.Abstraction.Table.frame first types) = Abstraction.close xs 0 x := by
  apply injective
  rw [close good.closed,names]
  exact BindingTrees.Abstraction.Table.render first types good.read

theorem Represents.reuse (good : Represents b x) (left : F.Represents ks)
    (right : G.Represents ls) :
    b F = b G ↔
      ∀ k, BindingTrees.Abstraction.mentions k (encode x) → F.place k = G.place k := by
  rw [← injective.eq_iff]
  have ok := good.read.reuse left right
  simpa only [(scope _ _).mpr good.closed,or_true,true_and] using ok

theorem Represents.opened (good : Represents b x) {ys : List Tree} {m : Nat}
    (high : ∀ v ∈ xs, m ≤ v.level) (length : ys.length = xs.length) :
    (atSlots b xs).opened ys 0 = some (x.put m (xs.map Slot.tree) ys) := by
  rw [good.immediate]
  exact Abstraction.close_open high length good.closed

end Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

