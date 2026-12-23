module

public import Mettapedia.Machines.ImageAgreement

/-!
# One layer of a substitution image

The argument array is supplied outermost first. In a body, the innermost
argument replaces the first variable at or above the local cut. Crossing
that edge enters an argument with a lift and a fresh cut. In particular,
an argument that is itself a variable is never looked up a second time.

Fields carry independent binder counts. An annotation is visited at its
own depth even when the next field is a binding body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.Binders

variable {X H : Type}

inductive Action (X : Type) where
  | apply (values : List X)
  | lift (amount : Nat)

structure View (X : Type) where
  action : Action X
  cut : Nat
  term : X

def start (body : X) (args : Array X) : View X :=
  ⟨.apply args.toList.reverse,0,body⟩

/-- A constructor and its ordered fields, with the scope increment on
each edge. The label of the comparison includes those increments. -/
inductive Form (H X : Type) where
  | index (i : Nat)
  | op (h : H) (fields : List (Nat × X))

inductive Label (H : Type) where
  | index (i : Nat)
  | node (h : H) (binders : List Nat)
  deriving DecidableEq

def Form.outer : Form H X → Layer (Label H) X
  | .index i => ⟨.index i,[]⟩
  | .op h fields => ⟨.node h (fields.map Prod.fst),fields.map Prod.snd⟩

theorem Form.outer_injective : Function.Injective (Form.outer (H := H) (X := X)) := by
  intro u v eq
  cases u <;> cases v <;> simp only [outer,Layer.mk.injEq,Label.index.injEq,Label.node.injEq] at eq
  · rw [eq.1]
  · cases eq.1
  · cases eq.1
  · obtain ⟨⟨rfl,same⟩,children⟩ := eq
    congr 1
    have together (xs : List (Nat × X)) : (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
      induction xs <;> simp_all only [List.map_nil,List.zip_nil_left,List.map_cons,List.zip_cons_cons]
    exact (together _).symm.trans (by rw [same,children,together])

def descend (how : Action X) (cut : Nat) (h : H) (fields : List (Nat × X)) :
    Layer (Label H) (View X) :=
  ⟨.node h (fields.map Prod.fst),fields.map fun (n,t) => ⟨how,cut+n,t⟩⟩

def shifted (amount cut : Nat) : Form H X → Layer (Label H) (View X)
  | .index i => ⟨.index (if i < cut then i else i+amount),[]⟩
  | .op h fields => descend (.lift amount) cut h fields

def expose (look : X → Form H X) : View X → Layer (Label H) (View X)
  | ⟨.lift n,cut,x⟩ => shifted n cut (look x)
  | ⟨.apply args,cut,x⟩ =>
    match look x with
    | .index i =>
      if i < cut then ⟨.index i,[]⟩ else
      match args[i-cut]? with
      | some a => shifted cut 0 (look a)
      | none => ⟨.index (i-args.length),[]⟩
    | .op h fields => descend (.apply args) cut h fields

/-- A shared code object is reusable when both actions fix it. -/
def shared (same : X → X → Bool) (fixed : View X → Bool) (x y : View X) :=
  same x.term y.term && fixed x && fixed y

theorem shared_sound {same : X → X → Bool} {fixed : View X → Bool}
    (read : View X → X) (rigid : ∀ a b, same a b = true → a = b)
    (preserves : ∀ x, fixed x = true → read x = x.term)
    (x y : View X) (ok : shared same fixed x y = true) : read x = read y := by
  obtain ⟨⟨hit,left⟩,right⟩ := by simpa only [shared,Bool.and_eq_true] using ok
  rw [preserves _ left,preserves _ right,rigid _ _ hit]

def sameLabel (same : H → H → Bool) : Label H → Label H → Bool
  | .index i,.index j => i == j
  | .node c xs,.node d ys => same c d && xs == ys
  | _,_ => false

theorem label_iff {same : H → H → Bool} (eq : ∀ a b, same a b = true ↔ a = b) (u v : Label H) :
    sameLabel same u v = true ↔ u = v := by
  cases u <;> cases v <;> simp [sameLabel,eq]

structure Presentation (X H : Type) where
  look : X → Form H X
  distinct : Function.Injective look
  read : View X → X
  reveals : ∀ v, (expose look v).read read = (look (read v)).outer
  nodes : X → Nat
  size : ∀ x, ((look x).outer.children.map nodes).sum < nodes x
  same : H → H → Bool
  equal : ∀ a b, same a b = true ↔ a = b
  fixed : View X → Bool
  remains : ∀ x, fixed x = true → read x = x.term

/-- Handle equality can be incomplete. It only licenses skipping a walk. -/
def Presentation.machine (P : Presentation X H) (same : X → X → Bool)
    (rigid : ∀ x y, same x y = true → x = y) : Machine X (View X) (Label H) where
  split x := (P.look x).outer
  recover := Form.outer_injective.comp P.distinct
  nodes := P.nodes
  size := P.size
  read := P.read
  expose := expose P.look
  reveals := P.reveals
  compare := sameLabel P.same
  labels := label_iff P.equal
  shared := shared same P.fixed
  shortcut := shared_sound P.read rigid P.remains

end Mettapedia.Machines.ImageAgreement.Binders
