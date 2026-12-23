module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Search
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.WorldStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Weights
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Safety

/-!
# An execution of binding programs can itself be the received world

The raw inductive derivation ranges over the types of its intermediate
values. In a particular body these types are already known. Keeping its
typed transcript allows the private and outer frames to live in the same
universe. A site description names a closure rather than its answers.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Nesting

open Bindings.Search
open Interface (Frames Execution)
open Worlds.Packages
open Mettapedia.Logic.ModalQuantaleSemantics
open Mettapedia.Algebra.QuantaleWeakness

section Coding

variable {Op : Type → Type → Type 1} {I : Meaning Op}
  {Γ R : Type} {p : Body Op Γ R} {g : Γ} {z : R}

/-- The dependent pair packages every intermediate answer without
repeating the term syntax. -/
def encode : {G : Type} → {b : Body Op G R} → {x : G} → {y : R} →
    Derivation I b x y → {t : Trace b // Valid I b x t ∧ Last b t = y}
  | _, _, _, _, .ret e x => ⟨e.get x,rfl,rfl⟩
  | _, _, _, _, .bind h d =>
    let t := encode d
    ⟨⟨_,t.val⟩,⟨h,t.property.1⟩,t.property.2⟩
  | _, _, _, _, .left h d =>
    let t := encode d
    ⟨Sum.inl (_,t.val),⟨h,t.property.1⟩,t.property.2⟩
  | _, _, _, _, .right h d =>
    let t := encode d
    ⟨Sum.inr (_,t.val),⟨h,t.property.1⟩,t.property.2⟩

def restore (I : Meaning Op) : {G : Type} → (b : Body Op G R) → (x : G) →
    (t : Trace b) → Valid I b x t → Derivation I b x (Last b t)
  | _, .ret e, x, t, h => by
    obtain rfl : e.get x = t := h
    exact .ret _ _
  | _, .bind op e rest, x, t, h => .bind h.1 (restore I rest (x,t.1) t.2 h.2)
  | _, .branch e l r, x, t, h => by
    change (_ × Trace l) ⊕ (_ × Trace r) at t
    rcases t with ⟨a,t⟩ | ⟨b,t⟩
    · change e.get x = .inl a ∧ Valid I l (x,a) t at h
      exact .left h.1 (restore I l (x,a) t h.2)
    · change e.get x = .inr b ∧ Valid I r (x,b) t at h
      exact .right h.1 (restore I r (x,b) t h.2)

def unpack (t : {t : Trace p // Valid I p g t ∧ Last p t = z}) : Derivation I p g z :=
  t.property.2 ▸ restore I p g t.val t.property.1

theorem unpack_bind {G U V : Type} {a : G} {b : V}
    {op : Op U V} {x : Expr G U} {rest : Body Op (G × V) R}
    (h : I op (x.get a) b)
    (tail : {t : Trace rest // Valid I rest (a,b) t ∧ Last rest t = z}) :
    unpack (I := I) (p := .bind op x rest) (g := a) (z := z)
      ⟨⟨b,tail.1⟩,⟨h,tail.2.1⟩,tail.2.2⟩ = Derivation.bind h (unpack tail) := by
  obtain ⟨t,ok,rfl⟩ := tail
  rfl

theorem unpack_left {G U V : Type} {a : G} {b : U}
    {e : Expr G (U ⊕ V)} {l : Body Op (G × U) R} {r : Body Op (G × V) R}
    (h : e.get a = .inl b) (tail : {t : Trace l // Valid I l (a,b) t ∧ Last l t = z}) :
    unpack (I := I) (p := .branch e l r) (g := a) (z := z)
      ⟨Sum.inl (b,tail.1),⟨h,tail.2.1⟩,tail.2.2⟩ = Derivation.left h (unpack tail) := by
  obtain ⟨t,ok,rfl⟩ := tail
  rfl

theorem unpack_right {G U V : Type} {a : G} {b : V}
    {e : Expr G (U ⊕ V)} {l : Body Op (G × U) R} {r : Body Op (G × V) R}
    (h : e.get a = .inr b) (tail : {t : Trace r // Valid I r (a,b) t ∧ Last r t = z}) :
    unpack (I := I) (p := .branch e l r) (g := a) (z := z)
      ⟨Sum.inr (b,tail.1),⟨h,tail.2.1⟩,tail.2.2⟩ = Derivation.right h (unpack tail) := by
  obtain ⟨t,ok,rfl⟩ := tail
  rfl

theorem recover (d : Derivation I p g z) : unpack (encode d) = d := by
  induction d with
  | ret e x => rfl
  | bind h d ih =>
    exact (unpack_bind h (encode d)).trans (congrArg (Derivation.bind h) ih)
  | left h d ih =>
    exact (unpack_left h (encode d)).trans (congrArg (Derivation.left h) ih)
  | right h d ih =>
    exact (unpack_right h (encode d)).trans (congrArg (Derivation.right h) ih)

theorem preserve (t : Trace p) (ok : Valid I p g t) :
    (encode (restore I p g t ok)).val = t := by
  induction p with
  | ret e =>
    obtain rfl : e.get g = t := ok
    rfl
  | bind op e rest ih =>
    exact congrArg (fun r : Trace rest => (⟨t.1,r⟩ : Trace (.bind op e rest)))
      (ih t.2 ok.2)
  | branch e l r il ir =>
    change (_ × Trace l) ⊕ (_ × Trace r) at t
    rcases t with ⟨a,t⟩ | ⟨b,t⟩
    · change e.get g = .inl a ∧ Valid I l (g,a) t at ok
      exact congrArg (fun u : Trace l => (Sum.inl (a,u) : Trace (.branch e l r))) (il t ok.2)
    · change e.get g = .inr b ∧ Valid I r (g,b) t at ok
      exact congrArg (fun u : Trace r => (Sum.inr (b,u) : Trace (.branch e l r))) (ir t ok.2)

end Coding

variable {Obj O Q A : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Ops : Obj → Type → Type → Type 1} [DecidableEq O] (X : Frames Tm Hom)
  (L : Language Ops Tm Hom O Q A)

structure Sites (L : Language Ops Tm Hom O Q A) where
  Key : Snapshot Tm O Q → Type
  choose : (s : Snapshot Tm O Q) → Key s ≃ L.Site s

variable (sites : Sites L)

structure Event (s : Snapshot Tm O Q) where
  key : sites.Key s
  input : A
  record : Trace (L.lookup s (sites.choose s key)).code
  proof : Valid (L.meaning s) (L.lookup s (sites.choose s key)).code
    ((L.lookup s (sites.choose s key)).capture,input) record

def event {s : Snapshot Tm O Q} (e : Event L sites s) : Occurrence L s :=
  ⟨sites.choose s e.key,e.input,_,restore _ _ _ e.record e.proof⟩

def inside : Execution X O (Snapshot Tm O Q) (Event L sites) where
  frame x := x.frame
  knowledge x := x.erase.knowledge
  present x := x.present
  select e := (event L sites e).change.selection
  allows {x} e := (event L sites e).change.Legal x
  enabled _ h := Change.resources _ h
  result {x} e _ := publish X x (event L sites e).change
  effect _ _ := rfl
  along e _ := (event L sites e).change.along

theorem exact_moves (s t : Snapshot Tm O Q) :
    (inside X L sites).Moves s t ↔ (L.execution X).Moves s t := by
  constructor
  · rintro ⟨e,h,rfl⟩
    exact ⟨event L sites e,h,rfl⟩
  · intro step
    obtain ⟨i,a,p,y,ok,rfl⟩ := (moves ..).mp step
    obtain ⟨k,rfl⟩ := (sites.choose s).surjective i
    obtain ⟨r,h,rfl⟩ := (yields_iff ..).mp y
    exact ⟨⟨k,a,r,h⟩,ok,rfl⟩

variable {V : Type} [CompleteLattice V] [CommSemigroup V] [IsCommQuantale V]

/-- A closed graded formula over the transition system generated by
the private program serves as a permission to install its result. -/
def asks (grade : Q → V) (q : Mettapedia.Logic.ModalMuCalculus.Formula Unit 0) (θ : V) :
    Policy X (inside X L sites) := fun _ _ y _ =>
      PLift (θ ≤ qSatisfies (Weights.graph X L grade) QEnv.empty q y)

omit [IsCommQuantale V] in
theorem carries (grade : Q → V) (q : Mettapedia.Logic.ModalMuCalculus.Formula Unit 0)
    (θ : V) (x y : Snapshot Tm O Q) (proof : Relation.ReflTransGen (L.execution X).Moves x y) :
    (∃ h : Trial (inside X L sites) (asks X L sites grade q θ),
      h.before = x ∧ h.after = y ∧ h.mode = .move) ↔
      θ ≤ qSatisfies (Weights.graph X L grade) QEnv.empty q y := by
  constructor
  · rintro ⟨p,_,rfl,_⟩
    exact p.permitted.down
  · intro yes
    have path : Nonempty ((inside X L sites).Path x y) := by
      rw [Execution.path_iff,show (inside X L sites).Moves = (L.execution X).Moves from
        funext fun a => funext fun b => propext (exact_moves X L sites a b)]
      exact proof
    obtain ⟨p⟩ := path
    exact ⟨⟨.move,x,y,p,⟨yes⟩⟩,rfl,rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Nesting
