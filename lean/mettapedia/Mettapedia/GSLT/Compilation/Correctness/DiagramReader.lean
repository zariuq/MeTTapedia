module

public import Mettapedia.GSLT.Compilation.Correctness.NamedDiagram
public import Mettapedia.Computability.DependentEnumeration

/-!
# Reading every vertex and every generator of a written diagram

An object reader can propose many readings of one file. Once the
objects have been chosen, the arrows must connect those very objects.
Each declaration has its own independent choice. Every simultaneous
reading occurs, including different choices at repeated source texts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.Computability.PrefixEnumeration (Enumeration)

universe u

variable {E T : Type} {C : Type u} [Category.{0} C]

abbrev ArrowEquality.Arrow (test : ArrowEquality C) (X Y : C) := Σ f : X ⟶ Y, test.Support f

structure DiagramReader (T E : Type) {C : Type u} [Category.{0} C] (test : ArrowEquality C) where
  vertex : T → Nat → Option C
  edge : (X Y : C) → E → Nat → Option (test.Arrow X Y)

/-- Retain each decoded value. Later path comparisons and observations
can then project from the same vector of chosen declarations. -/
def assemble : ∀ {m : Nat} {B : Fin m → Type u}, (∀ i, Option (B i)) →
    Option (∀ i, B i)
  | 0,_,_ => some (fun i => Fin.elim0 i)
  | n+1,B,p => do
    let x ← p 0
    let xs ← assemble (B := fun i : Fin n => B i.succ) (fun i => p i.succ)
    return fun i => Fin.cases (motive := B) x xs i

theorem assemble_iff {m : Nat} {B : Fin m → Type u} (p : ∀ i, Option (B i)) (x : ∀ i, B i) :
    assemble p = some x ↔ ∀ i, p i = some (x i) := by
  induction m with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i,fun _ => congrArg some (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    let rest := fun i : Fin n => p i.succ
    unfold assemble
    constructor
    · intro yes
      obtain ⟨a,atHead,h⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨xs,atTail,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      intro i
      cases i using Fin.cases with
      | zero => exact atHead
      | succ i => exact (ih rest xs).mp atTail i
    · intro all
      have tail := (ih rest (fun i => x i.succ)).mpr (fun i => all i.succ)
      refine Option.bind_eq_some_iff.mpr ⟨_,all 0,Option.bind_eq_some_iff.mpr ⟨_,tail,?_⟩⟩
      exact congrArg some (funext fun i => by cases i using Fin.cases <;> rfl)

namespace Scheme

variable {n : Nat} (D : Scheme n E) (test : ArrowEquality C)

abbrev Objects (n : Nat) (C : Type u) := Fin (n+1) → C

abbrev Arrows (X : Objects n C) :=
  ∀ i : Fin D.arrows.length,
    test.Arrow (X (D.arrows.get i).source) (X (D.arrows.get i).target)

structure Reading where
  objects : Objects n C
  arrows : D.Arrows test objects

variable {D test}

namespace Reading

variable (R : D.Reading test)

def arrowAt (index : Nat) (e : Generator (Fin (n+1)) E) (h : D.arrows[index]? = some e) :
    test.Arrow (R.objects e.source) (R.objects e.target) := by
  have inside := List.getElem?_eq_some_iff.mp h
  have k := inside.choose
  have eq := Option.some.inj ((List.getElem?_eq_getElem k).symm.trans h)
  rw [← eq]
  exact R.arrows ⟨index,k⟩

def atLink {i j} (x : D.graph.Link i j) : test.Arrow (R.objects i.name) (R.objects j.name) :=
  R.arrowAt x.site ⟨_,_,x.payload⟩ x.declared

def interpreted : D.graph.Reading test where
  object := R.objects
  arrow e := (R.atLink e).1
  support e := (R.atLink e).2

def site (i : Fin D.arrows.length) :
    D.graph.Link ⟨(D.arrows.get i).source⟩ ⟨(D.arrows.get i).target⟩ :=
  ⟨i.val,(D.arrows.get i).label,List.getElem?_eq_getElem i.isLt⟩

theorem at_site (i : Fin D.arrows.length) :
    R.atLink (site (D := D) i) = R.arrows i := rfl

end Reading

variable (D)

abbrev Choices := (Fin (n+1) → Nat) × (Fin D.arrows.length → Nat)

def indices : Enumeration D.Choices :=
  (Enumeration.finite (B := fun _ : Fin (n+1) => Nat) (fun _ => .encodable Nat)).product
    (Enumeration.finite (B := fun _ : Fin D.arrows.length => Nat) (fun _ => .encodable Nat))

variable (read : DiagramReader T E test) (files : Fin (n+1) → T)

def labels (x : Fin (n+1) → Nat) : Option (Objects n C) :=
  assemble fun i => read.vertex (files i) (x i)

def connections (X : Objects n C) (y : Fin D.arrows.length → Nat) : Option (D.Arrows test X) :=
  assemble fun i => read.edge (X (D.arrows.get i).source) (X (D.arrows.get i).target)
    (D.arrows.get i).label (y i)

def interpret (w : D.Choices) : Option (D.Reading test) :=
  (labels read files w.1).bind fun x =>
    (D.connections read x w.2).map fun y => ⟨x,y⟩

theorem interpret_iff (w : D.Choices) (q : D.Reading test) :
    D.interpret read files w = some q ↔
      (∀ i, read.vertex (files i) (w.1 i) = some (q.objects i)) ∧
      (∀ i, read.edge (q.objects (D.arrows.get i).source) (q.objects (D.arrows.get i).target)
        (D.arrows.get i).label (w.2 i) = some (q.arrows i)) := by
  obtain ⟨X,Y⟩ := q
  rw [show (∀ i, read.vertex (files i) (w.1 i) = some (X i)) ↔ labels read files w.1 = some X
    from (assemble_iff ..).symm]
  rw [show (∀ i, read.edge (X (D.arrows.get i).source) (X (D.arrows.get i).target)
    (D.arrows.get i).label (w.2 i) = some (Y i)) ↔ D.connections read X w.2 = some Y
    from (assemble_iff ..).symm]
  unfold interpret
  constructor
  · intro yes
    obtain ⟨a,ok,h⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨b,seen,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ⟨ok,seen⟩
  · rintro ⟨ok,seen⟩
    simp [ok,seen]

def spells (q : D.Reading test) :=
  (∀ i, ∃ d, read.vertex (files i) d = some (q.objects i)) ∧
  (∀ i, ∃ d, read.edge (q.objects (D.arrows.get i).source) (q.objects (D.arrows.get i).target)
    (D.arrows.get i).label d = some (q.arrows i))

theorem interprets_iff (q : D.Reading test) :
    (∃ i, (D.indices.atRank i).bind (D.interpret read files) = some q) ↔
      D.spells read files q := by
  constructor
  · rintro ⟨i,ok⟩
    obtain ⟨w,_,seen⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,b⟩ := (D.interpret_iff read files w q).mp seen
    exact ⟨fun i => ⟨_,a i⟩,fun i => ⟨_,b i⟩⟩
  · rintro ⟨objs,arrs⟩
    choose x hx using objs
    choose y hy using arrs
    obtain ⟨i,found⟩ := D.indices.reaches (x,y)
    exact ⟨i,by rw [found];exact (D.interpret_iff read files (x,y) q).mpr ⟨hx,hy⟩⟩

#print axioms Reading.at_site
#print axioms interprets_iff

end Scheme
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
