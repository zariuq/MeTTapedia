module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyBundles

/-!
# Indexed polynomial semantics for positive fields under binders

A payload retains all information except the recursive children.
The first component of a dependent pair can determine the second
through this payload, including the index of a later recursive child.
There is no assumption that the domain of requests is finite.

The payload, positions and their next indices are the three ingredients
of an indexed container (Morris and Altenkirch, Indexed Containers).
The plan parameter fixes the paths read from the declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths.Field

open Mettapedia.TypeTheory

universe u v w z

inductive Description (I : Type u) : Shape → Type u → Type (u+1) where
  | data (A : Type u) : Description I .data A
  | child (i : I) : Description I .child PUnit
  | each {q : Shape} {A : Type u} {B : A → Type u}
      (body : ∀ a, Description I q (B a)) : Description I (.each q) ((a : A) → B a)
  | split {q r : Shape} {A : Type u} {B : A → Type u}
      (left : Description I q A) (right : ∀ a, Description I r (B a)) :
      Description I (.split q r) (Sigma B)

variable {I A : Type u} {q : Shape}

/-- The payload may affect later domains. Recursive values do not. -/
def layout : {p : Shape} → {D : Type u} → Description I p D → D → Layout.{u} p
  | _,_,.data _,_ => .data
  | _,_,.child _,_ => .child
  | _,_,.each f,d => .each _ fun a => layout (f a) (d a)
  | _,_,.split l r,d => .split (layout l d.1) (layout (r d.1) d.2)

def next : {p : Shape} → {D : Type u} → (c : Description I p D) →
    (d : D) → (layout c d).Pos → I
  | _,_,.data _,_ => PEmpty.elim
  | _,_,.child i,_ => fun _ => i
  | _,_,.each f,d => fun ⟨a,j⟩ => next (f a) (d a) j
  | _,_,.split l r,d => Sum.elim (next l d.1) (next (r d.1) d.2)

/-- Answers following the original field grammar, over fixed data. -/
def Children (X : I → Type v) :
    {p : Shape} → {D : Type u} → Description I p D → D → Type (max u v)
  | _,_,.data _,_ => PUnit
  | _,_,.child i,_ => ULift.{u} (X i)
  | _,_,.each f,d => ∀ a, Children X (f a) (d a)
  | _,_,.split l r,d => Children X l d.1 × Children X (r d.1) d.2

def columns (X : I → Type v) :
    {p : Shape} → {D : Type u} → (c : Description I p D) → (d : D) →
      Children X c d ≃ ((j : (layout c d).Pos) → X (next c d j))
  | _,_,.data _,_ =>
    ⟨fun _ j => PEmpty.elim j,fun _ => PUnit.unit,fun _ => rfl,fun _ => funext (fun j => PEmpty.elim j)⟩
  | _,_,.child _,_ =>
    ⟨fun a _ => a.down,fun f => ⟨f PUnit.unit⟩,fun _ => rfl,fun _ => rfl⟩
  | _,_,.each f,d =>
    (Equiv.piCongrRight fun a => columns X (f a) (d a)).trans
      (Equiv.piCurry fun a j => X (next (f a) (d a) j)).symm
  | _,_,.split l r,d =>
    (Equiv.prodCongr (columns X l d.1) (columns X (r d.1) d.2)).trans
      (Equiv.sumPiEquivProdPi (fun j => X (next (.split l r) d j))).symm

variable {X : I → Type v} {Y : I → Type w}

def transform (f : ∀ i, X i → Y i) :
    {p : Shape} → {D : Type u} → (c : Description I p D) → (d : D) →
      Children X c d → Children Y c d
  | _,_,.data _,_,_ => PUnit.unit
  | _,_,.child i,_,a => ULift.up (f i a.down)
  | _,_,.each g,d,a => fun x => transform f (g x) (d x) (a x)
  | _,_,.split l r,d,a => (transform f l d.1 a.1, transform f (r d.1) d.2 a.2)

/-- The change of representation commutes with every indexed action,
not just with forgetting the child indices. -/
theorem natural (f : ∀ i, X i → Y i) (c : Description I q A)
    (d : A) (a : Children X c d) (p : (layout c d).Pos) :
    columns Y c d (transform f c d a) p = f _ (columns X c d a p) := by
  induction c with
  | data => exact PEmpty.elim p
  | child => rfl
  | each g ih =>
    obtain ⟨x,j⟩ := p
    exact ih x (d x) (a x) j
  | split l r il ir =>
    cases p with
    | inl p => exact il d.1 a.1 p
    | inr p => exact ir d.1 d.2 a.2 p

/-- Constructor fields with both the ordinary data and the children.
These are the dependent distributivity laws used under binders. -/
abbrev Args (X : I → Type v) (c : Description I q A) := Σ d : A, Children X c d

def underBinder {D : A → Type u} (p : ∀ a, Description I q (D a)) (X : I → Type v) :
    Args X (.each p) ≃ ((a : A) → Args X (p a)) where
  toFun x a := ⟨x.1 a,x.2 a⟩
  invFun x := ⟨fun a => (x a).1,fun a => (x a).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def dependentPair {r : Shape} {D : A → Type u}
    (l : Description I q A) (p : ∀ a, Description I r (D a)) (X : I → Type v) :
    Args X (.split l p) ≃ ((a : Args X l) × Args X (p a.1)) where
  toFun x := ⟨⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩⟩
  invFun x := ⟨⟨x.1.1,x.2.1⟩,x.1.2,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A constructor combines one telescope of payloads and an output index.
Its plan records all the declared field boundaries. -/
structure Family {Base : Type z} (Index : Base → Type u) (Tag : Type w)
    (plan : Tag → Shape) where
  Data : Base → Tag → Type u
  fields : ∀ b t, Description (Index b) (plan t) (Data b t)
  result : ∀ b t, Data b t → Index b

namespace Family

variable {Base : Type z} {Index : Base → Type u} {Tag : Type w}
  {plan : Tag → Shape} (d : Family Index Tag plan)

structure Node (b : Base) (i : Index b) where
  tag : Tag
  data : d.Data b tag
  target : d.result b tag data = i

def layer (X : ∀ b, Index b → Type v) (b : Base) (i : Index b) :=
  Σ s : d.Node b i, Children (X b) (d.fields b s.tag) s.data

def polynomial : IndexedPolynomial Base Index where
  Shape := d.Node
  Position := fun {b _} s => (layout (d.fields b s.tag) s.data).Pos
  next := fun {b _} s => Field.next (d.fields b s.tag) s.data

def present (X : ∀ b, Index b → Type v) (b : Base) (i : Index b) :
    d.layer X b i ≃ d.polynomial.Extension X b i :=
  Equiv.sigmaCongrRight fun s => columns (X b) (d.fields b s.tag) s.data

/-- Reindexing subtrees acts by the same function on exactly the
slots specified by the field grammar. -/
theorem present_natural {X Y : ∀ b, Index b → Type v} (f : ∀ b i, X b i → Y b i)
    {b : Base} {i : Index b} (s : d.Node b i) (a : Children (X b) (d.fields b s.tag) s.data) :
    d.present Y b i ⟨s,transform (f b) (d.fields b s.tag) s.data a⟩ =
      IndexedPolynomial.Extension.map d.polynomial f (d.present X b i ⟨s,a⟩) := by
  apply congrArg (Sigma.mk s)
  exact funext (natural (f b) _ _ a)

variable {b : Base} {i : Index b}

abbrev Parts (s : d.Node b i) := Children (d.polynomial.Fix b) (d.fields b s.tag) s.data

def order (s : d.Node b i) : d.Parts s ≃
    ((j : d.polynomial.Position s) → d.polynomial.Fix b (d.polynomial.next s j)) :=
  columns _ _ _

def construct (s : d.Node b i) (a : d.Parts s) : d.polynomial.Fix b i :=
  .roll s (d.order s a)

variable (M : ∀ b i, d.polynomial.Fix b i → Type v)

def Branch (s : d.Node b i) (children : ∀ j, d.polynomial.Fix b (d.polynomial.next s j)) :=
  (layout (d.fields b s.tag) s.data).Bundle
    (fun j => M b (d.polynomial.next s j) (children j)) →
      M b i (.roll s children)

def Method := ∀ b i (s : d.Node b i) (a : d.Parts s), d.Branch M s (d.order s a)

def displayed (f : d.Method M) :
    IndexedPolynomial.Algebra.Displayed (IndexedPolynomial.Algebra.initial d.polynomial) M where
  act b i s xs hs :=
    Equiv.piCongrLeft (d.Branch M s) (d.order s) (f b i s) xs
      ((layout (d.fields b s.tag) s.data).packing _ hs)

noncomputable def evaluate (f : d.Method M) := (d.displayed M f).initialSection.toFun

def pack (evaluateAt : ∀ b i t, M b i t) (s : d.Node b i) (a : d.Parts s) :=
  (layout (d.fields b s.tag) s.data).packing
    (fun j => M b (d.polynomial.next s j) (d.order s a j))
    (fun j => evaluateAt b (d.polynomial.next s j) (d.order s a j))

theorem compute (f : d.Method M) (s : d.Node b i) (a : d.Parts s) :
    d.evaluate M f b i (d.construct s a) =
      f b i s a (d.pack M (d.evaluate M f) s a) := by
  unfold evaluate construct
  erw [IndexedPolynomial.Algebra.Displayed.initialSection_roll (d.displayed M f)]
  simp only [displayed,Equiv.piCongrLeft_apply_apply]
  rfl

theorem unique (f : d.Method M) (candidate : ∀ b i t, M b i t)
    (law : ∀ b i (s : d.Node b i) (a : d.Parts s),
      candidate b i (d.construct s a) = f b i s a (d.pack M candidate s a)) :
    candidate = d.evaluate M f := by
  have sectionLaw : ∀ b i (s : d.Node b i) children,
      candidate b i (.roll s children) = (d.displayed M f).act b i s children
        (fun j => candidate b (d.polynomial.next s j) (children j)) := by
    intro b i s children
    obtain ⟨a,rfl⟩ := (d.order s).surjective children
    simp only [displayed,Equiv.piCongrLeft_apply_apply]
    exact law b i s a
  funext b i t
  exact (d.displayed M f).initialSection_unique ⟨candidate,sectionLaw⟩ b i t

end Family

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths.Field
