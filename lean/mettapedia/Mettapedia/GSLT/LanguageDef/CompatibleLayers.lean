module

public import Mettapedia.GSLT.Core.InterleavingIsomorphisms
public import Mettapedia.GSLT.LanguageDef.Extension

/-!
# Compatible presentations over a common base

Two declarations can be read independently. A compatibility test sees
their elaborated values, so it cannot depend on the syntax chosen to
present them. Failed elaboration on either side and incompatibility
all prevent a joint declaration.

The interleaving is on the syntax of the decorations. For instance one
can regroup declarations in either document first. Firings of the base
language are a separate observation of the elaborated declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Extension.CoGSLTLayer

universe b b' u v w i j k

variable {B : Type b} {B' : Type b'}
  (L : CoGSLTLayer.{b,u,i} B) (R : CoGSLTLayer.{b,v,j} B)

/-- A change of presentation transports terms of the authoring language
and their declarations together. Both success and failure are respected. -/
structure Isomorphism where
  source : ∀ a, GSLT.StructuralIsomorphism (L.sourceGSLT a) (R.sourceGSLT a)
  fiber : ∀ a, L.Fiber a ≃ R.Fiber a
  reads : ∀ a s d, R.elaborate a ((source a).termEquiv s) = some (fiber a d) ↔
    L.elaborate a s = some d
  writes : ∀ a d, (source a).termEquiv (L.quote a d) = R.quote a (fiber a d)

theorem Isomorphism.elaborate {L : CoGSLTLayer.{b,u,i} B} {R : CoGSLTLayer.{b,v,j} B}
    (f : Isomorphism L R) (a : B) (s : (L.sourceGSLT a).Term) :
    R.elaborate a ((f.source a).termEquiv s) = (L.elaborate a s).map (f.fiber a) := by
  cases h : L.elaborate a s with
  | some d => exact (f.reads a s d).mpr h
  | none =>
    cases h' : R.elaborate a ((f.source a).termEquiv s) with
    | none => rfl
    | some e =>
      obtain ⟨d,rfl⟩ := (f.fiber a).surjective e
      have bad := (f.reads a s d).mp h'
      rw [h] at bad
      contradiction

/-- Pull a family of decorations back along a change of base. -/
def reindex (f : B' → B) : CoGSLTLayer B' where
  toExtensionLayer := ExtensionLayer.reindex f L.toExtensionLayer
  sourceGSLT := L.sourceGSLT ∘ f
  elaborate a := L.elaborate (f a)
  quote a := L.quote (f a)
  elaborate_quote a := L.elaborate_quote (f a)
  elaborate_equation a := L.elaborate_equation (f a)
  elaborate_rewrite a := L.elaborate_rewrite (f a)

variable (C : ∀ a, L.Fiber a → R.Fiber a → Prop)
  [dec : ∀ a x y, Decidable (C a x y)]

abbrev Pair (a : B) :=
  {p : L.Fiber a × R.Fiber a // C a p.1 p.2}

def assemble {X Y : Type*} (P : X → Y → Prop) [∀ x y, Decidable (P x y)] :
    Option X → Option Y → Option {p : X × Y // P p.1 p.2}
  | some x, some y => if ok : P x y then some ⟨(x,y),ok⟩ else none
  | _, _ => none

theorem assemble_iff (a : B) (x : Option (L.Fiber a)) (y : Option (R.Fiber a))
    (p : Pair L R C a) : assemble (C a) x y = some p ↔
      x = some p.val.1 ∧ y = some p.val.2 := by
  obtain ⟨⟨l,r⟩,ok⟩ := p
  cases x <;> cases y <;> simp only [assemble, reduceCtorEq, false_and, and_false]
  split <;> simp [Subtype.mk.injEq]
  rintro rfl rfl
  contradiction

def compatible : CoGSLTLayer B where
  Fiber := Pair L R C
  sourceGSLT a := GSLT.interleavingProduct (L.sourceGSLT a) (R.sourceGSLT a)
  elaborate a st := assemble (C a) (L.elaborate a st.1) (R.elaborate a st.2)
  quote a p := (L.quote a p.val.1,R.quote a p.val.2)
  elaborate_quote a p := (assemble_iff L R C a ..).mpr
    ⟨L.elaborate_quote a _,R.elaborate_quote a _⟩
  elaborate_equation a _ _ h := congrArg₂ (assemble (C a))
    (L.elaborate_equation a h.1) (R.elaborate_equation a h.2)
  elaborate_rewrite := by
    rintro a s t (⟨m,e⟩|⟨e,m⟩)
    · exact congrArg₂ (assemble (C a)) (L.elaborate_rewrite a m) (R.elaborate_equation a e)
    · exact congrArg₂ (assemble (C a)) (L.elaborate_equation a e) (R.elaborate_rewrite a m)

theorem compatible_iff (a : B) (s : (L.sourceGSLT a).Term) (t : (R.sourceGSLT a).Term)
    (p : Pair L R C a) :
    (compatible L R C).elaborate a (s,t) = some p ↔
      L.elaborate a s = some p.val.1 ∧ R.elaborate a t = some p.val.2 :=
  assemble_iff L R C a _ _ p

theorem rejected_iff (a : B) (s : (L.sourceGSLT a).Term) (t : (R.sourceGSLT a).Term) :
    (compatible L R C).elaborate a (s,t) = none ↔
      ∀ x y, L.elaborate a s = some x → R.elaborate a t = some y → ¬ C a x y := by
  constructor
  · intro failed x y hx hy ok
    have accepted := (compatible_iff L R C a s t ⟨(x,y),ok⟩).mpr ⟨hx,hy⟩
    rw [failed] at accepted
    contradiction
  · intro impossible
    cases h : (compatible L R C).elaborate a (s,t) with
    | none => rfl
    | some p =>
      obtain ⟨hx,hy⟩ := (compatible_iff L R C a s t p).mp h
      exact (impossible _ _ hx hy p.property).elim

theorem compatible_reindex (f : B' → B) :
    (compatible L R C).reindex f =
      @compatible _ (L.reindex f) (R.reindex f) (fun a => C (f a)) (fun a => dec (f a)) := rfl

def swap : Isomorphism (compatible L R C) (compatible R L (fun a y x => C a x y)) where
  source a := GSLT.interleavingSwap _ _
  fiber a := (Equiv.prodComm _ _).subtypeEquiv (fun _ => Iff.rfl)
  reads := by
    rintro a ⟨s,t⟩ ⟨⟨x,y⟩,ok⟩
    exact (compatible_iff R L _ a t s ⟨(y,x),ok⟩).trans
      (and_comm.trans (compatible_iff L R C a s t ⟨(x,y),ok⟩).symm)
  writes _ _ := rfl

/-- Rewrites to either part of a document preserve the entire reading.
All four corners remain valid together, even for dependent compatibility. -/
theorem square {a : B} {s s' : (L.sourceGSLT a).Term} {t t' : (R.sourceGSLT a).Term}
    (l : (L.sourceGSLT a).Step s s') (r : (R.sourceGSLT a).Step t t') :
    let M := compatible L R C
    M.elaborate a (s,t) = M.elaborate a (s',t) ∧
    M.elaborate a (s,t) = M.elaborate a (s,t') ∧
    M.elaborate a (s',t) = M.elaborate a (s',t') ∧
    M.elaborate a (s,t') = M.elaborate a (s',t') := by
  obtain ⟨l₁,r₂,r₁,l₂⟩ := GSLT.interleavingProduct_commutingSquare l r
  let read := @(compatible L R C).elaborate_rewrite a
  exact ⟨read l₁,read r₁,read r₂,read l₂⟩

section Three

variable (T : CoGSLTLayer.{b,w,k} B)
  (D : ∀ a, R.Fiber a → T.Fiber a → Prop) [∀ a y z, Decidable (D a y z)]
  (E : ∀ a, Pair L R C a → T.Fiber a → Prop)
  (F : ∀ a, L.Fiber a → Pair R T D a → Prop)

/-- The order of the two tests may change. The condition on all three
declarations must be the same. In particular a test on the first two
alone cannot silently discard a valid triple. -/
def Agree : Prop :=
  ∀ a x y z, (∃ h : C a x y, E a ⟨(x,y),h⟩ z) ↔
             (∃ h : D a y z, F a x ⟨(y,z),h⟩)

def regroup (coherent : Agree L R C T D E F) (a : B) :
    {p : Pair L R C a × T.Fiber a // E a p.1 p.2} ≃
    {p : L.Fiber a × Pair R T D a // F a p.1 p.2} where
  toFun p :=
    let x := p.val.1.val.1
    let y := p.val.1.val.2
    let z := p.val.2
    have h := (coherent a x y z).mp ⟨p.val.1.property,p.property⟩
    ⟨(x,⟨(y,z),by obtain ⟨d,_⟩ := h; exact d⟩),by obtain ⟨_,ok⟩ := h; exact ok⟩
  invFun p :=
    let x := p.val.1
    let y := p.val.2.val.1
    let z := p.val.2.val.2
    have h := (coherent a x y z).mpr ⟨p.val.2.property,p.property⟩
    ⟨(⟨(x,y),by obtain ⟨c,_⟩ := h; exact c⟩,z),by obtain ⟨_,ok⟩ := h; exact ok⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [e : ∀ a u z, Decidable (E a u z)] [f : ∀ a x v, Decidable (F a x v)]

def assoc (coherent : Agree L R C T D E F) :
    Isomorphism (@compatible _ (compatible L R C) T E e)
      (@compatible _ L (compatible R T D) F f) where
  source a := GSLT.interleavingAssoc _ _ _
  fiber := regroup L R C T D E F coherent
  reads := by
    rintro a ⟨⟨s,t⟩,u⟩ p
    have right := @compatible_iff _ L (compatible R T D) F f a s (t,u)
      (regroup L R C T D E F coherent a p)
    have left := @compatible_iff _ (compatible L R C) T E e a (s,t) u p
    refine right.trans (Iff.trans ?_ left.symm)
    let pair := (regroup L R C T D E F coherent a p).val.2
    exact (and_congr Iff.rfl (compatible_iff R T D a t u pair)).trans
      (and_assoc.symm.trans (and_congr (compatible_iff L R C a s t p.val.1).symm Iff.rfl))
  writes _ _ := rfl

/-- Agreement on triples is also necessary. Quotation exhibits a
counterexample whenever either order rejects a legal triple. -/
theorem agree_iff :
    Agree L R C T D E F ↔
      ∀ a s t u,
        ((@compatible _ (compatible L R C) T E e).elaborate a ((s,t),u)).isSome =
        ((@compatible _ L (compatible R T D) F f).elaborate a (s,(t,u))).isSome := by
  constructor
  · intro coherent a s t u
    have read := (assoc L R C T D E F coherent).elaborate a ((s,t),u)
    have h := congrArg Option.isSome read
    rw [Option.isSome_map] at h
    exact h.symm
  · intro same a x y z
    have reads := same a (L.quote a x) (R.quote a y) (T.quote a z)
    simp only [compatible, L.elaborate_quote, R.elaborate_quote, T.elaborate_quote] at reads
    by_cases c : C a x y <;> by_cases d : D a y z <;>
      simp [assemble,c,d] at reads ⊢
    all_goals first | exact reads | split_ifs at reads <;> simp_all

end Three

#print axioms Isomorphism.elaborate
#print axioms swap
#print axioms square
#print axioms assoc
#print axioms agree_iff

end Mettapedia.GSLT.LanguageDef.Extension.CoGSLTLayer
