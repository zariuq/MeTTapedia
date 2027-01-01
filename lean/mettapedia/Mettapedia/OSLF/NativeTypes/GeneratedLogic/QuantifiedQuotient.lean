module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedTransport

/-!
# Quantified observations on equation classes

The class reading is constructed from the reference relations and is
independent of representatives. Its binders range over classes of
well-scoped object terms, with eligibility inherited from the type
judgment. The fibre of an edge retains the actual redex, contractum and
rule witness. Replacing either endpoint by an equivalent state changes
none of these three data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

open Mettapedia.OSLF.MeTTaIL
open Engine (RelationEnv)
open ReferenceStep (Witness)

variable {X : Type u} {Y : Type v} {S : Reading X} {E : Setoid X}

def Reading.restrict (S : Reading X) (f : Y → X) : Reading Y where
  eligible t y := S.eligible t (f y)
  test p y := S.test p (f y)
  step x l y := S.step (f x) l (f y)
  same x y := S.same (f x) (f y)

structure Compatible (S : Reading X) (E : Setoid X) : Prop where
  eligible : ∀ {x y}, E.r x y → ∀ t, S.eligible t x ↔ S.eligible t y
  test : ∀ {x y}, E.r x y → ∀ f, S.test f x ↔ S.test f y
  step : ∀ {x y a b}, E.r x y → E.r a b → ∀ l, S.step x l a ↔ S.step y l b
  same : ∀ {x y a b}, E.r x y → E.r a b → (S.same x a ↔ S.same y b)

def classes (ok : Compatible S E) : Reading (Quotient E) where
  eligible t := Quotient.lift (S.eligible t) fun _ _ e => propext (ok.eligible e t)
  test f := Quotient.lift (S.test f) fun _ _ e => propext (ok.test e f)
  step q l := Quotient.lift₂ (fun p t => S.step p l t)
    (fun _ _ _ _ e d => propext (ok.step e d l)) q
  same := Quotient.lift₂ S.same fun _ _ _ _ e d => propext (ok.same e d)

/-- Existence and uniqueness of the entire descended reading. -/
theorem descent_iff : Compatible S E ↔
    ∃! C : Reading (Quotient E), C.restrict (Quotient.mk E) = S := by
  constructor
  · intro ok
    refine ⟨classes ok,rfl,?_⟩
    intro C eq
    subst S
    have eligible : C.eligible = (classes ok).eligible := by
      funext t q
      induction q using Quotient.inductionOn
      rfl
    have test : C.test = (classes ok).test := by
      funext f q
      induction q using Quotient.inductionOn
      rfl
    have step : C.step = (classes ok).step := by
      funext q l r
      induction q using Quotient.inductionOn
      induction r using Quotient.inductionOn
      rfl
    have same : C.same = (classes ok).same := by
      funext q r
      induction q using Quotient.inductionOn
      induction r using Quotient.inductionOn
      rfl
    exact by
      generalize classes ok = D at eligible test step same ⊢
      cases C
      cases D
      congr
  · rintro ⟨C,rfl,_⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro a b h t
      simp only [Reading.restrict,Quotient.sound h]
    · intro a b h t
      simp only [Reading.restrict,Quotient.sound h]
    · intro a b x y h k l
      simp only [Reading.restrict,Quotient.sound h,Quotient.sound k]
    · intro a b x y h k
      simp only [Reading.restrict,Quotient.sound h,Quotient.sound k]

theorem Compatible.interpretation (ok : Compatible S E) :
    Interpretation S (classes ok) unrestricted (fun x q => Quotient.mk E x = q) where
  test := by rintro x _ rfl _ _; rfl
  edge := by rintro x _ y _ rfl rfl _ _; rfl
  same := by rintro x _ y _ rfl rfl; rfl
  forward := fun _ x yes => ⟨_,rfl,yes⟩
  backward := by
    intro t q yes
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨x,rfl,yes⟩

theorem Compatible.congr {n : ℕ} (ok : Compatible S E) (q : Law n) {a b : Tuple X n}
    (given : Related E.r a b) : S.holds q a ↔ S.holds q b := by
  let c : Tuple (Quotient E) n := Quotient.mk E ∘ b
  exact (ok.interpretation.holds (uses_all q) (a := a) (b := c) (fun i => Quotient.sound (given i))).trans
    (ok.interpretation.holds (uses_all q) (a := b) (b := c) (fun _ => rfl)).symm

theorem Compatible.holds {n : ℕ} (ok : Compatible S E) (q : Law n) (a : Tuple X n) :
    S.holds q a ↔ (classes ok).holds q (Quotient.mk E ∘ a) :=
  ok.interpretation.holds (uses_all q) (fun _ => rfl)

theorem Compatible.count_class {k : ℕ} {p : X → Prop} (ok : Compatible S E)
    (stable : ∀ x y, E.r x y → (p x ↔ p y)) :
    S.many k p ↔ (classes ok).many k (Quotient.lift p (fun x y h => propext (stable x y h))) := by
  constructor
  · exact many_map (R := fun x q => Quotient.mk E x = q) (fun _ h => ⟨_,rfl,h⟩)
      (by rintro _ _ _ _ rfl rfl; exact id)
  · refine many_map (R := fun q x => Quotient.mk E x = q) ?_ (by rintro _ _ _ _ rfl rfl; exact id)
    intro q h
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨x,rfl,h⟩

namespace Equations

abbrev State := {p : Pattern // IsState p}

variable (env : RelationEnv) (L : LanguageDef.Source) (reading : LanguageReading)

def relation : Setoid State where
  r x y := ObjectEquivalent env L reading x.val y.val
  iseqv :=
    ⟨fun _ => .refl _,fun h => ObjectEquivalent.equivalence.symm h,
      fun h k => ObjectEquivalent.equivalence.trans h k⟩

abbrev Class := Quotient (relation env L reading)
abbrev project := Quotient.mk (relation env L reading)
def states : Reading State := (native (referenceStructure env L reading)).restrict Subtype.val

theorem compatible : Compatible (states env L reading) (relation env L reading) := by
  have saturated := referenceStructure_saturated env L reading
  have change {x y : State} (h : (relation env L reading).r x y) :
      Indistinct env L reading x.val y.val := Indistinct.of_states x.property y.property h
  have eq := saturated.equivalence
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h t
    exact ⟨saturated.typed (change h),saturated.typed (eq.symm (change h))⟩
  · intro x y h f
    exact ⟨NativeStructure.sat_congr saturated f (Env.respects_closed _) (change h),
      NativeStructure.sat_congr saturated f (Env.respects_closed _) (eq.symm (change h))⟩
  · intro x y a b h k l
    exact ⟨fun step => saturated.stepTarget (change k) (saturated.stepSource (change h) step),
      fun step => saturated.stepTarget (eq.symm (change k)) (saturated.stepSource (eq.symm (change h)) step)⟩
  · intro x y a b h k
    have e := (relation env L reading).iseqv
    exact ⟨fun p => e.trans (e.symm h) (e.trans p k),fun p => e.trans h (e.trans p (e.symm k))⟩

def quotient : Reading (Class env L reading) := classes (compatible env L reading)

theorem class_equality (x y : Class env L reading) :
    (quotient env L reading).same x y ↔ x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rename_i a b
  change (relation env L reading).r a b ↔ project env L reading a = project env L reading b
  exact ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩

theorem all_laws (q : Law 0) : (states env L reading).valid q ↔ (quotient env L reading).valid q :=
  (compatible env L reading).interpretation.valid (uses_all q)

/-- A location before a step is itself a property of the input class. -/
def positioned (l : StepLabel) (q : Class env L reading) (redex : State) : Prop :=
  Quotient.liftOn q (fun x => Placed env L reading l x.val redex.val)
    (fun _ _ h => propext ⟨Placed.of_equivalent (ObjectEquivalent.equivalence.symm h),Placed.of_equivalent h⟩)

structure Occurrence (s : State) (l : StepLabel) (t : State) where
  redex : State
  contractum : State
  witness : Witness
  before : Placed env L reading l s.val redex.val
  valid : RuleValid env L reading.rules redex.val witness contractum.val
  after : ObjectEquivalent env L reading contractum.val t.val
  labelled : l.base.admits witness = true

structure Explanation (s : Class env L reading) (l : StepLabel) (t : Class env L reading) where
  redex : State
  contractum : State
  witness : Witness
  before : positioned env L reading l s redex
  valid : RuleValid env L reading.rules redex.val witness contractum.val
  after : project env L reading contractum = t
  labelled : l.base.admits witness = true

/-- Only boundary conditions change. No rule occurrence, substitution,
premise witness, or target representative is erased in this comparison. -/
def explanations (s : State) (l : StepLabel) (t : State) :
    Occurrence env L reading s l t ≃
      Explanation env L reading (project env L reading s) l (project env L reading t) where
  toFun x := ⟨x.redex,x.contractum,x.witness,x.before,x.valid,Quotient.sound x.after,x.labelled⟩
  invFun x := ⟨x.redex,x.contractum,x.witness,x.before,x.valid,Quotient.exact x.after,x.labelled⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem step_iff (s : Class env L reading) (l : StepLabel) (t : Class env L reading) :
    (quotient env L reading).step s l t ↔ Nonempty (Explanation env L reading s l t) := by
  induction s using Quotient.inductionOn with
  | _ x =>
    induction t using Quotient.inductionOn with
    | _ y =>
      constructor
      · rintro ⟨_,_,p,q,w,before,h,valid,k,after,admitted⟩
        exact ⟨⟨⟨p,h⟩,⟨q,k⟩,w,before,valid,Quotient.sound after,admitted⟩⟩
      · rintro ⟨a⟩
        exact ⟨x.property,y.property,a.redex.val,a.contractum.val,a.witness,a.before,a.redex.property,
          a.valid,a.contractum.property,Quotient.exact a.after,a.labelled⟩

variable {env L reading} {x x' y y' : State} {l : StepLabel}

/-- Transport over changes of both representatives is reversible. -/
def rebase (hx : (relation env L reading).r x x') (hy : (relation env L reading).r y y') :
    Occurrence env L reading x l y ≃ Occurrence env L reading x' l y' where
  toFun a := ⟨a.redex,a.contractum,a.witness,
    a.before.of_equivalent (ObjectEquivalent.equivalence.symm hx),a.valid,
    ObjectEquivalent.equivalence.trans a.after hy,a.labelled⟩
  invFun a := ⟨a.redex,a.contractum,a.witness,a.before.of_equivalent hx,a.valid,
    ObjectEquivalent.equivalence.trans a.after (ObjectEquivalent.equivalence.symm hy),a.labelled⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rebase_trans {x'' y'' : State}
    (a : (relation env L reading).r x x') (b : (relation env L reading).r y y')
    (c : (relation env L reading).r x' x'') (d : (relation env L reading).r y' y'')
    (w : Occurrence env L reading x l y) :
    rebase c d (rebase a b w) =
      rebase ((relation env L reading).iseqv.trans a c) ((relation env L reading).iseqv.trans b d) w := by
  cases w
  rfl

end Equations
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified
