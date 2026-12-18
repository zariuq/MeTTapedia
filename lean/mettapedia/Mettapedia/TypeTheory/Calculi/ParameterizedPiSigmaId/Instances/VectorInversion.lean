module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorConfluence
import all Init.Prelude

/-!
# Recovering vector indices from the source of a computation

The conversion here is the contextual beta, projection, vector iota
and universe-head conversion of the presentation. It does not contain
typed eta. A universe lift may occur in an adjustment, so confluence
alone is not enough: first exclude cumulative detours for vector targets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization

open FamilyVectors FamilyVectorsEliminator FamilyVectorsEliminatorExamples
open ConversionCoherence

variable {n : ℕ}

abbrev Related (u v : Term n) := Conv rulesElim.headEq u v rulesElim.computation
abbrev Checks (Γ : Ctx Tower.Head n) (a T : Term n) := HasType rulesElim Γ a T

theorem vector_step {A i t : Term n}
    (h : Step rulesElim.headEq (vector A i) t rulesElim.computation) :
    ∃ B j, t = vector B j ∧ Run A B ∧ Run i j := by
  cases h with
  | root r => change VecIota _ _ at r; cases r
  | congAppArg next => exact ⟨_,_,rfl,.refl,.single next⟩
  | congAppFun first =>
    cases first with
    | root r => change VecIota _ _ at r; cases r
    | congAppArg next => exact ⟨_,_,rfl,.single next,.refl⟩
    | congAppFun f => exact (Equations.const_normal vec f).elim

theorem vector_run {A i t : Term n} (h : Run (vector A i) t) :
    ∃ B j, t = vector B j ∧ Run A B ∧ Run i j := by
  induction h with
  | refl => exact ⟨_,_,rfl,.refl,.refl⟩
  | tail _ step ih =>
    obtain ⟨B,j,rfl,p,q⟩ := ih
    obtain ⟨C,k,rfl,r,s⟩ := vector_step step
    exact ⟨C,k,rfl,p.trans r,q.trans s⟩

theorem common {a b u : Term n} (x : Run a u) (y : Run b u) : Related a b :=
  .trans _ _ _ (stepStar_implies_conv (rules := rulesElim) x)
    (.symm _ _ (stepStar_implies_conv (rules := rulesElim) y))

theorem vector_injective {A i B j : Term n}
    (h : Related (vector A i) (vector B j)) : Related A B ∧ Related i j := by
  obtain ⟨_,x,y⟩ := Equations.church_rosser h
  obtain ⟨_,_,rfl,u,v⟩ := vector_run x
  obtain ⟨_,_,e,r,s⟩ := vector_run y
  simp only [vector, Tm.app.injEq, true_and] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨common u r,common v s⟩

theorem head_not_vec {A i : Term n} {u : Tower.Head} :
    ¬ Related (.head u) (vector A i) := by
  intro conv
  obtain ⟨_,x,y⟩ := Equations.church_rosser conv
  obtain ⟨_,rfl⟩ := Equations.package.stepStar_head x
  obtain ⟨_,_,e,_⟩ := vector_run y
  cases e

theorem adjusted_to_vec {x y A i : Term n} (h : TypeAdjustment rulesElim x y)
    (toVec : Related y (vector A i)) : Related x (vector A i) := by
  induction h with
  | refl => exact toVec
  | conversion e => exact .trans _ _ _ e toVec
  | cumulative => exact (head_not_vec toVec).elim
  | trans _ _ left right => exact left (right toVec)

variable {Γ : Ctx Tower.Head n}

def Principal (Γ : Ctx Tower.Head n) (term type : Term n) (facts : Prop) : Prop :=
  ∀ ⦃U⦄, Checks Γ term U → facts ∧ TypeAdjustment rulesElim type U

theorem declared {name : DeclName} {type : Term 0}
    (found : rulesElim.constantType name = some type) :
    Principal Γ (.const name) (liftClosed type) (rulesElim.constantType name = some type) := by
  intro U typed
  obtain ⟨_,eq,rest⟩ := typed.constantGeneration
  obtain rfl := Option.some.inj (eq.symm.trans found)
  exact ⟨eq,rest⟩

theorem Principal.feed {f A : Term n} {B : Term (n+1)} {facts : Prop}
    (principal : Principal Γ f (.pi A B) facts) (arg : Term n) :
    Principal Γ (.app f arg) (inst0 arg B) (facts ∧ Checks Γ arg A) := by
  intro U typed
  obtain ⟨_,_,funType,argType,adjustment⟩ := typed.appGeneration
  obtain ⟨established,funAdjust⟩ := principal funType
  have pi := Equations.package.piConversionBoundary
  have split := pi.components (funAdjust.toConvOfPiTarget pi)
  exact ⟨⟨established,.conv argType (.symm _ _ split.1)⟩,
    .trans (.conversion (split.2.substitute (subst0 arg))) adjustment⟩

theorem Principal.feedAt {m : ℕ} {f : Term n} {A : Term m} {B : Term (m+1)}
    {facts : Prop} {σ : Sub Tower.Head m n}
    (principal : Principal Γ f (subst σ (.pi A B)) facts) (arg : Term n) :
    Principal Γ (.app f arg) (subst (consSub arg σ) B)
      (facts ∧ Checks Γ arg (subst σ A)) := by
  rw [subst_consSub]
  exact principal.feed arg

theorem principalConst {name : DeclName} {type : Term 0}
    (found : rulesElim.constantType name = some type) :
    Principal Γ (.const name) (subst (Fin.elim0 : Sub Tower.Head 0 n) type)
      (rulesElim.constantType name = some type) := by
  rw [TelescopeAbstraction.subst_empty]
  exact declared found

open FamilyExamples (u0)

abbrev nilType : Term 0 := (vecDecl u0).ctorType vnilTele

def nilOf (A : Term n) := Tm.app (.const vnil) A

def consOf (A k x xs : Term n) := appSpine (.const vcons) [A,k,x,xs]

theorem nil_alignment {A B k : Term n}
    (typed : Checks Γ (nilOf B) (vector A k)) :
    Related B A ∧ Related (.const zero) k := by
  have rule := declared (Γ := Γ) (name := vnil) (type := nilType) rfl
  have adjust : TypeAdjustment rulesElim (vector B (.const zero)) (vector A k) :=
    ((rule.feed B) typed).2
  exact vector_injective (adjusted_to_vec adjust (.refl _))

set_option maxHeartbeats 850000 in
theorem cons_alignment {A B k j x xs : Term n}
    (typed : Checks Γ (consOf B j x xs) (vector A k)) :
    Related B A ∧ Related (.app (.const succ) j) k ∧
      Checks Γ j (.const num) ∧ Checks Γ x A ∧ Checks Γ xs (vector A j) := by
  have rule := principalConst (Γ := Γ) (name := vcons) (type := vconsType) rfl
  obtain ⟨⟨⟨⟨_,index⟩,item⟩,tail⟩,adjust⟩ := ((((rule.feedAt B).feedAt j).feedAt x).feedAt xs) typed
  have align : Related B A ∧ Related (.app (.const succ) j) k :=
    vector_injective (adjusted_to_vec adjust (.refl _))
  exact ⟨align.1,align.2,index,.conv item align.1,
    .conv tail (Conv.congApp (Conv.congApp (.refl _) align.1) (.refl j))⟩

open VectorComputations (call goal)

theorem Checks.applyAt {m : ℕ} {f arg : Term n} {A : Term m} {B : Term (m+1)}
    {σ : Sub Tower.Head m n} (func : Checks Γ f (subst σ (.pi A B)))
    (argument : Checks Γ arg (subst σ A)) :
    Checks Γ (.app f arg) (subst (consSub arg σ) B) := by
  rw [subst_consSub]
  exact .appElim func argument

abbrev recType : Term 0 := FamilyVectorsEliminator.elimType (Head := Tower.Head) u0 u0

theorem elim_declared :
    Checks Γ (.const vecElim) (subst (Fin.elim0 : Sub Tower.Head 0 n) recType) := by
  rw [TelescopeAbstraction.subst_empty]
  exact .const rfl

theorem related_nil {A B : Term n} (same : Related A B) :
    Related (nilOf A) (nilOf B) :=
  Conv.congApp (.refl _) same

theorem related_cons {A B : Term n} (same : Related A B) (j x xs : Term n) :
    Related (consOf A j x xs) (consOf B j x xs) :=
  Conv.congApp (Conv.congApp (Conv.congApp (Conv.congApp (.refl _) same)
    (.refl _)) (.refl _)) (.refl _)

theorem goal_congr (p : Term n) {i j x y : Term n} (len : Related i j) (val : Related x y) :
    Related (goal p i x) (goal p j y) :=
  Conv.congApp (Conv.congApp (.refl _) len) val

set_option maxHeartbeats 850000 in
theorem nil_preserved {A P z h k B T : Term n}
    (typed : Checks Γ (call A P z h k (nilOf B)) T) : Checks Γ z T := by
  have E := principalConst (Γ := Γ) (name := vecElim) (type := recType) rfl
  obtain ⟨⟨⟨⟨⟨_,base⟩,_⟩,_⟩,scrutinee⟩,adj⟩ :=
    ((((((E.feedAt A).feedAt P).feedAt z).feedAt h).feedAt k).feedAt (nilOf B)) typed
  have atVec : Checks Γ (nilOf B) (vector A k) := scrutinee
  obtain ⟨eq,idx⟩ := nil_alignment atVec
  have baseAt : Checks Γ z (goal P (.const zero) (nilOf A)) := base
  exact (baseAt.conv (goal_congr P idx (related_nil (.symm _ _ eq)))).adjust adj

set_option maxHeartbeats 1300000 in
theorem cons_preserved {A P z h k B j x xs T : Term n}
    (typed : Checks Γ (call A P z h k (consOf B j x xs)) T) :
    Checks Γ (appSpine h [j,x,xs,call A P z h j xs]) T := by
  have E := principalConst (Γ := Γ) (name := vecElim) (type := recType) rfl
  obtain ⟨⟨⟨⟨⟨⟨⟨_,param⟩,motive⟩,base⟩,method⟩,_⟩,scrutinee⟩,adj⟩ :=
    ((((((E.feedAt A).feedAt P).feedAt z).feedAt h).feedAt k).feedAt (consOf B j x xs)) typed
  have atVec : Checks Γ (consOf B j x xs) (vector A k) := scrutinee
  obtain ⟨eq,idx,size,item,tail⟩ := cons_alignment atVec
  have handle := ((((elim_declared (Γ := Γ)).applyAt param).applyAt motive).applyAt base).applyAt method
  have recursive := (handle.applyAt size).applyAt tail
  have result := (((method.applyAt size).applyAt item).applyAt tail).applyAt recursive
  exact (result.conv (goal_congr P idx (related_cons (.symm _ _ eq) j x xs))).adjust adj

theorem iota_preserved {l r T : Term n} (computed : VecIota l r) (typed : Checks Γ l T) :
    Checks Γ r T := by
  cases computed with
  | vnil => exact nil_preserved typed
  | vcons => exact cons_preserved typed

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization
