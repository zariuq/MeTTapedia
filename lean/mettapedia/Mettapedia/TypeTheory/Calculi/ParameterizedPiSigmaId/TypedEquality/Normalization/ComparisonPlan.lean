module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenComparison

/-!
# Selective comparison of dependent values

One comparison can stop at an opaque head, another inspect functions
and pairs. The choices are a finite tree, independent of evidence for
its leaves. An unsuccessful leaf search need not refute equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ComparisonPlan

open Mettapedia.TypeTheory.UniverseLevel (LevelOrder)

variable {H L : Type} [LevelOrder L] {S : Setting H L} {R : Rules H} {n : Nat}

def atVar (f : Tm H n) : Tm H (n+1) := .app (rename wk f) (.var 0)

inductive Plan (R : Rules H) : {n : Nat} → Tm H n → Tm H n → Tm H n → Type where
  | stop {n : Nat} {T x y : Tm H n} : Plan R T x y
  | reduce {n : Nat} {T U x y a b : Tm H n} :
      Reduces R T U → Reduces R x a → Reduces R y b → Plan R U a b → Plan R T x y
  | function {n : Nat} {A f g : Tm H n} {B : Tm H (n+1)} :
      Plan R B (atVar f) (atVar g) → Plan R (.pi A B) f g
  | pair {n : Nat} {A p q : Tm H n} {B : Tm H (n+1)} :
      Plan R A (.fst p) (.fst q) →
      Plan R (inst0 (.fst p) B) (.snd p) (.snd q) → Plan R (.sigma A B) p q

abbrev Test (H : Type) := ∀ {n}, Ctx H n → Tm H n → Tm H n → Tm H n → Prop

def Plan.all (test : Test H) :
    {n : Nat} → {T x y : Tm H n} → Plan R T x y → Ctx H n → Prop
  | _,T,x,y,.stop,Γ => test Γ x y T
  | _,_,_,_,.reduce _ _ _ d,Γ => d.all test Γ
  | _,.pi A _,_,_,.function d,Γ => d.all test (.snoc Γ A)
  | _,_,_,_,.pair d e,Γ => d.all test Γ ∧ e.all test Γ

variable {Γ : Ctx H n} {T A x y : Tm H n} {B : Tm H (n+1)}

theorem fresh (f : Typed R Γ x (.pi A B)) :
    Typed R (.snoc Γ A) (atVar x) B := by
  have lifted : Typed R (.snoc Γ A) (rename wk x)
      (.pi (rename wk A) (rename (liftRen wk) B)) := f.weaken
  have applied := Derivable.appElim lifted (.var 0 : Typed R (.snoc Γ A) (.var 0) _)
  rwa [inst0_var_rename_liftRen_wk] at applied

theorem fresh_eq (fg : Equal R Γ x y (.pi A B)) :
    Equal R (.snoc Γ A) (atVar x) (atVar y) B := by
  have lifted : Equal R (.snoc Γ A) (rename wk x) (rename wk y)
      (.pi (rename wk A) (rename (liftRen wk) B)) := fg.weaken
  have step := Derivable.appCong lifted (.refl (.var 0 : Typed R (.snoc Γ A) (.var 0) _))
  rwa [inst0_var_rename_liftRen_wk] at step


def Sound (R : Rules H) (test : Test H) : Prop :=
  ∀ {n} {Γ : Ctx H n} {x y T : Tm H n},
    CtxFormed R Γ → Typed R Γ x T → Typed R Γ y T →
    test Γ x y T → Equal R Γ x y T

variable (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R)
include facts roots heads

theorem compare {test : Test H} (sound : Sound S.R test)
    (d : Plan S.R T x y) (formed : CtxFormed S.R Γ)
    (left : Typed S.R Γ x T) (right : Typed S.R Γ y T) :
    (d.all test Γ → Equal S.R Γ x y T) ∧
    (Equal S.R Γ x y T → d.all (Equal S.R) Γ) := by
  induction d with
  | stop => exact ⟨sound formed left right,id⟩
  | @function n A f g B d ih =>
    have extend : CtxFormed S.R (.snoc Γ A) :=
      .snoc formed (Typed.isType (S := S) left formed).pi_parts.1
    obtain ⟨yes,back⟩ := ih extend (fresh left) (fresh right)
    exact ⟨fun h => .etaPi left right (yes h),fun h => back (fresh_eq h)⟩
  | @pair n A p q B l r ihl ihr =>
    obtain ⟨_,u,hu,family⟩ := (Typed.isType (S := S) left formed).sigma_parts
    obtain ⟨first,read⟩ := ihl formed (.fstElim left) (.fstElim right)
    have rest (e : Equal S.R Γ (.fst p) (.fst q) A) :=
      ihr formed (.sndElim left)
        (Typed.convType (.sndElim right)
          (TypeEq.of_instantiateEq family hu (.fstElim left) e).symm)
    constructor
    · rintro ⟨h,k⟩
      have e := first h
      exact .etaSigma left right e ((rest e).1 k)
    · intro same
      exact ⟨read (.fstCong same),(rest (.fstCong same)).2 (.sndCong same)⟩
  | @reduce n T U x y a b ty r s later ih =>
    obtain ⟨u,hu,well⟩ := Typed.isType (S := S) left formed
    have conv : TypeEq S.R Γ T U :=
      ⟨u,hu,(Reduces.preserve facts roots heads formed ty well).2⟩
    obtain ⟨ta,ea⟩ := Reduces.preserve facts roots heads formed r left
    obtain ⟨tb,eb⟩ := Reduces.preserve facts roots heads formed s right
    obtain ⟨yes,back⟩ := ih formed (Typed.convType ta conv) (Typed.convType tb conv)
    exact ⟨fun h => .trans ea (.trans (Equal.convType (yes h) conv.symm) (.symm eb)),
      fun h => back (Equal.convType (.trans (.symm ea) (.trans h eb)) conv)⟩


theorem exact_iff (d : Plan S.R T x y) (formed : CtxFormed S.R Γ)
    (left : Typed S.R Γ x T) (right : Typed S.R Γ y T) :
    d.all (Equal S.R) Γ ↔ Equal S.R Γ x y T :=
  let both := compare facts roots heads (test := Equal S.R)
    (fun _ _ _ e => e) d formed left right
  ⟨both.1,both.2⟩

theorem independent (d e : Plan S.R T x y) (formed : CtxFormed S.R Γ)
    (left : Typed S.R Γ x T) (right : Typed S.R Γ y T) :
    d.all (Equal S.R) Γ ↔ e.all (Equal S.R) Γ :=
  (exact_iff facts roots heads d formed left right).trans
    (exact_iff facts roots heads e formed left right).symm

/-- At opaque leaves use a common reduct, including the zero-step
syntactic test, or a successful bounded conversion. -/
def Leaf (R : Rules H) : Test H := fun Γ x y T =>
  (∃ z, Reduces R x z ∧ Reduces R y z) ∨ Algorithm R (.compare Γ x y T)

variable (algebra : CumulativeAlgebra S.R)
include algebra

theorem leaf_sound : Sound S.R (Leaf S.R) := by
  rintro n Γ x y T wf l r (⟨z,rx,ry⟩ | deriv)
  · exact .trans (Reduces.preserve facts roots heads wf rx l).2
      (.symm (Reduces.preserve facts roots heads wf ry r).2)
  exact Algorithm.sound facts roots heads algebra deriv wf l r


open ExecutableWrittenChecking (SourceContext Agreement)

theorem written {C : SourceContext H n} {a b U : ATm H n}
    (ctx : C.Formed S.R) (carrier : ∃ u, S.R.isUniverse u ∧ ATyped S.R C.erase U (.head u))
    (l : ATyped S.R C.erase a U.erase) (r : ATyped S.R C.erase b U.erase)
    (plan : Plan S.R U.erase a.erase b.erase) (ok : plan.all (Leaf S.R) C.erase) :
    Agreement S.R C a b U :=
  ⟨ctx,carrier,l,r,(compare facts roots heads (leaf_sound facts roots heads algebra)
    plan ctx.erase l.erase r.erase).1 ok⟩

omit algebra in
/-- The reflexivity rule can use independent tests at the left
and right endpoints. A neutral identity proof is not a reflexivity
introduction and gives no such comparisons. -/
theorem introduce_iff {z : Tm H n} (l : Plan S.R A z x) (r : Plan S.R A z y)
    (formed : CtxFormed S.R Γ) (tz : Typed S.R Γ z A)
    (tx : Typed S.R Γ x A) (ty : Typed S.R Γ y A) :
    Typed S.R Γ (.refl z) (.id A x y) ↔
      l.all (Equal S.R) Γ ∧ r.all (Equal S.R) Γ := by
  rw [exact_iff facts roots heads l formed tz tx, exact_iff facts roots heads r formed tz ty]
  constructor
  · intro proof
    obtain ⟨B,tz',le⟩ := Typed.generation proof
    have equality := TypeLe.id_eq facts le (Typed.isType proof formed) formed
    obtain ⟨e,ex,ey⟩ := TypeEq.id_injective facts equality formed
    exact ⟨Equal.convType ex e,Equal.convType ey e⟩
  · rintro ⟨ex,ey⟩
    obtain ⟨u,hu,tA⟩ := Typed.isType tz formed
    exact .conv (.reflIntro tz) (.idCong (.refl tA) hu ex ey) hu


/-- Aligned application spines. Each checked argument comes with
its own comparison plan. The remaining product is opened at the
actual left input; no type is synthesized from a bare lambda. -/
inductive Shared (R : Rules H) (Γ : Ctx H n) : Tm H n → Tm H n → Tm H n → Prop where
  | start {f T} : Typed R Γ f T → Shared R Γ f f T
  | next {f g x y T A} {B : Tm H (n+1)} (d : Plan R A x y) :
      Shared R Γ f g T → Reduces R T (.pi A B) →
      Typed R Γ x A → Typed R Γ y A → d.all (Leaf R) Γ →
      Shared R Γ (.app f x) (.app g y) (inst0 x B)

theorem shared {f g : Tm H n} (call : Shared S.R Γ f g T) (formed : CtxFormed S.R Γ) :
    Equal S.R Γ f g T := by
  induction call with
  | start head => exact .refl head
  | next plan _ expose tx ty ok ih =>
    obtain ⟨u,hu,carrier⟩ := Typed.isType (Equal.typed ih formed).1 formed
    have e := (Reduces.preserve facts roots heads formed expose carrier).2
    have arg := (compare facts roots heads (leaf_sound facts roots heads algebra)
      plan formed tx ty).1 ok
    exact .appCong (Equal.convType ih ⟨u,hu,e⟩) arg


theorem call_at {f g U : Tm H n} (call : Shared S.R Γ f g T) (formed : CtxFormed S.R Γ)
    (usable : TypeLe S.R Γ T U) : Equal S.R Γ f g U :=
  Equal.subsume (shared facts roots heads algebra call formed) usable

theorem family {f g : Tm H n} {u : H} (call : Shared S.R Γ f g T)
    (formed : CtxFormed S.R Γ) (level : S.R.isUniverse u)
    (opens : Reduces S.R T (.head u)) : TypeEq S.R Γ f g := by
  have same := shared facts roots heads algebra call formed
  obtain ⟨v,hv,carrier⟩ := Typed.isType (Equal.typed same formed).1 formed
  have step := (Reduces.preserve facts roots heads formed opens carrier).2
  exact ⟨u,level,Equal.convType same ⟨v,hv,step⟩⟩


section Execute

variable [DecidableEq H]

/-- A strategy can request an eta step at the exposed carrier. A
declined step leaves a comparison, never a proof of inequality. -/
abbrev Strategy (H : Type) := ∀ {n}, Tm H n → Tm H n → Tm H n → Bool

def introductions : Strategy H := fun _ a b =>
  match a, b with
  | .lam _, _ | _, .lam _ | .pair _ _, _ | _, .pair _ _ => true
  | _, _ => false

def branch (policy : Strategy H)
    (recur : ∀ {n}, (T x y : Tm H n) → Plan R T x y)
    (T x y : Tm H n) : Plan R T x y :=
  if policy T x y then
    match T with
    | .pi _ B => .function (recur B (atVar x) (atVar y))
    | .sigma A B => .pair (recur A (.fst x) (.fst y))
        (recur (inst0 (.fst x) B) (.snd x) (.snd y))
    | _ => .stop
  else .stop

def prepare (R : Rules H) (reduce : ExecutableReduction.Reducer R)
    (policy : Strategy H) (fuel : Nat) :
    Nat → {n : Nat} → (T x y : Tm H n) → Plan R T x y
  | 0,_,_,_,_ => .stop
  | depth+1,_,T,x,y =>
    if x = y then .stop else
    match reduce fuel T, reduce fuel x, reduce fuel y with
    | some t, some a, some b =>
      .reduce t.property a.property b.property
        (branch policy (prepare R reduce policy fuel depth) t.val a.val b.val)
    | _,_,_ => .stop


def run (R : Rules H) [DecidableRel R.headEq] [∀ h, Decidable (R.isUniverse h)]
    (reduce : ExecutableReduction.Reducer R) (fuel : Nat) :
    {n : Nat} → {T x y : Tm H n} → (d : Plan R T x y) → (Γ : Ctx H n) →
      Option (PLift (d.all (Leaf R) Γ))
  | _,T,x,y,.stop,Γ => do
    if eq : x = y then
      return ⟨Or.inl ⟨x,.refl,eq ▸ Relation.ReflTransGen.refl⟩⟩
    let cert ← ExecutableConversion.compare R reduce fuel Γ x y T
    return ⟨Or.inr cert.down⟩
  | _,_,_,_,.reduce _ _ _ d,Γ => run R reduce fuel d Γ
  | _,.pi A _,_,_,.function d,Γ => run R reduce fuel d (.snoc Γ A)
  | _,_,_,_,.pair d e,Γ => do
    let l ← run R reduce fuel d Γ
    let r ← run R reduce fuel e Γ
    return ⟨l.down,r.down⟩


/-- The comparison plan is chosen only after both source judgments
are checked. Unsuccessful planning or leaf checking adds no equality. -/
def check (S : Setting H L) [DecidableRel S.R.headEq]
    [∀ h, Decidable (S.R.isUniverse h)] [DecidableRel S.R.cumulative]
    (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (algebra : CumulativeAlgebra S.R)
    (declared : DeclaredTypesFormed S.R) (choices : ExecutableChecking.HeadChoices S.R)
    (reduce : ExecutableReduction.Reducer S.R) (policy : Strategy H)
    (fuel depth : Nat) (C : SourceContext H n) (x y T : ATm H n) :
    Option (PLift (Agreement S.R C x y T)) := do
  let l ← ExecutableWrittenChecking.sourceJudgment S facts roots heads algebra
    declared choices reduce fuel C x T
  have good := l.contextChecked.erase
  have ty : IsType S.R C.erase T.erase :=
    ⟨l.expectedUniverse,l.expectedIsUniverse,l.expectedChecked.erase⟩
  let r ← ExecutableWrittenChecking.check S facts roots heads algebra declared choices
    reduce fuel C.erase good y T.erase ty
  let d := prepare S.R reduce policy fuel depth T.erase x.erase y.erase
  let ok ← run S.R reduce fuel d C.erase
  return ⟨written facts roots heads algebra l.contextChecked
    ⟨l.expectedUniverse,l.expectedIsUniverse,l.expectedChecked⟩ l.termChecked r.down d ok.down⟩

end Execute

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ComparisonPlan
