module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenChecking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NeutralArguments

/-!
# Comparing applications before erasing written domains

Two calls can share a synthesized operator type. Each new pair of
arguments is checked at its actual domain. The type seen next is
opened at the left argument. The same choice is needed after a second
projection. The right term must therefore be transported at each step.

The erased comparison has no premise for checking a written domain.
Recover those premises from the original typings and the least type of
each preceding pair of functions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenChecking

open Mettapedia.TypeTheory.UniverseLevel (LevelOrder)

variable {H L : Type} [LevelOrder L] {S : Setting H L} {R : Rules H} {n : ℕ}
    {Γ : Ctx H n} {x y : ATm H n} {T U X Y : Tm H n}

inductive CommonCall (R : Rules H) (Γ : Ctx H n) : ATm H n → ATm H n → Tm H n → Prop where
  | operator {f T} : Read R .synth Γ f T → CommonCall R Γ f f T
  | input {f g x y T A B} :
      CommonCall R Γ f g T → Reduces R T (.pi A B) →
      Read R .check Γ x A → Read R .check Γ y A →
      Algorithm R (.compare Γ x.erase y.erase A) →
      CommonCall R Γ (.app f x) (.app g y) (inst0 x.erase B)
  | first {p q T A B} :
      CommonCall R Γ p q T → Reduces R T (.sigma A B) → CommonCall R Γ (.fst p) (.fst q) A
  | second {p q T A B} :
      CommonCall R Γ p q T → Reduces R T (.sigma A B) →
      CommonCall R Γ (.snd p) (.snd q) (inst0 (.fst p.erase) B)

theorem Directed.rename {mode : Mode} (shape : Directed mode x) {m : ℕ} (ρ : Ren n m) :
    Directed mode (ATm.rename ρ x) := by
  induction shape generalizing m with
  | var i => exact .var (ρ i)
  | const k => exact .const k
  | head h => exact .head h
  | pi _ _ i j => exact .pi (i ρ) (j (liftRen ρ))
  | sigma _ _ i j => exact .sigma (i ρ) (j (liftRen ρ))
  | id _ _ _ i j k => exact .id (i ρ) (j ρ) (k ρ)
  | lam _ _ i j => exact .lam (i ρ) (j (liftRen ρ))
  | app _ _ i j => exact .app (i ρ) (j ρ)
  | bareApp _ _ i j => exact .bareApp (i ρ) (j (liftRen ρ))
  | fst _ i => exact .fst (i ρ)
  | snd _ i => exact .snd (i ρ)
  | bare _ i => exact .bare (i (liftRen ρ))
  | written _ _ i j => exact .written (i ρ) (j (liftRen ρ))
  | tuple _ _ i j => exact .tuple (i ρ) (j ρ)
  | path _ i => exact .path (i ρ)
  | use _ i => exact .use (i ρ)

namespace CommonCall

theorem left (d : CommonCall R Γ x y T) : Read R .synth Γ x T := by
  induction d with
  | operator f => exact f
  | input _ red a _ _ ih => exact .app ih red a
  | first _ red ih => exact .fst ih red
  | second _ red ih => exact .snd ih red

variable (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (algebra : CumulativeAlgebra S.R)
    (declared : DeclaredTypesFormed S.R)

include facts roots heads in
private theorem expose (wf : CtxFormed S.R Γ) (e : AEqual S.R Γ x y T)
    (red : Reduces S.R T U) : AEqual S.R Γ x y U := by
  have move := Reduces.typeEq facts roots heads wf red (Typed.isType e.1.erase wf)
  exact ⟨ATyped.convTypeEq e.1 move, ATyped.convTypeEq e.2.1 move,
    Equal.convType e.2.2 move⟩

include facts roots heads algebra declared in
theorem sound (wf : CtxFormed S.R Γ) (d : CommonCall S.R Γ x y T) :
    AEqual S.R Γ x y T := by
  induction d with
  | operator f => exact AEqual.refl (Read.sound facts roots heads algebra declared f wf)
  | input _ red a b test ih =>
    obtain ⟨f,g,fg⟩ := expose facts roots heads wf ih red
    obtain ⟨dom,_,hv,fam⟩ := (Typed.isType f.erase wf).pi_parts
    have ta := Read.sound facts roots heads algebra declared a wf dom
    have tb := Read.sound facts roots heads algebra declared b wf dom
    have eq := Algorithm.sound facts roots heads algebra test wf ta.erase tb.erase
    have move := TypeEq.of_instantiateEq fam hv ta.erase eq
    exact ⟨.appElim f ta, ATyped.convTypeEq (.appElim g tb) move.symm, .appCong fg eq⟩
  | first _ red ih =>
    obtain ⟨p,q,e⟩ := expose facts roots heads wf ih red
    exact ⟨.fstElim p,.fstElim q,.fstCong e⟩
  | second _ red ih =>
    obtain ⟨p,q,e⟩ := expose facts roots heads wf ih red
    obtain ⟨_,_,hv,fam⟩ := (Typed.isType p.erase wf).sigma_parts
    have move := TypeEq.of_instantiateEq fam hv (.fstElim p.erase) (.fstCong e)
    exact ⟨.sndElim p, ATyped.convTypeEq (.sndElim q) move.symm, .sndCong e⟩

variable (headsTyped : ∀ {h u v : H}, S.R.headTyping h u → S.R.headTyping h v → u = v)
    (complete : AlgorithmicComplete S.R S.roles)

include facts roots heads algebra headsTyped complete in
/-- The neutral algorithm only sees the erased argument. If its result
is to be shared, recover the original annotation at the domain it
assigned to this occurrence, including when synthesis used a larger
function type. -/
theorem recover (wf : CtxFormed S.R Γ)
    (dx : Directed .synth x) (dy : Directed .synth y)
    (tx : ATyped S.R Γ x X) (ty : ATyped S.R Γ y Y)
    (run : Algorithm S.R (.neutral Γ x.erase y.erase U)) :
    CommonCall S.R Γ x y U := by
  induction x with
  | var i =>
    cases y <;> simp only [ATm.erase] at run <;> cases run
    exact .operator (.var _)
  | const c =>
    cases y <;> simp only [ATm.erase] at run <;> cases run
    exact .operator (.const (by assumption))
  | app f a ih _ =>
    cases y <;> simp only [ATm.erase] at run <;> cases run
    rename_i red prev test
    obtain ⟨_,_,tf,ta,_⟩ := ATyped.generation tx
    obtain ⟨_,_,tg,tb,_⟩ := ATyped.generation ty
    obtain ⟨tV,_,_,pf,pg⟩ := Algorithm.sound facts roots heads algebra prev wf tf.erase tg.erase
    obtain ⟨_,hu,formed⟩ := Typed.isType tV wf
    obtain ⟨_,eV⟩ := Reduces.preserve facts roots heads wf red formed
    have da := (TypeLe.pi_parts_of_equal facts wf hu eV (pf tf.erase)
      (Typed.isType tf.erase wf)).1
    have db := (TypeLe.pi_parts_of_equal facts wf hu eV (pg tg.erase)
      (Typed.isType tg.erase wf)).1
    cases dx with
    | bareApp =>
      simp only [ATm.erase] at prev
      cases prev
    | app df ax =>
      cases dy with
      | bareApp =>
        simp only [ATm.erase] at prev
        generalize f.erase = z at prev
        cases prev
      | app dg by' =>
        exact .input (ih wf df dg tf tg prev) red
          (Directed.joint facts algebra headsTyped complete ax wf (ATyped.convTypeEq ta da.symm))
          (Directed.joint facts algebra headsTyped complete by' wf (ATyped.convTypeEq tb db.symm))
          test
  | fst p ih =>
    cases y <;> simp only [ATm.erase] at run <;> cases run
    rename_i prev red
    obtain ⟨_,_,tp,_⟩ := ATyped.generation tx
    obtain ⟨_,_,tq,_⟩ := ATyped.generation ty
    cases dx with
    | fst dp =>
      cases dy with
      | fst dq => exact .first (ih wf dp dq tp tq prev) red
  | snd p ih =>
    cases y <;> simp only [ATm.erase] at run <;> cases run
    rename_i red prev
    obtain ⟨_,_,tp,_⟩ := ATyped.generation tx
    obtain ⟨_,_,tq,_⟩ := ATyped.generation ty
    cases dx with
    | snd dp =>
      cases dy with
      | snd dq => exact .second (ih wf dp dq tp tq prev) red
  | _ => simp only [ATm.erase] at run; cases run

/-- Inspect only function and projection positions. A bare or annotated
lambda can synthesize in an application but cannot head a neutral one. -/
def root : ATm H n → Option (Fin n ⊕ DeclName)
  | .var i => some (.inl i)
  | .const c => some (.inr c)
  | .app f _ | .fst f | .snd f => root f
  | _ => none

theorem same_root (d : CommonCall R Γ x y T) : root x = root y := by
  induction d with
  | operator => rfl
  | input _ _ _ _ _ ih | first _ _ ih | second _ _ ih => exact ih

include facts roots heads algebra declared complete in
private theorem self (wf : CtxFormed S.R Γ) (read : Read S.R .synth Γ x T)
    (start : (root x).isSome) : Algorithm S.R (.neutral Γ x.erase x.erase T) := by
  induction x with
  | var i =>
    cases read
    exact .var i
  | const c =>
    cases read with
    | const h => exact .const h
  | app f a ih _ =>
    cases read with
    | bareApp => contradiction
    | app fn red arg =>
      have t := follow facts roots heads wf (Read.sound facts roots heads algebra declared fn wf) red
      have ta := Read.sound facts roots heads algebra declared arg wf (Typed.isType t.erase wf).pi_parts.1
      exact .app (ih wf fn start) red (Algorithmic.refines (complete wf (.refl ta.erase)))
  | fst p ih =>
    cases read with
    | fst op red => exact .fst (ih wf op start) red
  | snd p ih =>
    cases read with
    | snd op red => exact .snd (ih wf op start) red
  | _ => contradiction

include facts roots heads algebra declared complete in
theorem erase (wf : CtxFormed S.R Γ) (d : CommonCall S.R Γ x y U)
    (start : (root x).isSome) : Algorithm S.R (.neutral Γ x.erase y.erase U) := by
  induction d with
  | operator f => exact self facts roots heads algebra declared complete wf f start
  | input _ red _ _ eq ih => exact .app (ih start) red eq
  | first _ red ih => exact .fst (ih start) red
  | second _ red ih => exact .snd (ih start) red

include facts roots heads algebra declared headsTyped complete in
/-- The neutral comparison recovers exactly the written calls at the
same result type. Each input must still pass its own formation check.
Its independently established type may lie above the inferred one. -/
theorem iff_neutral (wf : CtxFormed S.R Γ)
    (start : (root x).isSome) (dx : Directed .synth x) (dy : Directed .synth y) :
    CommonCall S.R Γ x y U ↔
      (∃ X, ATyped S.R Γ x X) ∧ (∃ Y, ATyped S.R Γ y Y) ∧
        Algorithm S.R (.neutral Γ x.erase y.erase U) := by
  constructor
  · intro d
    obtain ⟨left,right,_⟩ := sound facts roots heads algebra declared wf d
    exact ⟨⟨_,left⟩,⟨_,right⟩,erase facts roots heads algebra declared complete wf d start⟩
  · rintro ⟨⟨_,tx⟩,⟨_,ty⟩,run⟩
    exact recover facts roots heads algebra headsTyped complete wf dx dy tx ty run

/-- Compare at the requested type, retaining the type actually assigned
by the left call. The result can be used in a larger universe. -/
def AtResult (R : Rules H) (Γ : Ctx H n) (x y A : ATm H n) (U : Tm H n) : Prop :=
  (∃ u, Classifies R Γ A u) ∧ CommonCall R Γ x y U ∧ BelowAlgorithm R Γ U A.erase

variable {A : ATm H n}

include facts roots heads algebra declared in
theorem AtResult.agree (wf : CtxFormed S.R Γ) (read : AtResult S.R Γ x y A U) :
    (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ A (.head u)) ∧ AEqual S.R Γ x y A.erase := by
  obtain ⟨⟨u,level⟩,call,below⟩ := read
  have ty := classifies facts roots heads algebra declared level wf
  have hu := level.choose_spec.2.2
  have pair := sound facts roots heads algebra declared wf call
  exact ⟨⟨u,hu,ty⟩, pair.subsume (TypeLe.of_below
    (BelowAlgorithm.sound facts roots heads algebra below wf
      (Typed.isType pair.1.erase wf) ⟨u,hu,ty.erase⟩))⟩

include facts roots heads algebra declared headsTyped complete in
theorem result_iff (wf : CtxFormed S.R Γ) (start : (root x).isSome)
    (dx : Directed .synth x) (dy : Directed .synth y) (da : Directed .synth A) :
    AtResult S.R Γ x y A U ↔
      (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ A (.head u)) ∧ AEqual S.R Γ x y A.erase ∧
        Algorithm S.R (.neutral Γ x.erase y.erase U) := by
  constructor
  · intro read
    obtain ⟨ty,pair⟩ := AtResult.agree facts roots heads algebra declared wf read
    exact ⟨ty,pair,erase facts roots heads algebra declared complete wf read.2.1 start⟩
  · rintro ⟨⟨_,hu,ty⟩,⟨tx,ty',_⟩,run⟩
    obtain ⟨_,level,_⟩ := least_level facts algebra headsTyped complete da wf hu ty
    obtain ⟨_,_,_,principal,_⟩ :=
      Algorithm.sound facts roots heads algebra run wf tx.erase ty'.erase
    exact ⟨⟨_,level⟩, recover facts roots heads algebra headsTyped complete wf dx dy tx ty' run,
      Below.algorithm facts algebra complete wf (TypeLe.toBelow (principal tx.erase) ⟨_,hu,ty.erase⟩)⟩

open QuestionTelescope
open NeutralArguments (Compared paired_iff)

include facts roots heads algebra headsTyped complete in
/-- The two whole terms may have been checked at different types. One
delayed sequence, computed on the left, suffices to reconstruct the
written rule at every argument of both terms. -/
theorem of_delayed (wf : CtxFormed S.R Γ)
    (dx : Directed .synth x) (dy : Directed .synth y)
    (tx : ATyped S.R Γ x X) (ty : ATyped S.R Γ y Y)
    {f g : Tm H n} {xs ys ds : List (Tm H n)}
    (lx : x.erase = appSpine f xs) (ly : y.erase = appSpine g ys)
    (base : Algorithmic S.R S.roles (.spines Γ f g T))
    (domains : Delayed (fun t a b => WhRed S.R S.roles t (.pi a b)) (Typed S.R Γ) T ids xs ds U)
    (pairs : Compared S.R S.roles Γ xs ys ds) : CommonCall S.R Γ x y U := by
  have length : xs.length = ys.length := by
    clear domains lx ly
    induction pairs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  apply recover facts roots heads algebra headsTyped complete wf dx dy tx ty
  rw [lx,ly]
  exact Algorithmic.refines
    ((paired_iff facts roots heads algebra wf length).mpr ⟨_,_,base,domains,pairs⟩)

#print axioms result_iff
#print axioms of_delayed

include facts roots heads algebra headsTyped complete in
/-- An extensional comparison of two neutral terms can have opened a
fresh binder. Recover the written calls together in that one extension,
without postulating an inhabitant of a fresh domain. -/
theorem of_agreement (wf : CtxFormed S.R Γ)
    (dx : Directed .synth x) (dy : Directed .synth y) (da : Directed .synth A)
    (nx : Neutral S.roles x.erase) (ny : Neutral S.roles y.erase)
    {u : H} (hu : S.R.isUniverse u) (ta : ATyped S.R Γ A (.head u))
    (eq : AEqual S.R Γ x y A.erase) :
    ∃ (m : ℕ) (Δ : Ctx H m) (ρ : Ren n m) (V : Tm H m),
      CtxFormed S.R Δ ∧ CtxRen Γ Δ ρ ∧ Function.Injective ρ ∧
      AtResult S.R Δ (ATm.rename ρ x) (ATm.rename ρ y) (ATm.rename ρ A) V := by
  obtain ⟨m,Δ,ρ,V,formed,ren,inj,sp⟩ :=
    NeutralArguments.recover (S := S) (complete wf eq.2.2) wf nx ny
  rw [← ATm.erase_rename,← ATm.erase_rename] at sp
  have tx := eq.1.rename ren
  have ty := eq.2.1.rename ren
  have goal : ATyped S.R Δ (ATm.rename ρ A) (.head u) := ta.rename ren
  have run : Algorithm S.R (.neutral Δ (ATm.rename ρ x).erase (ATm.rename ρ y).erase V) :=
    Algorithmic.refines sp
  obtain ⟨_,_,_,principal,_⟩ := Algorithm.sound facts roots heads algebra run formed tx.erase ty.erase
  obtain ⟨_,level,_⟩ := least_level facts algebra headsTyped complete (da.rename ρ) formed hu goal
  refine ⟨m,Δ,ρ,V,formed,ren,inj,⟨_,level⟩,
    recover facts roots heads algebra headsTyped complete formed (dx.rename ρ) (dy.rename ρ) tx ty run,?_⟩
  rw [ATm.erase_rename]
  exact Below.algorithm facts algebra complete formed
    (TypeLe.toBelow (principal tx.erase) (Typed.isType tx.erase formed))

#print axioms of_agreement

end CommonCall

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenChecking
