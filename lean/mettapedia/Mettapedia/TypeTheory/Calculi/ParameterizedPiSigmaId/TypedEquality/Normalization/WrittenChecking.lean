module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Checking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.LocalAgreement
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenChecking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.WrittenInstantiation

/-!
# Bidirectional checking before erasing written domains

A synthesis rule returns a type. An introduction checked at a known
type opens that type, including the actual first component in the
second domain of a pair. A written lambda must also pass formation
and conversion of its own domain. Only the reduction, conversion and
inclusion algorithms and primitive signature lookups are premises.

Synthesis of a pair at a constant fibre and of reflexivity at the
inferred carrier are sound but need not give least types. Separate
the syntactic condition for completeness from the rules for success.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenChecking

open UniverseLevel (LevelOrder)

variable {H L : Type} [LevelOrder L] {R : Rules H} {S : Setting H L}
    {n : ℕ} {Γ : Ctx H n} {x y A : ATm H n} {T E : Tm H n}

inductive Read (R : Rules H) : Mode → {n : ℕ} → Ctx H n → ATm H n → Tm H n → Prop where
  | var {n : ℕ} {Γ : Ctx H n} (i : Fin n) : Read R .synth Γ (.var i) (Γ.lookup i)
  | const {n : ℕ} {Γ : Ctx H n} {k : DeclName} {A : Tm H 0} :
      R.constantType k = some A → Read R .synth Γ (.const k) (liftClosed A)
  | head {n : ℕ} {Γ : Ctx H n} {h u : H} :
      R.headTyping h u → Read R .synth Γ (.head h) (.head u)
  | pi {n : ℕ} {Γ : Ctx H n} {A : ATm H n} {B : ATm H (n+1)}
      {D : Tm H n} {E : Tm H (n+1)} {u v w : H} :
      Read R .synth Γ A D → Reduces R D (.head u) → R.isUniverse u →
      Read R .synth (.snoc Γ A.erase) B E → Reduces R E (.head v) → R.isUniverse v →
      R.join u v w → Read R .synth Γ (.pi A B) (.head w)
  | sigma {n : ℕ} {Γ : Ctx H n} {A : ATm H n} {B : ATm H (n+1)}
      {D : Tm H n} {E : Tm H (n+1)} {u v w : H} :
      Read R .synth Γ A D → Reduces R D (.head u) → R.isUniverse u →
      Read R .synth (.snoc Γ A.erase) B E → Reduces R E (.head v) → R.isUniverse v →
      R.join u v w → Read R .synth Γ (.sigma A B) (.head w)
  | id {n : ℕ} {Γ : Ctx H n} {A a b : ATm H n} {D : Tm H n} {u : H} :
      Read R .synth Γ A D → Reduces R D (.head u) → R.isUniverse u →
      Read R .check Γ a A.erase → Read R .check Γ b A.erase →
      Read R .synth Γ (.id A a b) (.head u)
  | lam {n : ℕ} {Γ : Ctx H n} {W : ATm H n} {b : ATm H (n+1)}
      {D : Tm H n} {B : Tm H (n+1)} {u : H} :
      Read R .synth Γ W D → Reduces R D (.head u) → R.isUniverse u →
      Read R .synth (.snoc Γ W.erase) b B → Read R .synth Γ (.lamTyped W b) (.pi W.erase B)
  | pair {n : ℕ} {Γ : Ctx H n} {a b : ATm H n} {A B : Tm H n} :
      Read R .synth Γ a A → Read R .synth Γ b B →
      Read R .synth Γ (.pair a b) (.sigma A (rename wk B))
  | refl {n : ℕ} {Γ : Ctx H n} {a : ATm H n} {A : Tm H n} :
      Read R .synth Γ a A → Read R .synth Γ (.refl a) (.id A a.erase a.erase)
  | app {n : ℕ} {Γ : Ctx H n} {f a : ATm H n} {F A : Tm H n} {B : Tm H (n+1)} :
      Read R .synth Γ f F → Reduces R F (.pi A B) → Read R .check Γ a A →
      Read R .synth Γ (.app f a) (inst0 a.erase B)
  | bareApp {n : ℕ} {Γ : Ctx H n} {a : ATm H n} {b : ATm H (n+1)}
      {A : Tm H n} {B : Tm H (n+1)} :
      Read R .synth Γ a A → Read R .synth (.snoc Γ A) b B →
      Read R .synth Γ (.app (.lamBare b) a) (inst0 a.erase B)
  | fst {n : ℕ} {Γ : Ctx H n} {p : ATm H n} {C A : Tm H n} {B : Tm H (n+1)} :
      Read R .synth Γ p C → Reduces R C (.sigma A B) → Read R .synth Γ (.fst p) A
  | snd {n : ℕ} {Γ : Ctx H n} {p : ATm H n} {C A : Tm H n} {B : Tm H (n+1)} :
      Read R .synth Γ p C → Reduces R C (.sigma A B) →
      Read R .synth Γ (.snd p) (inst0 (.fst p.erase) B)
  | bare {n : ℕ} {Γ : Ctx H n} {b : ATm H (n+1)} {E A : Tm H n} {B : Tm H (n+1)} :
      Reduces R E (.pi A B) → Read R .check (.snoc Γ A) b B → Read R .check Γ (.lamBare b) E
  | written {n : ℕ} {Γ : Ctx H n} {W : ATm H n} {b : ATm H (n+1)}
      {E D A : Tm H n} {B : Tm H (n+1)} {u : H} :
      Reduces R E (.pi A B) → Read R .synth Γ W D → Reduces R D (.head u) → R.isUniverse u →
      Algorithm R (.types Γ W.erase A) → Read R .check (.snoc Γ A) b B →
      Read R .check Γ (.lamTyped W b) E
  | tuple {n : ℕ} {Γ : Ctx H n} {a b : ATm H n} {E A : Tm H n} {B : Tm H (n+1)} :
      Reduces R E (.sigma A B) → Read R .check Γ a A → Read R .check Γ b (inst0 a.erase B) →
      Read R .check Γ (.pair a b) E
  | path {n : ℕ} {Γ : Ctx H n} {x : ATm H n} {E A a b : Tm H n} :
      Reduces R E (.id A a b) → Read R .check Γ x A →
      Algorithm R (.compare Γ x.erase a A) → Algorithm R (.compare Γ x.erase b A) →
      Read R .check Γ (.refl x) E
  | use {n : ℕ} {Γ : Ctx H n} {x : ATm H n} {T E : Tm H n} :
      Read R .synth Γ x T → BelowAlgorithm R Γ T E → Read R .check Γ x E

def Classifies (R : Rules H) (Γ : Ctx H n) (A : ATm H n) (u : H) :=
  ∃ D, Read R .synth Γ A D ∧ Reduces R D (.head u) ∧ R.isUniverse u

def Accepts (R : Rules H) (Γ : Ctx H n) (x A : ATm H n) :=
  (∃ u, Classifies R Γ A u) ∧ Read R .check Γ x A.erase

def Agrees (R : Rules H) (Γ : Ctx H n) (x y A : ATm H n) :=
  Accepts R Γ x A ∧ Read R .check Γ y A.erase ∧ Algorithm R (.compare Γ x.erase y.erase A.erase)

def Correct (R : Rules H) (mode : Mode) (Γ : Ctx H n) (x : ATm H n) (A : Tm H n) : Prop :=
  match mode with
  | .synth => CtxFormed R Γ → ATyped R Γ x A
  | .check => CtxFormed R Γ → IsType R Γ A → ATyped R Γ x A

section Sound

variable (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (algebra : CumulativeAlgebra S.R) (declared : DeclaredTypesFormed S.R)

include facts roots heads in
theorem follow (wf : CtxFormed S.R Γ) (term : ATyped S.R Γ x T) (red : Reduces S.R T E) :
    ATyped S.R Γ x E :=
  ATyped.convTypeEq term (Reduces.typeEq facts roots heads wf red (Typed.isType term.erase wf))

include facts roots heads algebra declared

theorem Read.sound {mode : Mode} (run : Read S.R mode Γ x T) : Correct S.R mode Γ x T := by
  induction run with
  | var i => exact fun _ => .var i
  | const known =>
    intro _
    obtain ⟨_,u,ty⟩ := declared known
    exact .const known ty u
  | head known => exact fun _ => .headType known
  | pi _ l u _ r v join i j =>
    intro wf
    have d := follow facts roots heads wf (i wf) l
    have ext := CtxFormed.snoc wf ⟨_,u,d.erase⟩
    exact .piForm d u (follow facts roots heads ext (j ext) r) v join
  | sigma _ l u _ r v join i j =>
    intro wf
    have d := follow facts roots heads wf (i wf) l
    have ext := CtxFormed.snoc wf ⟨_,u,d.erase⟩
    exact .sigmaForm d u (follow facts roots heads ext (j ext) r) v join
  | id _ l u _ _ i j k =>
    intro wf
    have d := follow facts roots heads wf (i wf) l
    exact .idForm d u (j wf ⟨_,u,d.erase⟩) (k wf ⟨_,u,d.erase⟩)
  | lam _ l u _ i j =>
    intro wf
    have d := follow facts roots heads wf (i wf) l
    have ext := CtxFormed.snoc wf ⟨_,u,d.erase⟩
    have b := j ext
    obtain ⟨_,v,ty⟩ := Typed.isType b.erase ext
    obtain ⟨_,join⟩ := S.levels.join_exists u v
    exact .lamTyped d u (.refl d.erase) (.piForm d.erase u ty v join) (S.levels.join_level join).1 b
  | pair _ _ i j =>
    intro wf
    have l := i wf
    have r := j wf
    obtain ⟨_,u,a⟩ := Typed.isType l.erase wf
    obtain ⟨_,v,b⟩ := Typed.isType r.erase wf
    obtain ⟨_,join⟩ := S.levels.join_exists u v
    exact .pairIntro (.sigmaForm a u b.weaken v join) (S.levels.join_level join).1 l
      (by rw [inst0_rename_wk]; exact r)
  | refl _ i => exact fun wf => .reflIntro (i wf)
  | app _ step _ i j =>
    intro wf
    have f := follow facts roots heads wf (i wf) step
    exact .appElim f (j wf (Typed.isType f.erase wf).pi_parts.1)
  | bareApp _ _ i j =>
    intro wf
    have arg := i wf
    obtain ⟨_,u,A⟩ := Typed.isType arg.erase wf
    have ext := CtxFormed.snoc wf ⟨_,u,A⟩
    have b := j ext
    obtain ⟨_,v,B⟩ := Typed.isType b.erase ext
    obtain ⟨_,join⟩ := S.levels.join_exists u v
    exact .appElim (.lamBare (.piForm A u B v join) (S.levels.join_level join).1 b) arg
  | fst _ step i => exact fun wf => .fstElim (follow facts roots heads wf (i wf) step)
  | snd _ step i => exact fun wf => .sndElim (follow facts roots heads wf (i wf) step)
  | bare step _ ih =>
    intro wf formed
    have same := Reduces.typeEq facts roots heads wf step formed
    have body := (TypeEq.isType same wf).2
    have ⟨_,u,ty⟩ := body
    exact ATyped.convTypeEq (.lamBare ty u
      (ih (.snoc wf body.pi_parts.1) body.pi_parts.2)) same.symm
  | written step _ read u compare _ i j =>
    intro wf formed
    have same := Reduces.typeEq facts roots heads wf step formed
    have pi := (TypeEq.isType same wf).2
    exact ATyped.convTypeEq (ExecutableWrittenChecking.writtenLambda S facts roots heads algebra wf
      (follow facts roots heads wf (i wf) read) u compare pi
      (j (.snoc wf pi.pi_parts.1) pi.pi_parts.2)) same.symm
  | tuple step _ _ i j =>
    intro wf formed
    have same := Reduces.typeEq facts roots heads wf step formed
    have sig := (TypeEq.isType same wf).2
    have ⟨_,u,ty⟩ := sig
    have l := i wf sig.sigma_parts.1
    obtain ⟨_,v,tail⟩ := sig.sigma_parts.2
    have r := j wf ⟨_,v,tail.substitute (SubstMor.single l.erase)⟩
    exact ATyped.convTypeEq (.pairIntro ty u l r) same.symm
  | path step _ l r i =>
    intro wf formed
    have same := Reduces.typeEq facts roots heads wf step formed
    obtain ⟨_,_,idTy⟩ := (TypeEq.isType same wf).2
    obtain ⟨_,dom,u,left,right,_⟩ := idTy.generation
    have t := i wf ⟨_,u,dom⟩
    have a := Algorithm.sound facts roots heads algebra l wf t.erase left
    have b := Algorithm.sound facts roots heads algebra r wf t.erase right
    exact ATyped.convTypeEq (ATyped.convTypeEq (.reflIntro t)
      ⟨_,u,.idCong (.refl dom) u a b⟩) same.symm
  | use _ below ih =>
    intro wf formed
    have inferred := ih wf
    exact .sub inferred (BelowAlgorithm.sound facts roots heads algebra below wf
      (Typed.isType inferred.erase wf) formed)

theorem classifies {u : H} (run : Classifies S.R Γ A u) (wf : CtxFormed S.R Γ) :
    ATyped S.R Γ A (.head u) := by
  obtain ⟨_,s,red,_⟩ := run
  exact follow facts roots heads wf (Read.sound facts roots heads algebra declared s wf) red

theorem accepts (run : Accepts S.R Γ x A) (wf : CtxFormed S.R Γ) :
    (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ A (.head u)) ∧ ATyped S.R Γ x A.erase := by
  obtain ⟨⟨u,reading⟩,term⟩ := run
  have ty := classifies facts roots heads algebra declared reading wf
  have level := reading.choose_spec.2.2
  exact ⟨⟨u,level,ty⟩,Read.sound facts roots heads algebra declared term wf ⟨_,level,ty.erase⟩⟩

theorem agrees (run : Agrees S.R Γ x y A) (wf : CtxFormed S.R Γ) :
    (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ A (.head u)) ∧ AEqual S.R Γ x y A.erase := by
  obtain ⟨yes,right,comp⟩ := run
  obtain ⟨ty,l⟩ := accepts facts roots heads algebra declared yes wf
  obtain ⟨u,level,dom⟩ := ty
  have r := Read.sound facts roots heads algebra declared right wf ⟨_,level,dom.erase⟩
  exact ⟨⟨u,level,dom⟩,l,r,Algorithm.sound facts roots heads algebra comp wf l.erase r.erase⟩

end Sound

/-- Terms for which synthesis is guaranteed to have a least result
if any type exists. A function with a written domain can synthesize
without waiting for an operand. An inferred pair or reflexivity proof
only has the corresponding guarantee in checking position. -/
inductive Directed : Mode → {n : ℕ} → ATm H n → Prop where
  | var {n : ℕ} (i : Fin n) : Directed .synth (.var i)
  | const {n : ℕ} (k : DeclName) : Directed .synth (n := n) (.const k)
  | head {n : ℕ} (h : H) : Directed .synth (n := n) (.head h)
  | pi {n : ℕ} {a : ATm H n} {b : ATm H (n+1)} :
      Directed .synth a → Directed .synth b → Directed .synth (.pi a b)
  | sigma {n : ℕ} {a : ATm H n} {b : ATm H (n+1)} :
      Directed .synth a → Directed .synth b → Directed .synth (.sigma a b)
  | id {n : ℕ} {A a b : ATm H n} :
      Directed .synth A → Directed .check a → Directed .check b → Directed .synth (.id A a b)
  | lam {n : ℕ} {w : ATm H n} {b : ATm H (n+1)} :
      Directed .synth w → Directed .synth b → Directed .synth (.lamTyped w b)
  | app {n : ℕ} {f a : ATm H n} :
      Directed .synth f → Directed .check a → Directed .synth (.app f a)
  | bareApp {n : ℕ} {a : ATm H n} {b : ATm H (n+1)} :
      Directed .synth a → Directed .synth b → Directed .synth (.app (.lamBare b) a)
  | fst {n : ℕ} {p : ATm H n} : Directed .synth p → Directed .synth (.fst p)
  | snd {n : ℕ} {p : ATm H n} : Directed .synth p → Directed .synth (.snd p)
  | bare {n : ℕ} {b : ATm H (n+1)} :
      Directed .check b → Directed .check (.lamBare b)
  | written {n : ℕ} {w : ATm H n} {b : ATm H (n+1)} :
      Directed .synth w → Directed .check b → Directed .check (.lamTyped w b)
  | tuple {n : ℕ} {a b : ATm H n} :
      Directed .check a → Directed .check b → Directed .check (.pair a b)
  | path {n : ℕ} {a : ATm H n} : Directed .check a → Directed .check (.refl a)
  | use {n : ℕ} {a : ATm H n} : Directed .synth a → Directed .check a

structure Principal (R : Rules H) (Γ : Ctx H n) (x : ATm H n) (T : Tm H n) : Prop where
  run : Read R .synth Γ x T
  typed : ATyped R Γ x T
  least : ∀ {U}, ATyped R Γ x U → TypeLe R Γ T U

def Complete (R : Rules H) (mode : Mode) (Γ : Ctx H n) (x : ATm H n) (T : Tm H n) : Prop :=
  match mode with
  | .synth => ∃ D, Principal R Γ x D
  | .check => Read R .check Γ x T

theorem narrow {D B : Tm H n} {t : ATm H (n+1)} {U : Tm H (n+1)}
    (typed : ATyped R (.snoc Γ D) t U) (le : Below R Γ B D) :
    ATyped R (.snoc Γ B) t U := by
  have move := typed.through (SubstMor.ctxBelow le)
  change ATyped R (.snoc Γ B) (ATm.subst ATm.ids t) (subst ids U) at move
  simpa only [ATm.subst_ids,subst_ids] using move

section Completeness

variable (facts : FormFacts S.R S.roles) (algebra : CumulativeAlgebra S.R)
    (headsTyped : ∀ {h u v : H}, S.R.headTyping h u → S.R.headTyping h v → u = v)
    (complete : AlgorithmicComplete S.R S.roles)

include facts in
theorem Principal.universe (wf : CtxFormed S.R Γ) (p : Principal S.R Γ x T)
    {u : H} (hu : S.R.isUniverse u) (typing : ATyped S.R Γ x (.head u)) :
    ∃ v, RedTy S.R S.roles Γ T (.head v) ∧ S.R.isUniverse v := by
  obtain ⟨_,hv,e,_⟩ := Below.universe_target facts
    (TypeLe.toBelow (p.least typing) (universe_type hu)) wf hu (IsType.refl (universe_type hu))
  exact IsType.universe_whnf facts wf (Typed.isType p.typed.erase wf) hv e

include facts in
theorem Principal.product (wf : CtxFormed S.R Γ) (p : Principal S.R Γ x T)
    {D : Tm H n} {B : Tm H (n+1)} (typed : ATyped S.R Γ x (.pi D B)) :
    ∃ A C, RedTy S.R S.roles Γ T (.pi A C) ∧ TypeEq S.R Γ A D := by
  have pi := Typed.isType typed.erase wf
  obtain ⟨U,V,eq,same,_⟩ := Below.pi_inv facts (TypeLe.toBelow (p.least typed) pi) wf (IsType.refl pi)
  rcases IsType.pi_or facts wf (Typed.isType p.typed.erase wf) with ⟨A,C,red⟩ | impossible
  · have dom := (TypeEq.pi_injective facts (TypeEq.trans S.levels red.typeEq.symm eq) wf).1
    exact ⟨A,C,red,TypeEq.trans S.levels dom same⟩
  · exact (impossible _ _ eq).elim

include facts in
theorem Principal.sum (wf : CtxFormed S.R Γ) (p : Principal S.R Γ x T)
    {D : Tm H n} {B : Tm H (n+1)} (typed : ATyped S.R Γ x (.sigma D B)) :
    ∃ A C, RedTy S.R S.roles Γ T (.sigma A C) := by
  have sig := Typed.isType typed.erase wf
  obtain ⟨_,_,eq,_,_⟩ := Below.sigma_inv facts (TypeLe.toBelow (p.least typed) sig) wf (IsType.refl sig)
  rcases IsType.sigma_or facts wf (Typed.isType p.typed.erase wf) with ⟨A,C,red⟩ | impossible
  · exact ⟨A,C,red⟩
  · exact (impossible _ _ eq).elim

include facts in
private theorem pi_target {D : Tm H n} {B : Tm H (n+1)}
    (wf : CtxFormed S.R Γ) (tt : IsType S.R Γ T)
    (pi : IsType S.R Γ (.pi D B)) (le : TypeLe S.R Γ (.pi D B) T) :
    ∃ A C, RedTy S.R S.roles Γ T (.pi A C) := by
  obtain ⟨_,_,eq,_,_⟩ := Below.pi_source facts (TypeLe.toBelow le tt) wf (IsType.refl pi)
  rcases IsType.pi_or facts wf tt with ⟨_,_,red⟩ | impossible
  · exact ⟨_,_,red⟩
  · exact (impossible _ _ eq).elim

include facts algebra headsTyped complete

/-- All recursive premises follow the written syntax and the current
mode. In particular a body checked under a written domain uses the
actual domain of the requested product. -/
theorem Directed.joint {mode : Mode} (shape : Directed mode x) :
    ∀ {Γ : Ctx H n} {T}, CtxFormed S.R Γ → ATyped S.R Γ x T → Complete S.R mode Γ x T := by
  induction shape with
  | var i =>
    intro Γ _ _ _
    exact ⟨_,.var i,.var i,fun h => h.generation⟩
  | const k =>
    intro Γ _ _ typed
    obtain ⟨_,_,decl,dom,hu,_⟩ := typed.generation
    refine ⟨_,.const decl,.const decl dom hu,fun other => ?_⟩
    obtain ⟨_,_,same,_,_,le⟩ := other.generation
    rw [decl] at same
    cases same
    exact le
  | head h =>
    intro Γ _ _ typed
    obtain ⟨_,known,_⟩ := typed.generation
    refine ⟨_,.head known,.headType known,fun other => ?_⟩
    obtain ⟨_,same,le⟩ := other.generation
    obtain rfl := headsTyped known same
    exact le
  | pi _ _ i j =>
    intro Γ _ wf typed
    obtain ⟨_,_,_,a,ha,b,hb,_,_⟩ := typed.generation
    obtain ⟨_,p⟩ := i wf a
    have ext := CtxFormed.snoc wf ⟨_,ha,a.erase⟩
    obtain ⟨_,q⟩ := j ext b
    obtain ⟨_,da,u⟩ := Principal.universe facts wf p ha a
    obtain ⟨_,db,v⟩ := Principal.universe facts ext q hb b
    obtain ⟨_,join⟩ := S.levels.join_exists u v
    refine ⟨_,.pi p.run da.red.reduces u q.run db.red.reduces v join,
      .piForm (ATyped.convTypeEq p.typed da.typeEq) u (ATyped.convTypeEq q.typed db.typeEq) v join,?_⟩
    intro X other
    obtain ⟨_,_,_,a',_,b',_,join',le⟩ := other.generation
    have ca := TypeLe.cumulative_of_heads facts algebra wf (p.least a') u da.typeEq rfl
    have cb := TypeLe.cumulative_of_heads facts algebra ext (q.least b') v db.typeEq rfl
    obtain ⟨l,r⟩ := S.levels.join_upper join'
    exact .cumul (algebra.join_least join (algebra.trans ca l) (algebra.trans cb r)) le
  | sigma _ _ i j =>
    intro Γ _ wf typed
    obtain ⟨_,_,_,a,ha,b,hb,_,_⟩ := typed.generation
    obtain ⟨_,p⟩ := i wf a
    have ext := CtxFormed.snoc wf ⟨_,ha,a.erase⟩
    obtain ⟨_,q⟩ := j ext b
    obtain ⟨_,da,u⟩ := Principal.universe facts wf p ha a
    obtain ⟨_,db,v⟩ := Principal.universe facts ext q hb b
    obtain ⟨_,join⟩ := S.levels.join_exists u v
    refine ⟨_,.sigma p.run da.red.reduces u q.run db.red.reduces v join,
      .sigmaForm (ATyped.convTypeEq p.typed da.typeEq) u (ATyped.convTypeEq q.typed db.typeEq) v join,?_⟩
    intro X other
    obtain ⟨_,_,_,a',_,b',_,join',le⟩ := other.generation
    have ca := TypeLe.cumulative_of_heads facts algebra wf (p.least a') u da.typeEq rfl
    have cb := TypeLe.cumulative_of_heads facts algebra ext (q.least b') v db.typeEq rfl
    obtain ⟨l,r⟩ := S.levels.join_upper join'
    exact .cumul (algebra.join_least join (algebra.trans ca l) (algebra.trans cb r)) le
  | id _ _ _ i j k =>
    intro Γ _ wf typed
    obtain ⟨_,a,ha,l,r,_⟩ := typed.generation
    obtain ⟨_,p⟩ := i wf a
    obtain ⟨_,da,u⟩ := Principal.universe facts wf p ha a
    refine ⟨_,.id p.run da.red.reduces u (j wf l) (k wf r),
      .idForm (ATyped.convTypeEq p.typed da.typeEq) u l r,?_⟩
    intro _ other
    obtain ⟨_,a',_,_,_,le⟩ := other.generation
    exact .cumul (TypeLe.cumulative_of_heads facts algebra wf (p.least a') u da.typeEq rfl) le
  | lam _ _ i j =>
    intro Γ _ wf typed
    obtain ⟨_,_,_,_,W,hW,e,_,_,b,_⟩ := typed.generation
    obtain ⟨_,p⟩ := i wf W
    obtain ⟨_,d,u⟩ := Principal.universe facts wf p hW W
    have ext := CtxFormed.snoc wf ⟨_,hW,W.erase⟩
    obtain ⟨_,q⟩ := j ext (ATyped.ctxConv b (TypeEq.symm ⟨_,hW,e⟩))
    obtain ⟨_,v,cod⟩ := Typed.isType q.typed.erase ext
    obtain ⟨_,join⟩ := S.levels.join_exists hW v
    have pi := Derivable.piForm W.erase hW cod v join
    have lvl := (S.levels.join_level join).1
    refine ⟨_,.lam p.run d.red.reduces u q.run,.lamTyped W hW (.refl W.erase) pi lvl q.typed,?_⟩
    intro _ other
    obtain ⟨_,_,_,_,_,hv,same,ty,hu,body,le⟩ := other.generation
    have value := ATyped.ctxConv body (TypeEq.symm ⟨_,hv,same⟩)
    have less := TypeLe.toBelow (q.least value) (Typed.isType value.erase ext)
    exact .sub (.subPi pi lvl ty hu same hv less) le
  | app _ _ i j =>
    intro Γ _ wf typed
    obtain ⟨_,_,f,a,_⟩ := typed.generation
    obtain ⟨_,p⟩ := i wf f
    obtain ⟨_,_,red,eq⟩ := Principal.product facts wf p f
    have arg := ATyped.convTypeEq a eq.symm
    refine ⟨_,.app p.run red.red.reduces (j wf arg),.appElim (ATyped.convTypeEq p.typed red.typeEq) arg,?_⟩
    intro _ other
    obtain ⟨_,_,f',_,le⟩ := other.generation
    have below := (TypeLe.pi_parts facts (TypeLe.trans red.typeEq.symm.toLe (p.least f'))
      (Typed.isType f'.erase wf) wf).2
    exact .sub (Derivable.substitutes below (SubstMor.single arg.erase)) le
  | bareApp _ _ i j =>
    intro Γ _ wf typed
    obtain ⟨_,_,f,a,_⟩ := typed.generation
    obtain ⟨_,p⟩ := i wf a
    have dom := Typed.isType p.typed.erase wf
    have ext := CtxFormed.snoc wf dom
    have b := ATyped.lamBare_inv facts f wf
    have small := TypeLe.toBelow (p.least a) (Typed.isType a.erase wf)
    obtain ⟨_,q⟩ := j ext (narrow b small)
    obtain ⟨_,u,d⟩ := dom
    obtain ⟨_,v,cod⟩ := Typed.isType q.typed.erase ext
    obtain ⟨_,join⟩ := S.levels.join_exists u v
    refine ⟨_,.bareApp p.run q.run,
      .appElim (.lamBare (.piForm d u cod v join) (S.levels.join_level join).1 q.typed) p.typed,?_⟩
    intro _ other
    obtain ⟨_,_,f',a',le⟩ := other.generation
    have smaller := TypeLe.toBelow (p.least a') (Typed.isType a'.erase wf)
    have lt := q.least (narrow (ATyped.lamBare_inv facts f' wf) smaller)
    exact TypeLe.trans (TypeLe.instantiate lt p.typed.erase) le
  | fst _ ih =>
    intro Γ _ wf typed
    obtain ⟨_,_,p,_⟩ := typed.generation
    obtain ⟨_,q⟩ := ih wf p
    obtain ⟨_,_,red⟩ := Principal.sum facts wf q p
    refine ⟨_,.fst q.run red.red.reduces,.fstElim (ATyped.convTypeEq q.typed red.typeEq),?_⟩
    intro _ other
    obtain ⟨_,_,p',le⟩ := other.generation
    exact .sub (TypeLe.sigma_parts facts (TypeLe.trans red.typeEq.symm.toLe (q.least p'))
      (Typed.isType p'.erase wf) wf).1 le
  | snd _ ih =>
    intro Γ _ wf typed
    obtain ⟨_,_,p,_⟩ := typed.generation
    obtain ⟨_,q⟩ := ih wf p
    obtain ⟨_,_,red⟩ := Principal.sum facts wf q p
    have pair := ATyped.convTypeEq q.typed red.typeEq
    refine ⟨_,.snd q.run red.red.reduces,.sndElim pair,?_⟩
    intro _ other
    obtain ⟨_,_,p',le⟩ := other.generation
    have below := (TypeLe.sigma_parts facts (TypeLe.trans red.typeEq.symm.toLe (q.least p'))
      (Typed.isType p'.erase wf) wf).2
    exact .sub (Derivable.substitutes below (SubstMor.single (.fstElim pair.erase))) le
  | bare _ ih =>
    intro Γ _ wf typed
    obtain ⟨_,_,_,pi,hu,_,le⟩ := typed.generation
    obtain ⟨_,_,red⟩ := pi_target facts wf (Typed.isType typed.erase wf) ⟨_,hu,pi⟩ le
    have b := ATyped.lamBare_inv facts (ATyped.convTypeEq typed red.typeEq) wf
    exact .bare red.red.reduces (ih (.snoc wf red.targetType.pi_parts.1) b)
  | written _ _ i j =>
    intro Γ _ wf typed
    obtain ⟨_,_,_,_,_,_,_,pi,hu,_,le⟩ := typed.generation
    obtain ⟨_,_,red⟩ := pi_target facts wf (Typed.isType typed.erase wf) ⟨_,hu,pi⟩ le
    obtain ⟨⟨_,level,W⟩,eq,b⟩ := ATyped.lamTyped_inv facts (ATyped.convTypeEq typed red.typeEq) wf
    obtain ⟨_,p⟩ := i wf W
    obtain ⟨_,d,u⟩ := Principal.universe facts wf p level W
    exact .written red.red.reduces p.run d.red.reduces u (TypeEq.algorithm complete eq wf)
      (j (.snoc wf red.targetType.pi_parts.1) b)
  | tuple _ _ i j =>
    intro Γ _ wf typed
    obtain ⟨_,_,_,sig,hu,_,_,le⟩ := typed.generation
    have ty := Typed.isType typed.erase wf
    obtain ⟨_,_,eq,_,_⟩ := Below.sigma_source facts (TypeLe.toBelow le ty) wf (IsType.refl ⟨_,hu,sig⟩)
    rcases IsType.sigma_or facts wf ty with ⟨_,_,red⟩ | impossible
    · obtain ⟨a,b⟩ := ATyped.pair_inv facts (ATyped.convTypeEq typed red.typeEq) wf
      exact .tuple red.red.reduces (i wf a) (j wf b)
    · exact (impossible _ _ eq).elim
  | path _ ih =>
    intro Γ _ wf typed
    obtain ⟨_,subject,le⟩ := typed.generation
    have ty := Typed.isType typed.erase wf
    have eq := TypeLe.id_eq facts le ty wf
    rcases IsType.id_or facts wf ty with ⟨_,_,_,red⟩ | impossible
    · obtain ⟨carrier,l,r⟩ := TypeEq.id_injective facts (TypeEq.trans S.levels eq red.typeEq) wf
      exact .path red.red.reduces (ih wf (ATyped.convTypeEq subject carrier))
        (Equal.algorithm complete (Equal.convType l carrier) wf)
        (Equal.algorithm complete (Equal.convType r carrier) wf)
    · exact (impossible _ _ _ eq.symm).elim
  | use _ ih =>
    intro Γ _ wf typed
    obtain ⟨_,p⟩ := ih wf typed
    exact .use p.run (Below.algorithm facts algebra complete wf
      (TypeLe.toBelow (p.least typed) (Typed.isType typed.erase wf)))

end Completeness

section Exact

variable (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (algebra : CumulativeAlgebra S.R)
    (headsTyped : ∀ {h u v : H}, S.R.headTyping h u → S.R.headTyping h v → u = v)
    (complete : AlgorithmicComplete S.R S.roles) (declared : DeclaredTypesFormed S.R)

include facts algebra headsTyped complete

/-- Exposing the synthesis result gives a least formation level. Raising
it is exactly cumulative use. No particular search allowance occurs here. -/
theorem least_level (shape : Directed .synth A) (wf : CtxFormed S.R Γ)
    {w : H} (hw : S.R.isUniverse w) (typed : ATyped S.R Γ A (.head w)) :
    ∃ v, Classifies S.R Γ A v ∧ ∀ u, S.R.isUniverse u →
      (ATyped S.R Γ A (.head u) ↔ S.R.cumulative v u) := by
  obtain ⟨_,p⟩ := Directed.joint facts algebra headsTyped complete shape wf typed
  obtain ⟨v,d,hv⟩ := Principal.universe facts wf p hw typed
  refine ⟨v,⟨_,p.run,d.red.reduces,hv⟩,fun _ _ => ⟨?_,?_⟩⟩
  · intro other
    exact TypeLe.cumulative_of_heads facts algebra wf (p.least other) hv d.typeEq rfl
  · intro le
    exact .cumul (ATyped.convTypeEq p.typed d.typeEq) le

include roots heads declared

theorem read_iff (shape : Directed .check x) (wf : CtxFormed S.R Γ) (ty : IsType S.R Γ E) :
    Read S.R .check Γ x E ↔ ATyped S.R Γ x E :=
  ⟨fun run => Read.sound facts roots heads algebra declared run wf ty,
    fun typed => Directed.joint facts algebra headsTyped complete shape wf typed⟩

/-- Both the client's annotation and the term are read. In particular
the domain is never admitted on the strength of its erasure. -/
theorem accepts_iff (type : Directed .synth A) (term : Directed .check x)
    (wf : CtxFormed S.R Γ) :
    Accepts S.R Γ x A ↔
      (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ A (.head u)) ∧ ATyped S.R Γ x A.erase := by
  refine ⟨fun run => accepts facts roots heads algebra declared run wf,?_⟩
  rintro ⟨⟨u,hu,form⟩,typed⟩
  obtain ⟨v,d,_⟩ := least_level facts algebra headsTyped complete type wf hu form
  exact ⟨⟨v,d⟩,Directed.joint facts algebra headsTyped complete term wf typed⟩

theorem agrees_iff (type : Directed .synth A) (left : Directed .check x)
    (right : Directed .check y) (wf : CtxFormed S.R Γ) :
    Agrees S.R Γ x y A ↔
      (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ A (.head u)) ∧ AEqual S.R Γ x y A.erase := by
  refine ⟨fun run => agrees facts roots heads algebra declared run wf,?_⟩
  rintro ⟨dom,tx,ty,eq⟩
  exact ⟨(accepts_iff facts roots heads algebra headsTyped complete declared type left wf).mpr ⟨dom,tx⟩,
    Directed.joint facts algebra headsTyped complete right wf ty,Equal.algorithm complete eq wf⟩

end Exact

/-- The caller can decide from the written syntax and the requested
mode whether the completeness theorem applies. This test does not
look at the result of a search or at the validity of the question. -/
def directed : {n : ℕ} → ATm H n → Mode → Bool
  | _, .var _, _ | _, .const _, _ | _, .head _, _ => true
  | _, .pi a b, _ | _, .sigma a b, _ => directed a .synth && directed b .synth
  | _, .id A a b, _ => directed A .synth && directed a .check && directed b .check
  | _, .app (.lamBare b) a, _ => directed a .synth && directed b .synth
  | _, .app f a, _ => directed f .synth && directed a .check
  | _, .fst t, _ | _, .snd t, _ => directed t .synth
  | _, .lamTyped w b, mode => directed w .synth && directed b mode
  | _, .lamBare b, .check => directed b .check
  | _, .pair a b, .check => directed a .check && directed b .check
  | _, .refl x, .check => directed x .check
  | _, .lamBare _, .synth | _, .pair _ _, .synth | _, .refl _, .synth => false
termination_by structural _ t _ => t

theorem directed_use (x : ATm H n) (yes : directed x .synth = true) :
    directed x .check = true := by
  induction x with
  | lamTyped _ _ _ ih =>
    obtain ⟨d,b⟩ := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨d,ih b⟩
  | app f _ _ _ => cases f <;> exact yes
  | _ => first | exact yes | contradiction

theorem Directed.test {mode : Mode} (h : Directed mode x) : directed x mode = true := by
  induction h with
  | @app _ f _ _ _ ih arg =>
    cases f <;> first | contradiction | exact Bool.and_eq_true_iff.mpr ⟨ih,arg⟩
  | use _ ih => exact directed_use _ ih
  | _ => simp [directed, *]

private def supplied : {n : ℕ} → ATm H n → Prop
  | _, .lamBare b => directed b .synth = true → Directed .synth b
  | _, _ => True

private theorem tested (x : ATm H n) :
    (∀ mode, directed x mode = true → Directed mode x) ∧ supplied x := by
  have synthesized {k : ℕ} {a : ATm H k} (mode : Mode) (h : Directed .synth a) :
      Directed mode a := by cases mode; exact h; exact .use h
  induction x with
  | var i => exact ⟨fun m _ => synthesized m (.var i),trivial⟩
  | const k => exact ⟨fun m _ => synthesized m (.const k),trivial⟩
  | head h => exact ⟨fun m _ => synthesized m (.head h),trivial⟩
  | pi _ _ i j =>
    refine ⟨fun m h => synthesized m ?_,trivial⟩
    exact .pi (i.1 _ (Bool.and_eq_true_iff.mp h).1) (j.1 _ (Bool.and_eq_true_iff.mp h).2)
  | sigma _ _ i j =>
    refine ⟨fun m h => synthesized m ?_,trivial⟩
    exact .sigma (i.1 _ (Bool.and_eq_true_iff.mp h).1) (j.1 _ (Bool.and_eq_true_iff.mp h).2)
  | id _ _ _ i j k =>
    refine ⟨fun m h => synthesized m ?_,trivial⟩
    simp only [directed,Bool.and_eq_true] at h
    exact .id (i.1 _ h.1.1) (j.1 _ h.1.2) (k.1 _ h.2)
  | fst _ i => exact ⟨fun m h => synthesized m (.fst (i.1 _ h)),trivial⟩
  | snd _ i => exact ⟨fun m h => synthesized m (.snd (i.1 _ h)),trivial⟩
  | lamBare _ i =>
    refine ⟨?_,i.1 .synth⟩
    rintro (_|_) h
    · contradiction
    exact .bare (i.1 _ h)
  | lamTyped _ _ i j =>
    refine ⟨?_,trivial⟩
    rintro (_|_) h
    · exact .lam (i.1 _ (Bool.and_eq_true_iff.mp h).1) (j.1 _ (Bool.and_eq_true_iff.mp h).2)
    exact .written (i.1 _ (Bool.and_eq_true_iff.mp h).1) (j.1 _ (Bool.and_eq_true_iff.mp h).2)
  | pair _ _ i j =>
    refine ⟨?_,trivial⟩
    rintro (_|_) h
    · contradiction
    exact .tuple (i.1 _ (Bool.and_eq_true_iff.mp h).1) (j.1 _ (Bool.and_eq_true_iff.mp h).2)
  | refl _ i =>
    refine ⟨?_,trivial⟩
    rintro (_|_) h
    · contradiction
    exact .path (i.1 _ h)
  | app f _ i j =>
    refine ⟨fun m h => synthesized m ?_,trivial⟩
    cases f with
    | lamBare b =>
      have body : directed b .synth = true → Directed .synth b := i.2
      exact .bareApp (j.1 _ (Bool.and_eq_true_iff.mp h).1) (body (Bool.and_eq_true_iff.mp h).2)
    | _ => exact .app (i.1 _ (Bool.and_eq_true_iff.mp h).1) (j.1 _ (Bool.and_eq_true_iff.mp h).2)

theorem directed_iff (mode : Mode) : directed x mode = true ↔ Directed mode x :=
  ⟨(tested x).1 mode, Directed.test⟩

/-! ## Changing a library

Erasing first would lose the very names used to justify written
domains. Track those names as well as occurrences in the body. The
condition on the context is on the already read context. -/

def Supported (p : DeclName → Prop) : {n : ℕ} → ATm H n → Prop
  | _, .const k => p k
  | n, .head h => UsesOnly p (Tm.head (n := n) h)
  | _, .var i => UsesOnly p (.var (Head := H) i)
  | _, .pi a b | _, .sigma a b | _, .lamTyped a b => Supported p a ∧ Supported p b
  | _, .id t a b => Supported p t ∧ Supported p a ∧ Supported p b
  | _, .lamBare b => Supported p b
  | _, .app f a | _, .pair f a => Supported p f ∧ Supported p a
  | _, .fst a | _, .snd a | _, .refl a => Supported p a

variable {p : DeclName → Prop} {R' : Rules H}

/-- Include annotations in the order they were written. Repetitions
are harmless to a dependency test and need no equality on heads. -/
def names : {n : ℕ} → ATm H n → List DeclName
  | _, .const k => [k]
  | _, .head _ | _, .var _ => []
  | _, .pi a b | _, .sigma a b | _, .lamTyped a b => names a ++ names b
  | _, .id t a b => names t ++ names a ++ names b
  | _, .lamBare b => names b
  | _, .app f a | _, .pair f a => names f ++ names a
  | _, .fst a | _, .snd a | _, .refl a => names a

theorem names_iff (test : DeclName → Bool) :
    (names x).all test = true ↔ Supported (fun k => test k = true) x := by
  induction x <;>
    simp only [names,Supported,List.all_append,List.all_cons,List.all_nil,Bool.and_eq_true,
      UsesOnly.head,UsesOnly.var,and_true,and_assoc, *]

theorem supported_of_typed (typed : ATyped R Γ x T) :
    Supported (fun k => (R.constantType k).isSome) x := by
  induction typed with
  | var i => exact UsesOnly.var i
  | headType => exact UsesOnly.head _
  | const h _ _ => exact Option.isSome_iff_exists.mpr ⟨_,h⟩
  | piForm _ _ _ _ _ l r | sigmaForm _ _ _ _ _ l r => exact ⟨l,r⟩
  | lamTyped _ _ _ _ _ _ w b => exact ⟨w,b⟩
  | idForm _ _ _ _ d l r => exact ⟨d,l,r⟩
  | pairIntro _ _ _ _ l r | appElim _ _ l r => exact ⟨l,r⟩
  | lamBare _ _ _ ih | fstElim _ ih | sndElim _ ih | reflIntro _ ih
  | conv _ _ _ ih | sub _ _ ih => exact ih

theorem Supported.erase (hx : Supported p x) : UsesOnly p x.erase := by
  induction x with
  | var | head => exact hx
  | const => exact UsesOnly.const.mpr hx
  | pi _ _ l r => exact UsesOnly.pi.mpr ⟨l hx.1,r hx.2⟩
  | sigma _ _ l r => exact UsesOnly.sigma.mpr ⟨l hx.1,r hx.2⟩
  | lamTyped _ _ _ r => exact r hx.2
  | id _ _ _ i l r => exact UsesOnly.id.mpr ⟨i hx.1,l hx.2.1,r hx.2.2⟩
  | app _ _ l r => exact UsesOnly.app.mpr ⟨l hx.1,r hx.2⟩
  | pair _ _ l r => exact UsesOnly.pair.mpr ⟨l hx.1,r hx.2⟩
  | fst _ ih | snd _ ih | refl _ ih | lamBare _ ih => exact ih hx

/-- Synthesis computes a supported output. Checking instead needs
the expected type on input. No syntactic completeness test or prior
successful typing is required to compare two readings. -/
theorem Read.change {mode : Mode} (h : LocalAgreement R R' p)
    (d : Read R mode Γ x T) (ctx : ContextUses p Γ) (src : Supported p x)
    (expected : mode = .check → UsesOnly p T) :
    Read R' mode Γ x T ∧ UsesOnly p T := by
  induction d with
  | var i => exact ⟨.var i,ctx i⟩
  | const d =>
    have key := UsesOnly.const.mp src.erase
    exact ⟨.const ((h.lookup _ key).symm.trans d),(h.declared key d).lift⟩
  | head ty => exact ⟨.head (h.headTyping ▸ ty),.head _⟩
  | pi _ l u _ r v join i j =>
    obtain ⟨da,ta⟩ := i ctx src.1 (fun e => nomatch e)
    obtain ⟨db,tb⟩ := j (ctx.snoc (Supported.erase src.1)) src.2 (fun e => nomatch e)
    exact ⟨.pi da (h.path l ta).1 (h.isUniverse ▸ u) db (h.path r tb).1 (h.isUniverse ▸ v)
      (h.join ▸ join), .head _⟩
  | sigma _ l u _ r v join i j =>
    obtain ⟨da,ta⟩ := i ctx src.1 (fun e => nomatch e)
    obtain ⟨db,tb⟩ := j (ctx.snoc (Supported.erase src.1)) src.2 (fun e => nomatch e)
    exact ⟨.sigma da (h.path l ta).1 (h.isUniverse ▸ u) db (h.path r tb).1 (h.isUniverse ▸ v)
      (h.join ▸ join), .head _⟩
  | id _ step u _ _ dom left right =>
    obtain ⟨dt,tt⟩ := dom ctx src.1 (fun e => nomatch e)
    have t := (UsesOnly.id.mp src.erase).1
    exact ⟨.id dt (h.path step tt).1 (h.isUniverse ▸ u)
      (left ctx src.2.1 (fun _ => t)).1 (right ctx src.2.2 (fun _ => t)).1,.head _⟩
  | lam _ l u _ dom body =>
    obtain ⟨dw,tw⟩ := dom ctx src.1 (fun e => nomatch e)
    have w := Supported.erase src.1
    obtain ⟨db,tb⟩ := body (ctx.snoc w) src.2 (fun e => nomatch e)
    exact ⟨.lam dw (h.path l tw).1 (h.isUniverse ▸ u) db,UsesOnly.pi.mpr ⟨w,tb⟩⟩
  | pair _ _ left right =>
    obtain ⟨da,ta⟩ := left ctx src.1 (fun e => nomatch e)
    obtain ⟨db,tb⟩ := right ctx src.2 (fun e => nomatch e)
    exact ⟨.pair da db,UsesOnly.sigma.mpr ⟨ta,tb.rename wk⟩⟩
  | refl _ ih =>
    obtain ⟨d,t⟩ := ih ctx src (fun e => nomatch e)
    exact ⟨.refl d,UsesOnly.id.mpr ⟨t,src.erase,src.erase⟩⟩
  | app _ step _ fn arg =>
    obtain ⟨df,tf⟩ := fn ctx src.1 (fun e => nomatch e)
    obtain ⟨path,prod⟩ := h.path step tf
    obtain ⟨a,b⟩ := UsesOnly.pi.mp prod
    exact ⟨.app df path (arg ctx src.2 (fun _ => a)).1,(UsesOnly.app.mp src.erase).2.inst b⟩
  | bareApp _ _ arg body =>
    obtain ⟨dx,tx⟩ := arg ctx src.2 (fun e => nomatch e)
    obtain ⟨db,tb⟩ := body (ctx.snoc tx) src.1 (fun e => nomatch e)
    exact ⟨.bareApp dx db,(UsesOnly.app.mp src.erase).2.inst tb⟩
  | fst _ step ih =>
    obtain ⟨d,t⟩ := ih ctx src (fun e => nomatch e)
    obtain ⟨path,prod⟩ := h.path step t
    exact ⟨.fst d path,(UsesOnly.sigma.mp prod).1⟩
  | snd _ step ih =>
    obtain ⟨d,t⟩ := ih ctx src (fun e => nomatch e)
    obtain ⟨path,prod⟩ := h.path step t
    exact ⟨.snd d path,UsesOnly.inst (a := .fst _) src.erase (UsesOnly.sigma.mp prod).2⟩
  | bare red _ ih =>
    obtain ⟨step,prod⟩ := h.path red (expected rfl)
    obtain ⟨a,b⟩ := UsesOnly.pi.mp prod
    exact ⟨.bare step (ih (ctx.snoc a) src (fun _ => b)).1,expected rfl⟩
  | written red _ l u eq _ dom ih =>
    obtain ⟨step,prod⟩ := h.path red (expected rfl)
    obtain ⟨a,b⟩ := UsesOnly.pi.mp prod
    obtain ⟨dw,tw⟩ := dom ctx src.1 (fun e => nomatch e)
    exact ⟨.written step dw (h.path l tw).1 (h.isUniverse ▸ u)
      (h.conversion eq ctx (Supported.erase src.1) a)
      (ih (ctx.snoc a) src.2 (fun _ => b)).1,expected rfl⟩
  | tuple red _ _ left right =>
    obtain ⟨step,prod⟩ := h.path red (expected rfl)
    obtain ⟨a,b⟩ := UsesOnly.sigma.mp prod
    have fst := (UsesOnly.pair.mp src.erase).1
    exact ⟨.tuple step (left ctx src.1 (fun _ => a)).1
      (right ctx src.2 (fun _ => fst.inst b)).1,expected rfl⟩
  | path red _ left right ih =>
    obtain ⟨step,eq⟩ := h.path red (expected rfl)
    obtain ⟨t,x,y⟩ := UsesOnly.id.mp eq
    exact ⟨.path step (ih ctx src (fun _ => t)).1 (h.conversion left ctx src.erase x t)
      (h.conversion right ctx src.erase y t),expected rfl⟩
  | use _ le ih =>
    obtain ⟨d,t⟩ := ih ctx src (fun e => nomatch e)
    exact ⟨.use d (h.below le ctx t (expected rfl)),expected rfl⟩

theorem accepts_change (h : LocalAgreement R R' p) (ctx : ContextUses p Γ)
    (src : Supported p x) (target : Supported p A) :
    Accepts R Γ x A ↔ Accepts R' Γ x A := by
  have move {R R' : Rules H} (g : LocalAgreement R R' p) :
      Accepts R Γ x A → Accepts R' Γ x A := by
    rintro ⟨⟨u,D,d,step,univ⟩,ok⟩
    obtain ⟨d',t⟩ := d.change g ctx target (fun e => nomatch e)
    exact ⟨⟨u,D,d',(g.path step t).1,g.isUniverse ▸ univ⟩,
      (ok.change g ctx src (fun _ => target.erase)).1⟩
  exact ⟨move h,move h.symm⟩

theorem agrees_change (h : LocalAgreement R R' p) (ctx : ContextUses p Γ)
    (left : Supported p x) (right : Supported p y) (target : Supported p A) :
    Agrees R Γ x y A ↔ Agrees R' Γ x y A := by
  have move {R R' : Rules H} (g : LocalAgreement R R' p) :
      Agrees R Γ x y A → Agrees R' Γ x y A := by
    rintro ⟨yes,ok,eq⟩
    exact ⟨(accepts_change g ctx left target).mp yes,
      (ok.change g ctx right (fun _ => target.erase)).1,
      g.conversion eq ctx left.erase right.erase target.erase⟩
  exact ⟨move h,move h.symm⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenChecking
