module

public import Mettapedia.TypeTheory.JudgmentDerivationAdequacy

/-!
# Parametric judgments: rules that bind variables, and the substitution lemma

A **parametric** premise holds for a fresh variable: universal introduction derives `A x` for an
eigenvariable `x` and concludes `∀ x, A x`. Judgments then live in contexts of variables, and a
morphism of contexts (a renaming, or a substitution of terms for variables) acts on them.

* **Contexts** (`Contexts`): morphisms and extension by one bound variable of a binder sort, with
  lifting of morphisms under a binder, functorial in the morphism.
* **Judgments in context** (`Judgments`): a family over contexts on which morphisms act
  functorially.
* **A parametric signature** (`PSignature`): rule schemas whose premises bind lists of variables,
  with instances at judgments in context; an instance moves along any morphism of contexts, and the
  premises of the moved instance are the premises acted on by the lifted morphism
  (`PSignature.premise_act`). Its derivations are those of an ordinary judgment signature over
  judgments in context (`PSignature.signature`), so every result about generated derivations
  applies.
* **The substitution lemma** (`subst`): a derivation in context `Γ` and a morphism `f : Γ → Δ`
  give a derivation in `Δ` of the judgment acted on by `f`; this is the admissibility of
  instantiation for eigenvariables. It is **functorial**: the identity does nothing
  (`subst_id`), and substituting along a composite is substituting twice (`subst_comp`).
* **Morphisms of parametric signatures** (`PMorphism`): an encoding of judgments natural in
  context morphisms, with rule instances, slots, bound variables and premises carried along. The
  induced map of derivations (`PMorphism.map`, a map of judgment signatures `PMorphism.toMap`)
  **commutes with substitution** (`PMorphism.map_subst`). An adequate morphism, bijective on rule
  instances and slots (`PMorphism.Adequate`), gives in every context an equivalence of
  derivations (`PMorphism.equiv`, from `SignatureMap.equiv`): with `map_subst`, the compositional
  bijection of Harper, Honsell and Plotkin for parametric judgments, natural in contexts. The
  identity is adequate (`PMorphism.id_adequate`).

Controls (`Controls`):
* Universal formulas with renamings of variables: the universal closure of an atom is derived
  through an eigenvariable (`allAtom`), and renaming a derivation moves its conclusion
  (`renamed_conclusion`). The inclusion into the logic with a rule repeating a judgment is a
  morphism (`intoRepeat`), natural under renaming (`intoRepeat_natural`), and not adequate: the
  repetition has no preimage (`intoRepeat_not_surjective`).
* First-order universal logic over arithmetic terms, with substitution of terms
  (`substitutions`, `quantifiers`): introduction through an eigenvariable and elimination at a term
  (`eliminated`); the substitution lemma instantiates the eigenvariable and reaches the same
  judgment (`instantiated`). Instantiation commutes with substitution
  (`TFormula.subst_instantiate`), which is what makes elimination stable.
* A rule instance that is not stable under renaming breaks the lemma: with an axiom for variable
  `0` only, the atom at `0` is derivable and its renaming to `1` is not (`zeroOnly_derivable`,
  `zeroOnly_not_derivable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.ParametricJudgment

open JudgmentDerivation

universe u

/-- **Contexts**: morphisms (renamings or substitutions) and extension by one bound variable of a
binder sort, with lifting of morphisms under a binder, functorial in the morphism. -/
structure Contexts where
  Ctx : Type u
  Hom : Ctx → Ctx → Type u
  id : (Γ : Ctx) → Hom Γ Γ
  comp : {Γ Δ Θ : Ctx} → Hom Γ Δ → Hom Δ Θ → Hom Γ Θ
  Binder : Type u
  ext : Ctx → Binder → Ctx
  lift : {Γ Δ : Ctx} → (b : Binder) → Hom Γ Δ → Hom (ext Γ b) (ext Δ b)
  lift_id : ∀ (Γ : Ctx) (b : Binder), lift b (id Γ) = id (ext Γ b)
  lift_comp : ∀ {Γ Δ Θ : Ctx} (b : Binder) (f : Hom Γ Δ) (g : Hom Δ Θ),
    lift b (comp f g) = comp (lift b f) (lift b g)

namespace Contexts

variable (C : Contexts.{u})

/-- Extension by a list of binders, the last innermost. -/
def extAll : C.Ctx → List C.Binder → C.Ctx
  | Γ, [] => Γ
  | Γ, b :: bs => extAll (C.ext Γ b) bs

/-- Lifting a morphism under a list of binders. -/
def liftAll : {Γ Δ : C.Ctx} → (bs : List C.Binder) → C.Hom Γ Δ →
    C.Hom (C.extAll Γ bs) (C.extAll Δ bs)
  | _, _, [], f => f
  | _, _, b :: bs, f => liftAll bs (C.lift b f)

theorem liftAll_id : ∀ (bs : List C.Binder) (Γ : C.Ctx),
    C.liftAll bs (C.id Γ) = C.id (C.extAll Γ bs)
  | [], _ => rfl
  | b :: bs, Γ => by
      change C.liftAll bs (C.lift b (C.id Γ)) = C.id (C.extAll (C.ext Γ b) bs)
      rw [C.lift_id]
      exact liftAll_id bs (C.ext Γ b)

theorem liftAll_comp : ∀ (bs : List C.Binder) {Γ Δ Θ : C.Ctx} (f : C.Hom Γ Δ) (g : C.Hom Δ Θ),
    C.liftAll bs (C.comp f g) = C.comp (C.liftAll bs f) (C.liftAll bs g)
  | [], _, _, _, _, _ => rfl
  | b :: bs, _, _, _, f, g => by
      change C.liftAll bs (C.lift b (C.comp f g)) =
        C.comp (C.liftAll bs (C.lift b f)) (C.liftAll bs (C.lift b g))
      rw [C.lift_comp]
      exact liftAll_comp bs _ _

end Contexts

/-- **Judgments in context**, on which morphisms of contexts act functorially. -/
structure Judgments (C : Contexts.{u}) where
  J : C.Ctx → Type u
  act : {Γ Δ : C.Ctx} → C.Hom Γ Δ → J Γ → J Δ
  act_id : ∀ {Γ : C.Ctx} (j : J Γ), act (C.id Γ) j = j
  act_comp : ∀ {Γ Δ Θ : C.Ctx} (f : C.Hom Γ Δ) (g : C.Hom Δ Θ) (j : J Γ),
    act (C.comp f g) j = act g (act f j)

/-- **A parametric signature**: rule schemas whose premises bind lists of variables, with
instances at judgments in context. An instance moves along every morphism of contexts, and the
moved instance asks for the premises acted on by the lifted morphism. -/
structure PSignature (C : Contexts.{u}) (Jd : Judgments C) where
  Op : Type u
  Slot : Op → Type u
  binds : (o : Op) → Slot o → List C.Binder
  Inst : (o : Op) → {Γ : C.Ctx} → Jd.J Γ → Type u
  premise : {o : Op} → {Γ : C.Ctx} → {j : Jd.J Γ} → Inst o j → (s : Slot o) →
    Jd.J (C.extAll Γ (binds o s))
  instAct : {o : Op} → {Γ Δ : C.Ctx} → (f : C.Hom Γ Δ) → {j : Jd.J Γ} → Inst o j →
    Inst o (Jd.act f j)
  premise_act : ∀ {o : Op} {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {j : Jd.J Γ} (i : Inst o j)
    (s : Slot o), premise (instAct f i) s = Jd.act (C.liftAll (binds o s) f) (premise i s)
  instAct_id : ∀ {o : Op} {Γ : C.Ctx} {j : Jd.J Γ} (i : Inst o j), HEq (instAct (C.id Γ) i) i
  instAct_comp : ∀ {o : Op} {Γ Δ Θ : C.Ctx} (f : C.Hom Γ Δ) (g : C.Hom Δ Θ) {j : Jd.J Γ}
    (i : Inst o j), HEq (instAct (C.comp f g) i) (instAct g (instAct f i))

namespace PSignature

variable {C : Contexts.{u}} {Jd : Judgments C} (σ : PSignature C Jd)

/-- **The derivations of a parametric signature** are those of a judgment signature over
judgments in context. -/
abbrev signature : Signature.{u} where
  Judgment := Σ Γ : C.Ctx, Jd.J Γ
  Rule p := Σ o : σ.Op, σ.Inst o p.2
  Premise r := σ.Slot r.1
  hypothesis {p} r s := ⟨C.extAll p.1 (σ.binds r.1 s), σ.premise r.2 s⟩

/-- **The substitution lemma**: a derivation in context `Γ` and a morphism `f : Γ → Δ` give a
derivation in `Δ` of the judgment acted on by `f`. Each premise is moved along the morphism lifted
under the variables it binds. -/
def subst : {p : σ.signature.Judgment} → Derivation σ.signature p → {Δ : C.Ctx} →
    (f : C.Hom p.1 Δ) → Derivation σ.signature ⟨Δ, Jd.act f p.2⟩
  | _, .node r premises, Δ, f =>
      Derivation.node (S := σ.signature) (⟨r.1, σ.instAct f r.2⟩ : Σ o : σ.Op, σ.Inst o (Jd.act f _))
        fun s =>
        cast (congrArg (fun x => Derivation σ.signature ⟨C.extAll Δ (σ.binds r.1 s), x⟩)
          (σ.premise_act f r.2 s).symm)
          (subst (premises s) (C.liftAll (σ.binds r.1 s) f))

/-- Two derivations whose judgments, rule instances and premise derivations agree up to the
equations of their indices are heterogeneously equal. -/
theorem node_heq {S : Signature.{u}} {p p' : S.Judgment} (same : p = p') {r : S.Rule p}
    {r' : S.Rule p'} (rule : HEq r r')
    {premises : (x : S.Premise r) → Derivation S (S.hypothesis r x)}
    {premises' : (x : S.Premise r') → Derivation S (S.hypothesis r' x)}
    (agree : ∀ (x : S.Premise r) (x' : S.Premise r'), HEq x x' → HEq (premises x) (premises' x')) :
    HEq (Derivation.node r premises) (Derivation.node r' premises') := by
  subst same
  obtain rfl := eq_of_heq rule
  have : premises = premises' := funext fun x => eq_of_heq (agree x x HEq.rfl)
  subst this
  rfl

theorem rule_heq {Γ : C.Ctx} {j j' : Jd.J Γ} (same : j = j') (o : σ.Op) {i : σ.Inst o j}
    {i' : σ.Inst o j'} (inst : HEq i i') :
    HEq (⟨o, i⟩ : σ.signature.Rule ⟨Γ, j⟩) (⟨o, i'⟩ : σ.signature.Rule ⟨Γ, j'⟩) := by
  subst same
  obtain rfl := eq_of_heq inst
  rfl

/-- Substitution does not see a cast of the judgment. -/
theorem subst_cast {Γ : C.Ctx} {j j' : Jd.J Γ} (same : j = j') (d : Derivation σ.signature ⟨Γ, j⟩)
    {Δ : C.Ctx} (g : C.Hom Γ Δ) :
    HEq (σ.subst (cast (congrArg (fun x => Derivation σ.signature ⟨Γ, x⟩) same) d) g)
      (σ.subst d g) := by
  subst same
  rfl

/-- **Substituting along the identity does nothing.** -/
theorem subst_id {p : σ.signature.Judgment} (d : Derivation σ.signature p) :
    HEq (σ.subst d (C.id p.1)) d := by
  induction d with
  | @node p r premises ih =>
      obtain ⟨Γ, j⟩ := p
      obtain ⟨o, i⟩ := r
      refine node_heq (S := σ.signature) (congrArg (Sigma.mk Γ) (Jd.act_id j))
        (rule_heq σ (Jd.act_id j) o (σ.instAct_id i)) ?_
      intro x x' same
      obtain rfl := eq_of_heq same
      refine (cast_heq _ _).trans ?_
      change HEq (σ.subst (premises x) (C.liftAll (σ.binds o x) (C.id Γ))) (premises x)
      rw [C.liftAll_id]
      exact ih x

/-- **Substituting along a composite is substituting twice.** -/
theorem subst_comp {p : σ.signature.Judgment} (d : Derivation σ.signature p) :
    ∀ {Δ Θ : C.Ctx} (f : C.Hom p.1 Δ) (g : C.Hom Δ Θ),
      HEq (σ.subst d (C.comp f g)) (σ.subst (σ.subst d f) g) := by
  induction d with
  | @node p r premises ih =>
      obtain ⟨Γ, j⟩ := p
      obtain ⟨o, i⟩ := r
      intro Δ Θ f g
      refine node_heq (S := σ.signature) (congrArg (Sigma.mk Θ) (Jd.act_comp f g j))
        (rule_heq σ (Jd.act_comp f g j) o (σ.instAct_comp f g i)) ?_
      intro x x' same
      obtain rfl := eq_of_heq same
      refine (cast_heq _ _).trans ?_
      refine HEq.trans ?_ (cast_heq _ _).symm
      change HEq (σ.subst (premises x) (C.liftAll (σ.binds o x) (C.comp f g)))
        (σ.subst (cast _ (σ.subst (premises x) (C.liftAll (σ.binds o x) f)) :
            Derivation σ.signature ⟨C.extAll Δ (σ.binds o x), σ.premise (σ.instAct f i) x⟩)
          (C.liftAll (σ.binds o x) g))
      rw [C.liftAll_comp]
      refine (ih x (C.liftAll (σ.binds o x) f) (C.liftAll (σ.binds o x) g)).trans ?_
      exact (subst_cast σ (σ.premise_act f i x).symm _ _).symm

/-- Substitution respects equal judgments, derivations, target contexts and morphisms. -/
theorem subst_heq {p p' : σ.signature.Judgment} (same : p = p') {d : Derivation σ.signature p}
    {d' : Derivation σ.signature p'} (derivation : HEq d d') {Δ Δ' : C.Ctx} (target : Δ = Δ')
    {f : C.Hom p.1 Δ} {f' : C.Hom p'.1 Δ'} (morphism : HEq f f') :
    HEq (σ.subst d f) (σ.subst d' f') := by
  subst same
  subst target
  obtain rfl := eq_of_heq derivation
  obtain rfl := eq_of_heq morphism
  rfl

end PSignature

theorem Contexts.liftAll_heq (C : Contexts.{u}) {bs bs' : List C.Binder} (same : bs = bs')
    {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) : HEq (C.liftAll bs f) (C.liftAll bs' f) := by
  subst same
  rfl

/-! ## Morphisms of parametric signatures, natural in contexts -/

/-- **A morphism of parametric signatures** over the same contexts: an encoding of judgments
natural in context morphisms, rule schemas and instances to rule schemas and instances, and each
target slot read as a source slot binding the same variables and asking for the encoded premise;
moving an instance commutes with encoding it. -/
structure PMorphism {C : Contexts.{u}} {Jd Kd : Judgments C} (σ : PSignature C Jd)
    (τ : PSignature C Kd) where
  enc : {Γ : C.Ctx} → Jd.J Γ → Kd.J Γ
  enc_act : ∀ {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) (j : Jd.J Γ), enc (Jd.act f j) = Kd.act f (enc j)
  op : σ.Op → τ.Op
  inst : {o : σ.Op} → {Γ : C.Ctx} → {j : Jd.J Γ} → σ.Inst o j → τ.Inst (op o) (enc j)
  slot : (o : σ.Op) → τ.Slot (op o) → σ.Slot o
  binds_eq : ∀ (o : σ.Op) (s : τ.Slot (op o)), τ.binds (op o) s = σ.binds o (slot o s)
  premise_eq : ∀ {o : σ.Op} {Γ : C.Ctx} {j : Jd.J Γ} (i : σ.Inst o j) (s : τ.Slot (op o)),
    HEq (τ.premise (inst i) s) (enc (σ.premise i (slot o s)))
  inst_act : ∀ {o : σ.Op} {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {j : Jd.J Γ} (i : σ.Inst o j),
    HEq (inst (σ.instAct f i)) (τ.instAct f (inst i))

namespace PMorphism

variable {C : Contexts.{u}} {Jd Kd : Judgments C} {σ : PSignature C Jd} {τ : PSignature C Kd}
  (φ : PMorphism σ τ)

/-- The morphism as a map of the judgment signatures. -/
def toMap : SignatureMap σ.signature τ.signature where
  judgment p := ⟨p.1, φ.enc p.2⟩
  rule r := ⟨φ.op r.1, φ.inst r.2⟩
  position r s := φ.slot r.1 s
  hypothesis r s :=
    Sigma.ext (congrArg (C.extAll _) (φ.binds_eq r.1 s).symm) (φ.premise_eq r.2 s).symm

/-- Encoding derivations along the morphism. -/
def map {p : σ.signature.Judgment} (d : Derivation σ.signature p) :
    Derivation τ.signature ⟨p.1, φ.enc p.2⟩ :=
  φ.toMap.translate d

theorem map_cast {Γ : C.Ctx} {a b : Jd.J Γ} (same : a = b) (d : Derivation σ.signature ⟨Γ, a⟩) :
    HEq (φ.map (cast (congrArg (fun x => Derivation σ.signature ⟨Γ, x⟩) same) d)) (φ.map d) := by
  subst same
  rfl

/-- **Encoding commutes with substitution**: the encoding of a substitution instance of a
derivation is the substitution instance of its encoding. With `PSignature.subst_id` and
`PSignature.subst_comp`, encoding is a natural transformation of derivations over contexts. -/
theorem map_subst {p : σ.signature.Judgment} (d : Derivation σ.signature p) :
    ∀ {Δ : C.Ctx} (f : C.Hom p.1 Δ), HEq (φ.map (σ.subst d f)) (τ.subst (φ.map d) f) := by
  induction d with
  | @node p r premises ih =>
      obtain ⟨Γ, j⟩ := p
      obtain ⟨o, i⟩ := r
      intro Δ f
      refine PSignature.node_heq (S := τ.signature) (congrArg (Sigma.mk Δ) (φ.enc_act f j))
        (PSignature.rule_heq τ (φ.enc_act f j) (φ.op o) (φ.inst_act f i)) ?_
      intro t t' same
      obtain rfl := eq_of_heq same
      refine (cast_heq _ _).trans ?_
      refine HEq.trans ?_ (cast_heq _ _).symm
      refine (φ.map_cast (σ.premise_act f i (φ.slot o t)).symm _).trans ?_
      refine (ih (φ.slot o t) (C.liftAll (σ.binds o (φ.slot o t)) f)).trans ?_
      exact PSignature.subst_heq τ (φ.toMap.hypothesis ⟨o, i⟩ t) (cast_heq _ _).symm
        (congrArg (C.extAll Δ) (φ.binds_eq o t).symm)
        (C.liftAll_heq (φ.binds_eq o t).symm f)

/-- The conditions of an **adequate** parametric morphism: bijective on rule instances at every
judgment in context, and on slots. -/
abbrev Adequate : Prop := φ.toMap.Adequate

/-- **Parametric adequacy, natural in contexts**: an adequate morphism gives, in every context, an
equivalence between the derivations of a judgment and the framework derivations of its encoding;
by `map_subst` it commutes with substitution. This is the compositional bijection of Harper,
Honsell and Plotkin for parametric judgments. -/
noncomputable def equiv (adequate : φ.Adequate) {Γ : C.Ctx} (j : Jd.J Γ) :
    Derivation σ.signature ⟨Γ, j⟩ ≃ Derivation τ.signature ⟨Γ, φ.enc j⟩ :=
  φ.toMap.equiv adequate

theorem equiv_apply (adequate : φ.Adequate) {Γ : C.Ctx} {j : Jd.J Γ}
    (d : Derivation σ.signature ⟨Γ, j⟩) : φ.equiv adequate j d = φ.map d :=
  rfl

end PMorphism

/-- The identity morphism of a parametric signature. -/
def PMorphism.id {C : Contexts.{u}} {Jd : Judgments C} (σ : PSignature C Jd) : PMorphism σ σ where
  enc j := j
  enc_act _ _ := rfl
  op o := o
  inst i := i
  slot _ s := s
  binds_eq _ _ := rfl
  premise_eq _ _ := HEq.rfl
  inst_act _ _ _ := HEq.rfl

theorem PMorphism.id_adequate {C : Contexts.{u}} {Jd : Judgments C} (σ : PSignature C Jd) :
    (PMorphism.id σ).Adequate where
  rules _ := Function.bijective_id
  positions _ := Function.bijective_id

namespace Controls

/-- Lifting a renaming of de Bruijn variables under one binder. -/
def liftRen {n m : ℕ} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 fun x => (f x).succ

theorem liftRen_id (n : ℕ) : liftRen (fun x : Fin n => x) = fun x => x := by
  funext x
  cases x using Fin.cases <;> rfl

theorem liftRen_comp {n m k : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin k) :
    liftRen (fun x => g (f x)) = fun x => liftRen g (liftRen f x) := by
  funext x
  cases x using Fin.cases <;> rfl

/-- Contexts of de Bruijn variables, with renamings. -/
abbrev renamings : Contexts.{0} where
  Ctx := ℕ
  Hom n m := Fin n → Fin m
  id _ x := x
  comp f g x := g (f x)
  Binder := Unit
  ext n _ := n + 1
  lift _ f := liftRen f
  lift_id n _ := liftRen_id n
  lift_comp _ f g := liftRen_comp f g

/-- Universal formulas over atoms, in a context of `n` variables. -/
inductive Formula : ℕ → Type
  | atom {n : ℕ} : Fin n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

/-- Renaming the free variables of a formula. -/
def Formula.rename : {n m : ℕ} → (Fin n → Fin m) → Formula n → Formula m
  | _, _, f, .atom x => .atom (f x)
  | _, _, f, .all A => .all (Formula.rename (liftRen f) A)

theorem Formula.rename_id : ∀ {n : ℕ} (A : Formula n), A.rename (fun x => x) = A
  | _, .atom _ => rfl
  | _, .all A => by
      change Formula.all (A.rename (liftRen fun x => x)) = .all A
      rw [liftRen_id, Formula.rename_id A]

theorem Formula.rename_comp : ∀ {n m k : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin k)
    (A : Formula n), A.rename (fun x => g (f x)) = (A.rename f).rename g
  | _, _, _, _, _, .atom _ => rfl
  | _, _, _, f, g, .all A => by
      change Formula.all (A.rename (liftRen fun x => g (f x))) =
        .all ((A.rename (liftRen f)).rename (liftRen g))
      rw [liftRen_comp, Formula.rename_comp (liftRen f) (liftRen g) A]

/-- Formulas as judgments in context, acted on by renaming. -/
abbrev formulas : Judgments renamings where
  J n := Formula n
  act f A := Formula.rename f A
  act_id A := Formula.rename_id A
  act_comp f g A := Formula.rename_comp f g A

/-- The rule schemas: an axiom for every atom, and universal introduction through an
eigenvariable. -/
inductive Op where
  | ax
  | allIntro

theorem allInst_heq {n : ℕ} {B B' : Formula (n + 1)} (same : B' = B) :
    HEq (⟨B', rfl⟩ : {C : Formula (n + 1) // Formula.all B' = Formula.all C})
      (⟨B, rfl⟩ : {C : Formula (n + 1) // Formula.all B = Formula.all C}) := by
  subst same
  rfl

/-- **Universal logic as a parametric signature.** -/
def logic : PSignature renamings formulas where
  Op := Op
  Slot o := match o with
    | .ax => Empty
    | .allIntro => Unit
  binds o _ := match o with
    | .ax => []
    | .allIntro => [()]
  Inst o {n} A := match o with
    | .ax => {x : Fin n // A = Formula.atom x}
    | .allIntro => {B : Formula (n + 1) // A = Formula.all B}
  premise {o} {n} {A} i s := match o, i, s with
    | .ax, _, s => s.elim
    | .allIntro, i, _ => i.1
  instAct {o} {n} {m} f {A} i := match o, i with
    | .ax, i => ⟨f i.1, congrArg (Formula.rename f) i.2⟩
    | .allIntro, i => ⟨Formula.rename (liftRen f) i.1, congrArg (Formula.rename f) i.2⟩
  premise_act {o} _ _ f _ i s := match o, i, s with
    | .ax, _, s => s.elim
    | .allIntro, _, _ => rfl
  instAct_id {o} {n} {A} i := by
    cases o with
    | ax =>
        obtain ⟨x, rfl⟩ := i
        rfl
    | allIntro =>
        obtain ⟨B, rfl⟩ := i
        exact allInst_heq (by
          change Formula.rename (liftRen fun x => x) B = B
          rw [liftRen_id, Formula.rename_id])
  instAct_comp {o} {n} {m} {k} f g {A} i := by
    cases o with
    | ax =>
        obtain ⟨x, rfl⟩ := i
        rfl
    | allIntro =>
        obtain ⟨B, rfl⟩ := i
        exact allInst_heq (by
          change Formula.rename (liftRen fun x => g (f x)) B =
            Formula.rename (liftRen g) (Formula.rename (liftRen f) B)
          rw [liftRen_comp, Formula.rename_comp])

/-- The atom at variable `0`, by its axiom, in a context of one variable. -/
def atomZero : Derivation logic.signature ⟨(1 : ℕ), Formula.atom 0⟩ :=
  Derivation.node (S := logic.signature) (judgment := ⟨(1 : ℕ), Formula.atom 0⟩)
    ⟨Op.ax, ⟨0, rfl⟩⟩ fun s => (s : Empty).elim

/-- **The universal closure of an atom, through an eigenvariable.** -/
def allAtom : Derivation logic.signature ⟨(0 : ℕ), Formula.all (Formula.atom 0)⟩ :=
  Derivation.node (S := logic.signature) (judgment := ⟨(0 : ℕ), Formula.all (Formula.atom 0)⟩)
    ⟨Op.allIntro, ⟨Formula.atom 0, rfl⟩⟩ fun _ => atomZero

/-- **Renaming a derivation moves its conclusion**: the substitution lemma sends the derivation
of the atom at `0` along `0 ↦ 1` to a derivation of the atom at `1` in two variables. -/
def renamed_conclusion : Derivation logic.signature ⟨(2 : ℕ), Formula.atom 1⟩ :=
  logic.subst atomZero (Δ := (2 : ℕ)) fun _ => (1 : Fin 2)

/-- Universal logic with one more rule, stable under renaming: repeating a judgment. -/
def withRepeat : PSignature renamings formulas where
  Op := Option Op
  Slot o := match o with
    | some o => logic.Slot o
    | none => Unit
  binds o s := match o, s with
    | some o, s => logic.binds o s
    | none, _ => []
  Inst o {n} A := match o with
    | some o => logic.Inst o (Γ := n) A
    | none => PUnit
  premise {o} {_} {A} i s := match o, i, s with
    | some _, i, s => logic.premise i s
    | none, _, _ => A
  instAct {o} {_} {_} f {_} i := match o, i with
    | some _, i => logic.instAct f i
    | none, _ => PUnit.unit
  premise_act {o} _ _ f _ i s := match o, i, s with
    | some _, i, s => logic.premise_act f i s
    | none, _, _ => rfl
  instAct_id {o} _ _ i := match o, i with
    | some _, i => logic.instAct_id i
    | none, _ => HEq.rfl
  instAct_comp {o} _ _ _ f g _ i := match o, i with
    | some _, i => logic.instAct_comp f g i
    | none, _ => HEq.rfl

/-- **The inclusion of universal logic into the logic with repetition**, a morphism of
parametric signatures; by `PMorphism.map_subst` its encoding of derivations commutes with every
renaming. -/
def intoRepeat : PMorphism logic withRepeat where
  enc A := A
  enc_act _ _ := rfl
  op := some
  inst i := i
  slot _ s := s
  binds_eq _ _ := rfl
  premise_eq _ _ := HEq.rfl
  inst_act _ _ _ := HEq.rfl

/-- **The repetition rule has no preimage**: the inclusion is not adequate. -/
theorem intoRepeat_not_surjective :
    ¬ Function.Surjective (intoRepeat.map (p := ⟨(1 : ℕ), Formula.atom 0⟩)) := by
  intro onto
  obtain ⟨d, hd⟩ := onto (Derivation.node (S := withRepeat.signature)
    (judgment := ⟨(1 : ℕ), Formula.atom 0⟩) ⟨none, PUnit.unit⟩ fun _ => intoRepeat.map atomZero)
  match d, hd with
  | .node r _, hd =>
      have same := (Derivation.node.inj hd).1
      change (⟨some r.1, r.2⟩ : Σ o : Option Op, withRepeat.Inst o (Γ := (1 : ℕ)) (Formula.atom 0)) =
        ⟨none, PUnit.unit⟩ at same
      exact Option.some_ne_none _ (Sigma.mk.inj same).1

/-- The encoded universal closure, renamed, is the renamed encoding. -/
theorem intoRepeat_natural {n : ℕ} (d : Derivation logic.signature ⟨(1 : ℕ), Formula.atom 0⟩)
    (f : Fin 1 → Fin (n + 1)) :
    HEq (intoRepeat.map (logic.subst d f)) (withRepeat.subst (intoRepeat.map d) f) :=
  intoRepeat.map_subst d f

/-! ### Substitution of terms -/

/-- Arithmetic terms over `n` variables. -/
inductive Term : ℕ → Type
  | var {n : ℕ} : Fin n → Term n
  | zero {n : ℕ} : Term n
  | succ {n : ℕ} : Term n → Term n

/-- Renaming the variables of a term. -/
def Term.rename {n m : ℕ} (f : Fin n → Fin m) : Term n → Term m
  | .var x => .var (f x)
  | .zero => .zero
  | .succ t => .succ (t.rename f)

/-- Substituting terms for the variables of a term. -/
def Term.subst {n m : ℕ} (σ : Fin n → Term m) : Term n → Term m
  | .var x => σ x
  | .zero => .zero
  | .succ t => .succ (t.subst σ)

/-- Lifting a substitution under one binder. -/
def liftSub {n m : ℕ} (σ : Fin n → Term m) : Fin (n + 1) → Term (m + 1) :=
  Fin.cases (.var 0) fun x => (σ x).rename Fin.succ

/-- Substituting a term for variable `0`. -/
def instantiate {n : ℕ} (t : Term n) : Fin (n + 1) → Term n :=
  Fin.cases t Term.var

theorem Term.subst_var {n : ℕ} : ∀ t : Term n, t.subst Term.var = t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg Term.succ (Term.subst_var t)

theorem Term.subst_subst {n m k : ℕ} (σ : Fin n → Term m) (τ : Fin m → Term k) :
    ∀ t : Term n, t.subst (fun x => (σ x).subst τ) = (t.subst σ).subst τ
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg Term.succ (Term.subst_subst σ τ t)

theorem Term.subst_rename_succ {n m : ℕ} (τ : Fin n → Term m) :
    ∀ t : Term n, (t.rename Fin.succ).subst (liftSub τ) = (t.subst τ).rename Fin.succ
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg Term.succ (Term.subst_rename_succ τ t)

theorem Term.subst_instantiate {n : ℕ} (s : Term n) :
    ∀ t : Term n, (t.rename Fin.succ).subst (instantiate s) = t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg Term.succ (Term.subst_instantiate s t)

theorem liftSub_var (n : ℕ) : liftSub (Term.var (n := n)) = Term.var := by
  funext x
  cases x using Fin.cases <;> rfl

theorem liftSub_comp {n m k : ℕ} (σ : Fin n → Term m) (τ : Fin m → Term k) :
    liftSub (fun x => (σ x).subst τ) = fun x => (liftSub σ x).subst (liftSub τ) := by
  funext x
  cases x using Fin.cases with
  | zero => rfl
  | succ y => exact (Term.subst_rename_succ τ (σ y)).symm

/-- Contexts of variables, with substitutions of terms. -/
abbrev substitutions : Contexts.{0} where
  Ctx := ℕ
  Hom n m := Fin n → Term m
  id _ := Term.var
  comp σ τ x := (σ x).subst τ
  Binder := Unit
  ext n _ := n + 1
  lift _ σ := liftSub σ
  lift_id n _ := liftSub_var n
  lift_comp _ σ τ := liftSub_comp σ τ

/-- Formulas over terms, with a universal quantifier. -/
inductive TFormula : ℕ → Type
  | atom {n : ℕ} : Term n → TFormula n
  | all {n : ℕ} : TFormula (n + 1) → TFormula n

/-- Substituting terms in a formula. -/
def TFormula.subst : {n m : ℕ} → (Fin n → Term m) → TFormula n → TFormula m
  | _, _, σ, .atom t => .atom (t.subst σ)
  | _, _, σ, .all A => .all (TFormula.subst (liftSub σ) A)

theorem TFormula.subst_var : ∀ {n : ℕ} (A : TFormula n), A.subst Term.var = A
  | _, .atom t => congrArg TFormula.atom (Term.subst_var t)
  | _, .all A => by
      change TFormula.all (A.subst (liftSub Term.var)) = .all A
      rw [liftSub_var, TFormula.subst_var A]

theorem TFormula.subst_subst : ∀ {n m k : ℕ} (σ : Fin n → Term m) (τ : Fin m → Term k)
    (A : TFormula n), A.subst (fun x => (σ x).subst τ) = (A.subst σ).subst τ
  | _, _, _, σ, τ, .atom t => congrArg TFormula.atom (Term.subst_subst σ τ t)
  | _, _, _, σ, τ, .all A => by
      change TFormula.all (A.subst (liftSub fun x => (σ x).subst τ)) =
        .all ((A.subst (liftSub σ)).subst (liftSub τ))
      rw [liftSub_comp, TFormula.subst_subst (liftSub σ) (liftSub τ) A]

/-- Instantiating the bound variable commutes with substitution. -/
theorem TFormula.subst_instantiate {n m : ℕ} (σ : Fin n → Term m) (A : TFormula (n + 1))
    (t : Term n) :
    (A.subst (instantiate t)).subst σ = (A.subst (liftSub σ)).subst (instantiate (t.subst σ)) := by
  rw [← TFormula.subst_subst, ← TFormula.subst_subst]
  congr 1
  funext x
  cases x using Fin.cases with
  | zero => rfl
  | succ y => exact (Term.subst_instantiate (t.subst σ) (σ y)).symm

/-- Formulas over terms as judgments in context, acted on by substitution. -/
abbrev tformulas : Judgments substitutions where
  J n := TFormula n
  act σ A := TFormula.subst σ A
  act_id A := TFormula.subst_var A
  act_comp σ τ A := TFormula.subst_subst σ τ A

/-- Rule schemas: an axiom for every atom, universal introduction through an eigenvariable, and
universal elimination at a term. -/
inductive QOp where
  | ax
  | allIntro
  | allElim

theorem inst_heq {α F : Type} (mk : α → F) {A A' : F} (same : A = A') {a a' : α} (value : a = a')
    (h : A = mk a) (h' : A' = mk a') :
    HEq (⟨a, h⟩ : {x : α // A = mk x}) (⟨a', h'⟩ : {x : α // A' = mk x}) := by
  subst same
  subst value
  rfl

/-- **First-order universal logic with substitution of terms** as a parametric signature. -/
def quantifiers : PSignature substitutions tformulas where
  Op := QOp
  Slot o := match o with
    | .ax => Empty
    | .allIntro => Unit
    | .allElim => Unit
  binds o _ := match o with
    | .ax => []
    | .allIntro => [()]
    | .allElim => []
  Inst o {n} A := match o with
    | .ax => {t : Term n // A = TFormula.atom t}
    | .allIntro => {B : TFormula (n + 1) // A = TFormula.all B}
    | .allElim => {p : TFormula (n + 1) × Term n // A = p.1.subst (instantiate p.2)}
  premise {o} {_} {_} i s := match o, i, s with
    | .ax, _, s => s.elim
    | .allIntro, i, _ => i.1
    | .allElim, i, _ => TFormula.all i.1.1
  instAct {o} {_} {_} σ {_} i := match o, i with
    | .ax, i => ⟨i.1.subst σ, congrArg (TFormula.subst σ) i.2⟩
    | .allIntro, i => ⟨i.1.subst (liftSub σ), congrArg (TFormula.subst σ) i.2⟩
    | .allElim, i => ⟨(i.1.1.subst (liftSub σ), i.1.2.subst σ),
        (congrArg (TFormula.subst σ) i.2).trans (TFormula.subst_instantiate σ i.1.1 i.1.2)⟩
  premise_act {o} _ _ _ _ i s := match o, i, s with
    | .ax, _, s => s.elim
    | .allIntro, _, _ => rfl
    | .allElim, _, _ => rfl
  instAct_id {o} {_} {_} i := by
    cases o with
    | ax =>
        obtain ⟨t, rfl⟩ := i
        exact inst_heq TFormula.atom (TFormula.subst_var _) (Term.subst_var t) _ _
    | allIntro =>
        obtain ⟨B, rfl⟩ := i
        exact inst_heq TFormula.all (TFormula.subst_var _)
          (by change B.subst (liftSub Term.var) = B; rw [liftSub_var, TFormula.subst_var]) _ _
    | allElim =>
        obtain ⟨⟨B, t⟩, rfl⟩ := i
        exact inst_heq (fun p : TFormula _ × Term _ => p.1.subst (instantiate p.2))
          (TFormula.subst_var _)
          (by
            change (B.subst (liftSub Term.var), t.subst Term.var) = (B, t)
            rw [liftSub_var, TFormula.subst_var, Term.subst_var]) _ _
  instAct_comp {o} {_} {_} {_} σ τ {_} i := by
    cases o with
    | ax =>
        obtain ⟨t, rfl⟩ := i
        exact inst_heq TFormula.atom (TFormula.subst_subst σ τ _) (Term.subst_subst σ τ t) _ _
    | allIntro =>
        obtain ⟨B, rfl⟩ := i
        exact inst_heq TFormula.all (TFormula.subst_subst σ τ _)
          (by
            change B.subst (liftSub fun x => (σ x).subst τ) =
              (B.subst (liftSub σ)).subst (liftSub τ)
            rw [liftSub_comp, TFormula.subst_subst]) _ _
    | allElim =>
        obtain ⟨⟨B, t⟩, rfl⟩ := i
        exact inst_heq (fun p : TFormula _ × Term _ => p.1.subst (instantiate p.2))
          (TFormula.subst_subst σ τ _)
          (by
            change (B.subst (liftSub fun x => (σ x).subst τ), t.subst fun x => (σ x).subst τ) =
              ((B.subst (liftSub σ)).subst (liftSub τ), (t.subst σ).subst τ)
            rw [liftSub_comp, TFormula.subst_subst, Term.subst_subst]) _ _

/-- The atom at the eigenvariable, in a context of one variable. -/
def atomVar : Derivation quantifiers.signature ⟨(1 : ℕ), TFormula.atom (Term.var 0)⟩ :=
  Derivation.node (S := quantifiers.signature)
    (judgment := ⟨(1 : ℕ), TFormula.atom (Term.var 0)⟩)
    ⟨QOp.ax, ⟨Term.var 0, rfl⟩⟩ fun s => (s : Empty).elim

/-- Its universal closure. -/
def allAtomVar :
    Derivation quantifiers.signature ⟨(0 : ℕ), TFormula.all (TFormula.atom (Term.var 0))⟩ :=
  Derivation.node (S := quantifiers.signature)
    (judgment := ⟨(0 : ℕ), TFormula.all (TFormula.atom (Term.var 0))⟩)
    ⟨QOp.allIntro, ⟨TFormula.atom (Term.var 0), rfl⟩⟩ fun _ => atomVar

/-- **Universal elimination** at the term `1`. -/
def eliminated : Derivation quantifiers.signature ⟨(0 : ℕ), TFormula.atom (Term.succ Term.zero)⟩ :=
  Derivation.node (S := quantifiers.signature)
    (judgment := ⟨(0 : ℕ), TFormula.atom (Term.succ Term.zero)⟩)
    ⟨QOp.allElim, ⟨(TFormula.atom (Term.var 0), Term.succ Term.zero), rfl⟩⟩ fun _ => allAtomVar

/-- **The substitution lemma instantiates the eigenvariable**: substituting the term `1` for the
variable of the derivation of its atom gives a derivation of the same judgment as universal
elimination does. -/
def instantiated :
    Derivation quantifiers.signature ⟨(0 : ℕ), TFormula.atom (Term.succ Term.zero)⟩ :=
  quantifiers.subst atomVar (Δ := (0 : ℕ)) fun _ => Term.succ Term.zero

/-- **A rule instance not stable under renaming**: an axiom for the atom at variable `0` only. -/
def zeroOnly : Signature.{0} where
  Judgment := Σ n : ℕ, Formula n
  Rule p := {h : 0 < p.1 // p.2 = Formula.atom ⟨0, h⟩}
  Premise _ := Empty
  hypothesis _ e := e.elim

theorem zeroOnly_derivable : Nonempty (Derivation zeroOnly ⟨1, Formula.atom 0⟩) :=
  ⟨Derivation.node (S := zeroOnly) (judgment := ⟨1, Formula.atom 0⟩) ⟨Nat.zero_lt_one, rfl⟩
    fun e => e.elim⟩

/-- **Without stability under renaming the substitution lemma fails**: the renaming `0 ↦ 1` of
the derivable atom at `0` is not derivable. -/
theorem zeroOnly_not_derivable : ¬ Nonempty (Derivation zeroOnly ⟨2, Formula.atom 1⟩) := by
  rintro ⟨d⟩
  match d with
  | .node r _ =>
      obtain ⟨_, same⟩ := r
      exact absurd (congrArg Fin.val (Formula.atom.inj same)) Nat.one_ne_zero

end Controls

end Mettapedia.TypeTheory.ParametricJudgment
