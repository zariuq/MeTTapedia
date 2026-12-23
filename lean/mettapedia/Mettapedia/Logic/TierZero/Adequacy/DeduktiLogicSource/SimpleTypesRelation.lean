module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesConversion
public import Mettapedia.GSLT.Dedukti.RuleTyping

/-!
# Which terms belong to a type of `simpleTypes`

A type of `simpleTypes` is read in simple type theory by a relation between worlds, types and sets of terms. A world
(`World`) is a list of free variables of simple type theory and a list of hypotheses over them. `Describes sorts W A P`
says that `A` is a type at the world `W` and that `P` tells which terms belong to it:

* to `Set` belong the simple types, up to conversion;
* to `El σ` belong the terms of the simple type `σ` with `⇒` and `∀` only, up to conversion;
* to `Prf φ` belongs every term if simple type theory proves `φ` from the hypotheses of `W`, and no term otherwise;
* to a product `Πx:D. B` that is none of these belong the functions that take each argument that belongs to `D` to a
  term that belongs to `B`, at every extension of the world. Here the argument has to belong to `D` at every further
  extension;
* to a sort belongs what `sorts` says.

The clause for `Prf φ` speaks about provability and does not look at `φ`, so nothing recurs over a quantifier over
propositions. The same clauses are used at three levels (`noSort`, `typeSort`, `bothSorts`): the types of a level are
the elements of a sort at the next one. `Belongs W t A` is the relation at the last level.

A type determines its terms (`Describes.unique`): two convertible types have the same ones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.Logic
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst subst0)
open Mettapedia.GSLT.Dedukti hiding Step
open Mettapedia.GSLT.Dedukti.HOLHub
open Calculus

/-! ## Worlds and their extensions -/

/-- Free variables of simple type theory, and hypotheses over them. -/
structure World where
  context : HOL.Ctx Unit
  hypotheses : List (HOL.Formula NoConstant context)

/-- **An extension of a world**: a renaming of the variables that keeps the hypotheses. `place` is the same renaming for
the indices of the calculus. -/
structure Extension (W W' : World) where
  rename : HOL.Rename Unit W.context W'.context
  place : Nat → Nat
  place_var : ∀ {σ : HOL.Ty Unit} (v : HOL.Var W.context σ), place (varIndex v) = varIndex (rename v)
  kept : ∀ δ ∈ W.hypotheses, HOL.rename rename δ ∈ W'.hypotheses

namespace Extension

variable {W W' W'' : World}

/-- The renaming of a term of the calculus. -/
def term (e : Extension W W') (t : LF.Term) : LF.Term := inst (fun i => .var (e.place i)) t

/-- The renaming of a term below a binder. -/
def below (e : Extension W W') (t : LF.Term) : LF.Term := instantiate (fun i => .var (e.place i)) 1 t

/-- No extension. -/
def refl (W : World) : Extension W W where
  rename := fun v => v
  place := fun i => i
  place_var := fun _ => rfl
  kept := fun δ member => (congrArg (· ∈ W.hypotheses) (HOL.rename_id δ)).mpr member

/-- Two extensions, one after the other. -/
def trans (e : Extension W W') (e' : Extension W' W'') : Extension W W'' where
  rename := fun v => e'.rename (e.rename v)
  place := fun i => e'.place (e.place i)
  place_var := fun v => (congrArg e'.place (e.place_var v)).trans (e'.place_var _)
  kept := fun δ member =>
    (congrArg (· ∈ W''.hypotheses) (HOL.rename_comp e'.rename e.rename δ)).mp (e'.kept _ (e.kept δ member))

theorem term_inst (e : Extension W W') (γ : Nat → LF.Term) (t : LF.Term) :
    e.term (inst γ t) = inst (fun i => e.term (γ i)) t := instantiate_instantiate _ γ t 0 0

theorem below_instantiate (e : Extension W W') (γ : Nat → LF.Term) (t : LF.Term) :
    e.below (instantiate γ 1 t) = instantiate (fun i => e.term (γ i)) 1 t := instantiate_instantiate _ γ t 0 1

theorem term_term (e : Extension W W') (e' : Extension W' W'') (t : LF.Term) :
    e'.term (e.term t) = (e.trans e').term t :=
  (term_inst e' _ t).trans (congrArg (inst · t) (funext fun _ => inst_var _ _))

theorem term_refl (t : LF.Term) : (refl W).term t = t := instantiate_self t 0

theorem below_refl (t : LF.Term) : (refl W).below t = t := instantiate_self t 1

theorem term_closed (e : Extension W W') {t : LF.Term} (closed : LF.WellScoped 0 t) : e.term t = t :=
  Dedukti.Closed.inst closed _

theorem term_conv (e : Extension W W') {s t : LF.Term} (h : Conv simpleTypes s t) :
    Conv simpleTypes (e.term s) (e.term t) := h.instantiate closedBodies _ 0

theorem below_conv (e : Extension W W') {s t : LF.Term} (h : Conv simpleTypes s t) :
    Conv simpleTypes (e.below s) (e.below t) := h.instantiate closedBodies _ 1

/-- Renaming a term of simple type theory and renaming its translation is the same. -/
theorem term_termOf (e : Extension W W') {τ : HOL.Ty Unit} {t : HOL.Term NoConstant W.context τ} (h : Minimal t) :
    e.term (termOf t) = termOf (HOL.rename e.rename t) := by
  have general : ∀ {Γ : HOL.Ctx Unit} {τ : HOL.Ty Unit} (t : HOL.Term NoConstant Γ τ), Minimal t →
      ∀ {Γ' : HOL.Ctx Unit} (ρ : HOL.Rename Unit Γ Γ') (γ : Nat → LF.Term) (depth : Nat),
        (∀ {σ : HOL.Ty Unit} (v : HOL.Var Γ σ), instantiate γ depth (.var (varIndex v)) = .var (varIndex (ρ v))) →
          instantiate γ depth (termOf t) = termOf (HOL.rename ρ t) := by
    intro Γ τ t
    have closed (γ : Nat → LF.Term) (depth : Nat) (σ : HOL.Ty Unit) :
        instantiate γ depth (codeOf σ) = codeOf σ := instantiate_of_wellScoped (codeOf_closed σ) γ (Nat.zero_le _)
    have lifted : ∀ {Γ Γ' : HOL.Ctx Unit} {ρ : HOL.Rename Unit Γ Γ'} {γ : Nat → LF.Term} {depth : Nat}
        {σ : HOL.Ty Unit},
        (∀ {σ : HOL.Ty Unit} (v : HOL.Var Γ σ), instantiate γ depth (.var (varIndex v)) = .var (varIndex (ρ v))) →
          ∀ {τ : HOL.Ty Unit} (v : HOL.Var (σ :: Γ) τ),
            instantiate γ (depth + 1) (.var (varIndex v)) = .var (varIndex (HOL.Rename.lift ρ v)) := by
      intro _ _ _ γ depth _ images _ v
      cases v with
      | vz => simp [instantiate, varIndex, HOL.Rename.lift]
      | vs v =>
        have h := instantiate_lift γ (.var (varIndex v)) 1 0 depth (Nat.zero_le _)
        rw [images v] at h
        exact h
    induction t with
    | var v => exact fun _ _ _ _ _ images => images v
    | const c => exact Empty.elim c
    | app _ _ f a =>
      exact fun h _ ρ γ depth images => congrArg₂ LF.Term.app (f h.1 ρ γ depth images) (a h.2 ρ γ depth images)
    | @lam σ _ _ _ t =>
      exact fun h _ ρ γ depth images => congrArg₂ (fun A b => LF.Term.lam (el A) b) (closed γ depth σ)
        (t h (HOL.Rename.lift ρ) γ (depth + 1) (lifted images))
    | imp _ _ p q =>
      exact fun h _ ρ γ depth images => congrArg₂ imp (p h.1 ρ γ depth images) (q h.2 ρ γ depth images)
    | @all σ _ _ p =>
      exact fun h _ ρ γ depth images =>
        (congrArg₂ (fun A b => all A (.lam (el (instantiate γ depth (codeOf σ))) b)) (closed γ depth σ)
          (p h (HOL.Rename.lift ρ) γ (depth + 1) (lifted images))).trans
            (congrArg (fun A => all (codeOf σ) (.lam (el A) _)) (closed γ depth σ))
    | _ => exact fun h => h.elim
  exact general t h e.rename _ 0 fun v => (inst_var _ _).trans (congrArg LF.Term.var (e.place_var v))

end Extension

/-- One more free variable, of the simple type `σ`. -/
def World.addVariable (W : World) (σ : HOL.Ty Unit) : World := ⟨σ :: W.context, HOL.weakenHyps W.hypotheses⟩

/-- One more hypothesis. -/
def World.addHypothesis (W : World) (φ : HOL.Formula NoConstant W.context) : World := ⟨W.context, φ :: W.hypotheses⟩

def Extension.variable (W : World) (σ : HOL.Ty Unit) : Extension W (W.addVariable σ) where
  rename := HOL.Rename.weaken
  place := Nat.succ
  place_var := fun _ => rfl
  kept := fun _ member => List.mem_map_of_mem member

def Extension.hypothesis (W : World) (φ : HOL.Formula NoConstant W.context) : Extension W (W.addHypothesis φ) where
  rename := fun v => v
  place := fun i => i
  place_var := fun _ => rfl
  kept := fun δ member => (congrArg (· ∈ φ :: W.hypotheses) (HOL.rename_id δ)).mpr (List.mem_cons_of_mem φ member)

/-! ## The relation -/

/-- The types whose terms simple type theory describes itself. -/
inductive Basic (W : World) : Type where
  | set
  | el (σ : HOL.Ty Unit)
  | prf (φ : HOL.Formula NoConstant W.context) (minimal : Minimal φ)

namespace Basic
variable {W : World}

def type : Basic W → LF.Term
  | .set => Calculus.set
  | .el σ => Calculus.el (codeOf σ)
  | .prf φ _ => Calculus.prf (termOf φ)

/-- The terms that belong to such a type. For `Prf φ` the term does not matter. -/
def Has : Basic W → LF.Term → Prop
  | .set, t => ∃ σ : HOL.Ty Unit, Conv simpleTypes t (codeOf σ)
  | .el σ, t => ∃ u : HOL.Term NoConstant W.context σ, Minimal u ∧ Conv simpleTypes t (termOf u)
  | .prf φ _, _ => Nonempty (HOL.ProofSyntaxModulo [] W.hypotheses φ)

end Basic

/-- What the sorts contain. -/
abbrev Sorts := LF.Srt → Option (World → LF.Term → Prop)

/-- `u` belongs to the domain of a product at the extension `e` and at every further one, where `R` tells which terms
belong to the domain at each extension. -/
def Persists {W W' : World} (R : ∀ W' : World, Extension W W' → LF.Term → Prop) (e : Extension W W') (u : LF.Term) :
    Prop :=
  ∀ (W'' : World) (e' : Extension W' W''), R W'' (e.trans e') (e'.term u)

/-- **`P` tells which terms belong to the type `A` at the world `W`.** -/
inductive Describes (sorts : Sorts) : World → LF.Term → (LF.Term → Prop) → Prop
  | sort {W : World} {A : LF.Term} {s : LF.Srt} {Q : World → LF.Term → Prop} :
      sorts s = some Q → Conv simpleTypes A (.srt s) → Describes sorts W A (Q W)
  | basic {W : World} {A : LF.Term} (b : Basic W) : Conv simpleTypes A b.type → Describes sorts W A b.Has
  | pi {W : World} {A D B : LF.Term} {R : ∀ W' : World, Extension W W' → LF.Term → Prop}
      {S : ∀ W' : World, Extension W W' → LF.Term → LF.Term → Prop} :
      Conv simpleTypes A (.pi D B) → (∀ b : Basic W, ¬ Conv simpleTypes A b.type) →
      (∀ (W' : World) (e : Extension W W'), Describes sorts W' (e.term D) (R W' e)) →
      (∀ (W' : World) (e : Extension W W') (u : LF.Term), Persists R e u →
        Describes sorts W' (subst0 u (e.below B)) (S W' e u)) →
      Describes sorts W A fun t =>
        ∀ (W' : World) (e : Extension W W') (u : LF.Term), Persists R e u → S W' e u (.app (e.term t) u)

namespace Describes

variable {sorts : Sorts} {W : World} {A B : LF.Term} {P Q : LF.Term → Prop}

/-- Convertible types have the same terms, first half: a description of one is a description of the other. -/
theorem conv_type (h : Describes sorts W A P) (same : Conv simpleTypes A B) : Describes sorts W B P := by
  have back := Relation.EqvGen.symm _ _ same
  cases h with
  | sort known h => exact .sort known (.trans _ _ _ back h)
  | basic b h => exact .basic b (.trans _ _ _ back h)
  | pi h none domain body => exact .pi (.trans _ _ _ back h) (fun b k => none b (.trans _ _ _ same k)) domain body

/-- What belongs to a type is closed under conversion, if this holds for the sorts. -/
theorem conv_term (stable : ∀ s Q, sorts s = some Q → ∀ W A B, Conv simpleTypes A B → Q W A → Q W B)
    (h : Describes sorts W A P) : ∀ {t t' : LF.Term}, Conv simpleTypes t t' → P t → P t' := by
  induction h with
  | sort known _ => exact fun same => stable _ _ known _ _ _ same
  | basic b _ =>
    intro _ _ same has
    have back := Relation.EqvGen.symm _ _ same
    cases b with
    | set => exact has.imp fun _ h => .trans _ _ _ back h
    | el _ => exact has.imp fun _ h => ⟨h.1, .trans _ _ _ back h.2⟩
    | prf _ _ => exact has
  | pi _ _ _ _ _ body =>
    exact fun same has W' e u persists =>
      body W' e u persists (Conv.app (e.term_conv same) (.refl _)) (has W' e u persists)

/-- More sorts, the same types and more. -/
theorem mono {sorts' : Sorts} (more : ∀ s Q, sorts s = some Q → sorts' s = some Q) (h : Describes sorts W A P) :
    Describes sorts' W A P := by
  induction h with
  | sort known same => exact .sort (more _ _ known) same
  | basic b same => exact .basic b same
  | pi same none _ _ domain body => exact .pi same none domain body

end Describes

theorem Basic.not_srt {W : World} {s : LF.Srt} : ∀ b : Basic W, ¬ Conv simpleTypes (.srt s) b.type
  | .set => srt_ne_set
  | .el _ => srt_ne_el
  | .prf _ minimal => srt_ne_prf minimal

theorem Basic.unique {W : World} : ∀ b b' : Basic W, Conv simpleTypes b.type b'.type → ∀ t, b.Has t ↔ b'.Has t
  | .set, .set, _, _ => Iff.rfl
  | .el _, .el _, same, _ => by obtain rfl := el_injective same; rfl
  | .prf _ left, .prf _ right, same, _ =>
    ⟨Nonempty.map (.convert (prf_injective left right same)),
      Nonempty.map (.convert (.symm _ _ (prf_injective left right same)))⟩
  | .set, .el _, same, _ => absurd same set_ne_el
  | .el _, .set, same, _ => absurd (.symm _ _ same) set_ne_el
  | .set, .prf _ minimal, same, _ => absurd same (set_ne_prf minimal)
  | .prf _ minimal, .set, same, _ => absurd (.symm _ _ same) (set_ne_prf minimal)
  | .el _, .prf _ minimal, same, _ => absurd same (el_ne_prf minimal)
  | .prf _ minimal, .el _, same, _ => absurd (.symm _ _ same) (el_ne_prf minimal)

/-- **A type determines its terms**: two descriptions of convertible types agree. -/
theorem Describes.unique {sorts : Sorts} {W : World} {A : LF.Term} {P : LF.Term → Prop}
    (first : Describes sorts W A P) :
    ∀ {B : LF.Term} {Q : LF.Term → Prop}, Conv simpleTypes A B → Describes sorts W B Q → ∀ t, P t ↔ Q t := by
  induction first with
  | sort known left =>
    intro B Q same second t
    have left := Relation.EqvGen.trans _ _ _ (.symm _ _ left) same
    cases second with
    | sort known' right =>
      cases Conv.srt_injective confluent headed (.trans _ _ _ left right)
      cases known.symm.trans known'
      rfl
    | basic b right => exact absurd (.trans _ _ _ left right) b.not_srt
    | pi right _ _ _ => exact absurd (.trans _ _ _ left right) srt_ne_pi
  | basic b left =>
    intro B Q same second t
    have left := Relation.EqvGen.trans _ _ _ (.symm _ _ left) same
    cases second with
    | sort _ right => exact absurd (.symm _ _ (.trans _ _ _ left right)) b.not_srt
    | basic b' right => exact b.unique b' (.trans _ _ _ left right) t
    | pi _ none _ _ => exact absurd (.symm _ _ left) (none b)
  | @pi W A D B R S left none _ _ ihDomain ihBody =>
    intro B' Q same second t
    cases second with
    | sort _ right =>
      exact absurd (.symm _ _ (.trans _ _ _ (.symm _ _ left) (.trans _ _ _ same right))) srt_ne_pi
    | basic b right => exact absurd (.trans _ _ _ same right) (none b)
    | @pi _ _ D' B' R' S' right _ domain body =>
      have parts := Conv.pi_injective confluent headed (.trans _ _ _ (.symm _ _ left) (.trans _ _ _ same right))
      have persists {W' : World} (e : Extension W W') (u : LF.Term) : Persists R e u ↔ Persists R' e u :=
        forall₂_congr fun W'' e' => ihDomain W'' (e.trans e') ((e.trans e').term_conv parts.1) (domain _ _) _
      refine forall₃_congr fun W' e u => ⟨fun h persists' => ?_, fun h persists' => ?_⟩
      · exact (ihBody W' e u ((persists e u).mpr persists') ((e.below_conv parts.2).subst closedBodies 0 u)
          (body W' e u persists') _).mp (h ((persists e u).mpr persists'))
      · exact (ihBody W' e u persists' ((e.below_conv parts.2).subst closedBodies 0 u)
          (body W' e u ((persists e u).mp persists')) _).mpr (h ((persists e u).mp persists'))

/-! ## The three levels -/

/-- `A` is a type at the world `W`. -/
def IsType (sorts : Sorts) (W : World) (A : LF.Term) : Prop := ∃ P, Describes sorts W A P

/-- The first level: no sort is a type. -/
def noSort : Sorts := fun _ => none

/-- The second level: `Type` contains the types of the first level. -/
def typeSort : Sorts
  | .type => some (IsType noSort)
  | .kind => none

/-- The third level: `Type` as before, and `Kind` contains the types of the second level. -/
def bothSorts : Sorts
  | .type => some (IsType noSort)
  | .kind => some (IsType typeSort)

theorem noSort_le {sorts : Sorts} (s : LF.Srt) (Q : World → LF.Term → Prop) (known : noSort s = some Q) :
    sorts s = some Q := nomatch known

theorem typeSort_le : ∀ (s : LF.Srt) (Q : World → LF.Term → Prop), typeSort s = some Q → bothSorts s = some Q
  | .type, _, known => known

/-- **The term `t` belongs to the type `A` at the world `W`.** -/
def Belongs (W : World) (t A : LF.Term) : Prop := ∃ P, Describes bothSorts W A P ∧ P t

section
variable {W : World} {A B t t' : LF.Term}

theorem IsType.conv {sorts : Sorts} (h : IsType sorts W A) (same : Conv simpleTypes A B) : IsType sorts W B :=
  h.imp fun _ describes => describes.conv_type same

theorem Describes.conv_element {P : LF.Term → Prop} (h : Describes bothSorts W A P) (same : Conv simpleTypes t t')
    (has : P t) : P t' := by
  refine h.conv_term (fun s Q known W A B same k => ?_) same has
  cases s <;> cases known <;> exact IsType.conv k same

theorem Belongs.conv (h : Belongs W t A) (terms : Conv simpleTypes t t') (types : Conv simpleTypes A B) :
    Belongs W t' B :=
  h.imp fun _ h => ⟨h.1.conv_type types, h.1.conv_element terms h.2⟩

/-- What belongs to `Set`, to `El σ` and to `Prf φ`. -/
theorem belongs_basic (b : Basic W) (same : Conv simpleTypes A b.type) : Belongs W t A ↔ b.Has t :=
  ⟨fun ⟨_, describes, has⟩ => (describes.unique same (.basic b (.refl _)) t).mp has,
    fun has => ⟨_, .basic b same, has⟩⟩

/-- To `Type` belong the types of the first level. -/
theorem belongs_type : Belongs W A (.srt .type) ↔ IsType noSort W A :=
  ⟨fun ⟨_, describes, has⟩ =>
      (describes.unique (.refl _) (.sort (s := .type) (Q := IsType noSort) rfl (.refl _)) A).mp has,
    fun h => ⟨_, .sort (s := .type) (Q := IsType noSort) rfl (.refl _), h⟩⟩

/-- To `Kind` belong the types of the second level. -/
theorem belongs_kind : Belongs W A (.srt .kind) ↔ IsType typeSort W A :=
  ⟨fun ⟨_, describes, has⟩ =>
      (describes.unique (.refl _) (.sort (s := .kind) (Q := IsType typeSort) rfl (.refl _)) A).mp has,
    fun h => ⟨_, .sort (s := .kind) (Q := IsType typeSort) rfl (.refl _), h⟩⟩

end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
