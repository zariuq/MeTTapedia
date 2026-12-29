module

public import Mettapedia.Logic.Relation.Normalization
public import Mettapedia.Logic.Relation.Development
public import Mettapedia.Logic.Relation.DeclaredConversion
public import Mettapedia.Logic.Relation.PathConfluence
public import Mettapedia.OSLF.Syntax.BindingSignature
public import Mettapedia.OSLF.Syntax.ContextualMetavariableAssignment
public import Mettapedia.OSLF.Syntax.EquationalQuotient

/-!
# Orthogonal Higher-Order Confluence and Church-Rosser Joinability

This module proves confluence and the Church-Rosser equivalence between
symmetric conversion (`EqvGen` and contextual `EqClosure`) and two-sided
forward joinability (`PairJoinable` and `Relation.Join (ReflTransGen Step)`)
for unconditional orthogonal higher-order rewrite systems over arbitrary free
many-sorted binding signatures, with no termination assumption.

## Structure

1. **Abstract Church-Rosser and pair-reduction bridge**: two-sided forward
   pair stepping (`PairStep`, `PairJoinable`), equivalence with `Relation.Join`,
   `Confluent ↔ ChurchRosser`, bridges to `DeclaredConversion.ConversionRules`
   and `PathConfluence.joinZigzag`.
2. **Higher-order rewrite systems on binding signatures**: `HORule`, rigid-root
   patterns, fully-extended bijective Miller spines (`IsFullyExtendedMiller`),
   left-linearity (`IsLeftLinear`), no extra right-hand metavariables
   (`RhsVarsInLhs`), non-overlappingness (`NonOverlapping`) plus a decidable
   syntactic sufficient criterion (`syntacticallyNonOverlapping`), contextual
   reduction (`Step`) under constructors and declared binders, and the exact
   bridge to `Mettapedia.OSLF.Binding.EqClosure`.
3. **Parallel reduction and orthogonal confluence**: simultaneous parallel
   reduction (`ParStep`, `ParArgs`), stability under renaming, object
   substitution, and contextual metavariable instantiation, unique Miller
   pattern matching, orthogonal pattern decomposition, the one-step parallel
   diamond (`parStep_diamond`) by structural size induction without termination,
   and the main confluence / Church-Rosser / pair-joinability / equational
   closure theorems.
4. **Positive controls**: untyped lambda calculus with beta-reduction (including
   non-termination via `Ω` and reduction strictly beneath binders), plus a
   multi-rule two-binder system (`Swap2`) exercising a nontrivial binder
   permutation (`swapRenEquiv`) and `syntacticallyNonOverlapping`.
5. **Negative controls and structural boundary control**: seven isolated
   confluence counterexamples (`NegLeftLinear`, `NegMillerSpine`,
   `NegRootOverlap`, `NegSubtermOverlap`, `NegExtraRhs`, `NegAmbientLaw`,
   `NegConditional`) establishing strict necessity of each independent
   requirement, together with one structural boundary control
   (`BoundaryFullExtended`) documenting why full extendedness is conservatively
   enforced to guarantee escape-free bijective matching and prevent upward
   redex creation rather than being strictly minimal for confluence once full
   `NonOverlapping` holds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Syntax.OrthogonalHOConfluence

open _root_.Relation
open Mettapedia.Logic.Relation
open Mettapedia.OSLF.Binding hiding Step

universe u v

/-! ## Section 1: Abstract Church-Rosser and Two-Sided Forward Pair-Reduction Bridge -/

section AbstractPairBridge

variable {α : Type u}

/-- One forward step on either component of a pair `(x, y)`. -/
inductive PairStep (r : α → α → Prop) : (α × α) → (α × α) → Prop where
  | left {x x' y : α} : r x x' → PairStep r (x, y) (x', y)
  | right {x y y' : α} : r y y' → PairStep r (x, y) (x, y')

/-- Two elements are forward pair-joinable when `(x, y)` reduces by `PairStep r`
to a diagonal pair `(z, z)`. -/
def PairJoinable (r : α → α → Prop) (x y : α) : Prop :=
  ∃ z : α, ReflTransGen (PairStep r) (x, y) (z, z)

/-- Church-Rosser property: every symmetric zigzag conversion joins forward. -/
def ChurchRosser (r : α → α → Prop) : Prop :=
  ∀ x y : α, EqvGen r x y → Relation.Join (ReflTransGen r) x y

theorem pairStep_left_path {r : α → α → Prop} {x x' y : α}
    (h : ReflTransGen r x x') : ReflTransGen (PairStep r) (x, y) (x', y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.left step)

theorem pairStep_right_path {r : α → α → Prop} {x y y' : α}
    (h : ReflTransGen r y y') : ReflTransGen (PairStep r) (x, y) (x, y') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.right step)

/-- Multi-step pair reduction is exactly independent multi-step reduction on
both components. -/
theorem pairStep_reflTransGen_iff {r : α → α → Prop} {p q : α × α} :
    ReflTransGen (PairStep r) p q ↔
      ReflTransGen r p.1 q.1 ∧ ReflTransGen r p.2 q.2 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.refl, .refl⟩
    | tail _ step ih =>
        cases step with
        | left hStep => exact ⟨ih.1.tail hStep, ih.2⟩
        | right hStep => exact ⟨ih.1, ih.2.tail hStep⟩
  · rintro ⟨h1, h2⟩
    rcases p with ⟨x, y⟩
    rcases q with ⟨x', y'⟩
    exact (pairStep_left_path h1).trans (pairStep_right_path h2)

/-- Forward pair-joinability is equivalent to having a common forward reduct. -/
theorem pairJoinable_iff_join {r : α → α → Prop} {x y : α} :
    PairJoinable r x y ↔ Relation.Join (ReflTransGen r) x y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hx, hy⟩ := pairStep_reflTransGen_iff.mp hz
    exact ⟨z, hx, hy⟩
  · rintro ⟨z, hx, hy⟩
    exact ⟨z, pairStep_reflTransGen_iff.mpr ⟨hx, hy⟩⟩

/-- Confluence and the Church-Rosser property are equivalent without any
termination assumption. -/
theorem confluent_iff_churchRosser {r : α → α → Prop} :
    Confluent r ↔ ChurchRosser r := by
  constructor
  · intro hConf x y hEqv
    exact hConf.eqvGen_iff_join.mp hEqv
  · intro hCR source left right hL hR
    exact hCR left right
      (EqvGen.trans _ source _
        (EqvGen.symm _ _ (EqvGen.reflTransGen_le_eqvGen r _ _ hL))
        (EqvGen.reflTransGen_le_eqvGen r _ _ hR))

/-- Under confluence, two-sided forward pair-joinability coincides with
symmetric zigzag conversion `EqvGen`. -/
theorem pairJoinable_iff_eqvGen_of_confluent {r : α → α → Prop}
    (hConf : Confluent r) {x y : α} :
    PairJoinable r x y ↔ EqvGen r x y :=
  pairJoinable_iff_join.trans hConf.eqvGen_iff_join.symm

/-- Bridge to `DeclaredConversion.ConversionRules`: when the contextual step is
confluent, declared five-rule conversion coincides with forward pair-joinability. -/
theorem pairJoinable_iff_conversionRules_of_confluent
    {F : DeclaredConversion.Frames.{u, v} α} {laws : α → α → Prop}
    (hConf : Confluent (DeclaredConversion.Contextual F laws)) {x y : α} :
    PairJoinable (DeclaredConversion.Contextual F laws) x y ↔
      DeclaredConversion.ConversionRules F laws x y :=
  (pairJoinable_iff_eqvGen_of_confluent hConf).trans DeclaredConversion.conversionRules_iff.symm

/-- Constructive quiver bridge: a one-step `PathConfluence.DiamondOperation`
turns any explicit symmetric zigzag path directly into a forward pair-join. -/
theorem pairJoinable_of_joinZigzag {V : Type u} [Quiver.{v} V]
    (diamond : PathConfluence.DiamondOperation V)
    {source target : Quiver.Symmetrify V} (path : Quiver.Path source target) :
    PairJoinable (fun a b : V => Nonempty (a ⟶ b)) source target :=
  pairJoinable_iff_join.mpr (PathConfluence.joinZigzag_support diamond path)

/-- A one-step `PathConfluence.DiamondOperation` yields relational confluence
of its propositional edge support. -/
theorem confluent_of_diamondOperation {V : Type u} [Quiver.{v} V]
    (diamond : PathConfluence.DiamondOperation V) :
    Confluent (fun a b : V => Nonempty (a ⟶ b)) := by
  apply confluent_of_diamond
  intro source left right ⟨eL⟩ ⟨eR⟩
  let sq := diamond eL eR
  exact ⟨sq.common, ⟨sq.fromLeft⟩, ⟨sq.fromRight⟩⟩

/-- Combined quiver bridge: under a one-step `DiamondOperation`, forward
pair-joinability coincides with `EqvGen` of the edge support. -/
theorem pairJoinable_iff_eqvGen_of_diamondOperation {V : Type u} [Quiver.{v} V]
    (diamond : PathConfluence.DiamondOperation V) {x y : V} :
    PairJoinable (fun a b : V => Nonempty (a ⟶ b)) x y ↔
      EqvGen (fun a b : V => Nonempty (a ⟶ b)) x y :=
  pairJoinable_iff_eqvGen_of_confluent (confluent_of_diamondOperation diamond)

/-- Two distinct normal elements cannot have a common forward reduct. -/
theorem not_join_of_normal_ne {r : α → α → Prop} {a b : α}
    (ha : IsNormal r a) (hb : IsNormal r b) (hne : a ≠ b) :
    ¬ Relation.Join (ReflTransGen r) a b := by
  rintro ⟨z, haz, hbz⟩
  exact hne ((ha.reflTransGen_eq haz).symm.trans (hb.reflTransGen_eq hbz))

/-- Two distinct normal elements are not forward pair-joinable. -/
theorem not_pairJoinable_of_normal_ne {r : α → α → Prop} {a b : α}
    (ha : IsNormal r a) (hb : IsNormal r b) (hne : a ≠ b) :
    ¬ PairJoinable r a b :=
  fun h => not_join_of_normal_ne ha hb hne (pairJoinable_iff_join.mp h)

end AbstractPairBridge

/-! ## Section 2: Higher-Order Binding Rewrite Systems and Orthogonal Admission -/

section HORewriteSystems

variable {S : Signature}

/-- Finite constructive choice over `Fin n` in `Prop`. -/
theorem fin_choice_prop {n : Nat} {α : Fin n → Type u} {P : (i : Fin n) → α i → Prop}
    (h : ∀ i, ∃ x, P i x) : ∃ f : (i : Fin n) → α i, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
      obtain ⟨x0, hx0⟩ := h 0
      obtain ⟨fRest, hfRest⟩ := ih (α := fun i => α i.succ) (P := fun i => P i.succ)
        (fun i => h i.succ)
      refine ⟨Fin.cases x0 fRest, ?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · exact hx0
      · intro j; exact hfRest j

/-- The empty substitution out of the empty context. -/
abbrev emptySub {Γ : Ctx S} : Sub S [] Γ :=
  fun _ v => nomatch v

/-- The identity substitution on a context. -/
abbrev idSub {Γ : Ctx S} : Sub S Γ Γ :=
  fun _ v => Term.var v

/-- Instantiate a closed-in-object-variables schema term in ambient context `Γ`. -/
def instClosed {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {s : S.Srt}
    (t : Term (withMetas S M) [] s) : Term S Γ s :=
  ContextualAssignment.instantiate body idSub emptySub t

/-- Instantiate a schema term under local binder context `Ξ` in ambient context `Γ`. -/
def instAt {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {Ξ : Ctx S} {s : S.Srt}
    (t : Term (withMetas S M) Ξ s) : Term S (Ξ ++ Γ) s :=
  ContextualAssignment.instantiate body
    (fun _ y => Term.var (weakenVar Ξ y))
    (fun _ x => Term.var (injPrefix Ξ x)) t

theorem instAt_nil {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {s : S.Srt}
    (t : Term (withMetas S M) [] s) :
    instAt body t = instClosed body t := by
  unfold instAt instClosed
  congr 1
  funext _ v
  exact nomatch v

/-! ### Context Partitions and Bijective Renamings -/

/-- A sort-preserving bijection between two contexts. -/
structure RenEquiv (S : Signature) (Γ Δ : Ctx S) where
  toFun : Ren S Γ Δ
  invFun : Ren S Δ Γ
  left_inv : ∀ s (v : Var Γ s), invFun s (toFun s v) = v
  right_inv : ∀ s (w : Var Δ s), toFun s (invFun s w) = w

/-- A context partition splitting `Δ` bijectively into a local binder part `Ξ`
and an ambient part `Γ`. Carrying this partition avoids context-associativity
casts when descending beneath binders during instantiation. -/
structure CtxPartition (S : Signature) (Ξ Γ Δ : Ctx S) where
  inLocal : Ren S Ξ Δ
  inAmbient : Ren S Γ Δ
  split : (s : S.Srt) → Var Δ s → Var Ξ s ⊕ Var Γ s
  split_inLocal : ∀ s (x : Var Ξ s), split s (inLocal s x) = .inl x
  split_inAmbient : ∀ s (y : Var Γ s), split s (inAmbient s y) = .inr y
  join_split : ∀ s (z : Var Δ s),
    match split s z with
    | .inl x => inLocal s x = z
    | .inr y => inAmbient s y = z

theorem join_splitVar :
    ∀ (bs : Ctx S) {Γ : Ctx S} {c : S.Srt} (z : Var (bs ++ Γ) c),
      match splitVar bs z with
      | .inl v => injPrefix bs v = z
      | .inr y => weakenVar bs y = z
  | [], _, _, _ => rfl
  | _ :: rest, _, _, .zero => rfl
  | _ :: rest, _, _, .succ w => by
      have ih := join_splitVar rest w
      simp only [splitVar]
      cases h : splitVar rest w with
      | inl v =>
          rw [h] at ih
          exact congrArg Var.succ ih
      | inr y =>
          rw [h] at ih
          exact congrArg Var.succ ih

/-- Combine two renamings on the left and right halves of an appended context. -/
def joinRen {deps Γ Δ : Ctx S} (f : Ren S deps Δ) (g : Ren S Γ Δ) :
    Ren S (deps ++ Γ) Δ :=
  fun s z => match splitVar deps z with
    | .inl v => f s v
    | .inr y => g s y

theorem joinSub_var :
    ∀ {deps Γ Δ : Ctx S} (f : Ren S deps Δ) (g : Ren S Γ Δ)
      (s : S.Srt) (z : Var (deps ++ Γ) s),
      ContextualAssignment.joinSub
        (fun r v => Term.var (f r v)) (fun r y => Term.var (g r y)) s z =
        Term.var (joinRen f g s z)
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, _, _, _, _, _, .zero => rfl
  | _ :: rest, _, _, f, g, s, .succ w => by
      have ih := joinSub_var (deps := rest) (fun r v => f r (.succ v)) g s w
      simp only [ContextualAssignment.joinSub, ih, joinRen, splitVar]
      cases splitVar rest w <;> rfl

/-- The root partition of `Γ` with empty local binder context. -/
def CtxPartition.root (Γ : Ctx S) : CtxPartition S [] Γ Γ where
  inLocal := fun _ v => nomatch v
  inAmbient := fun _ y => y
  split := fun _ z => .inr z
  split_inLocal := fun _ v => nomatch v
  split_inAmbient := fun _ _ => rfl
  join_split := fun _ _ => rfl

/-- The standard partition of `Ξ ++ Γ` into `Ξ` and `Γ`. -/
def CtxPartition.std (Ξ Γ : Ctx S) : CtxPartition S Ξ Γ (Ξ ++ Γ) where
  inLocal := fun _ x => injPrefix Ξ x
  inAmbient := fun _ y => weakenVar Ξ y
  split := fun _ z => splitVar Ξ z
  split_inLocal := fun _ x => splitVar_injPrefix Ξ x
  split_inAmbient := fun _ y => splitVar_weakenVar Ξ y
  join_split := fun _ z => join_splitVar Ξ z

/-- Lift a context partition under an additional binder prefix `bs`. -/
def CtxPartition.lift {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ) (bs : Ctx S) :
    CtxPartition S (bs ++ Ξ) Γ (bs ++ Δ) where
  inLocal := liftRen P.inLocal bs
  inAmbient := fun s y => weakenVar bs (P.inAmbient s y)
  split := fun s z =>
    match splitVar bs z with
    | .inl b => .inl (injPrefix bs b)
    | .inr d =>
        match P.split s d with
        | .inl x => .inl (weakenVar bs x)
        | .inr y => .inr y
  split_inLocal := by
    intro s x
    have hJoin := join_splitVar bs x
    cases hSp : splitVar bs x with
    | inl b =>
        rw [hSp] at hJoin
        subst hJoin
        have hLift : ∀ (bs : Ctx S) {s : S.Srt} (b : Var bs s),
            liftRen P.inLocal bs s (injPrefix bs b) = injPrefix bs b := by
          intro bs'
          induction bs' with
          | nil => intro _ b; exact nomatch b
          | cons _ rest ih =>
              intro _ b
              cases b with
              | zero => rfl
              | succ w => exact congrArg Var.succ (ih w)
        simp only [hLift bs b, splitVar_injPrefix]
    | inr x' =>
        rw [hSp] at hJoin
        subst hJoin
        simp only [liftRen_weakenVar, splitVar_weakenVar, P.split_inLocal]
  split_inAmbient := by
    intro s y
    simp only [splitVar_weakenVar, P.split_inAmbient]
  join_split := by
    intro s z
    have hJoin := join_splitVar bs z
    cases hSp : splitVar bs z with
    | inl b =>
        rw [hSp] at hJoin
        have hLift : ∀ (bs : Ctx S) {s : S.Srt} (b : Var bs s),
            liftRen P.inLocal bs s (injPrefix bs b) = injPrefix bs b := by
          intro bs'
          induction bs' with
          | nil => intro _ b; exact nomatch b
          | cons _ rest ih =>
              intro _ b
              cases b with
              | zero => rfl
              | succ w => exact congrArg Var.succ (ih w)
        simp only [hLift bs b, hJoin]
    | inr d =>
        rw [hSp] at hJoin
        have hP := P.join_split s d
        cases hPd : P.split s d with
        | inl x =>
            rw [hPd] at hP
            simp only [hPd, liftRen_weakenVar, hP, hJoin]
        | inr y =>
            rw [hPd] at hP
            simp only [hPd, hP, hJoin]

/-- The ambient variable substitution determined by a partition. -/
def CtxPartition.ambientSub {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ) : Sub S Γ Δ :=
  fun _ y => Term.var (P.inAmbient _ y)

/-- The local binder variable substitution determined by a partition. -/
def CtxPartition.localSub {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ) : Sub S Ξ Δ :=
  fun _ x => Term.var (P.inLocal _ x)

theorem CtxPartition.weakenSub_ambientSub {Ξ Γ Δ : Ctx S}
    (P : CtxPartition S Ξ Γ Δ) (bs : Ctx S) :
    ContextualAssignment.weakenSub (S := S) bs P.ambientSub = (P.lift bs).ambientSub := by
  funext s y
  rfl

theorem CtxPartition.liftSub_localSub {Ξ Γ Δ : Ctx S}
    (P : CtxPartition S Ξ Γ Δ) (bs : Ctx S) :
    liftSub P.localSub bs = (P.lift bs).localSub := by
  funext s v
  exact liftSub_var_comp P.inLocal bs s v

theorem instantiate_root_eq_instClosed {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {s : S.Srt} (t : Term (withMetas S M) [] s) :
    ContextualAssignment.instantiate body (CtxPartition.root Γ).ambientSub
      (CtxPartition.root Γ).localSub t = instClosed body t := by
  unfold instClosed
  congr 1
  funext _ v
  exact nomatch v

theorem instantiateArgs_root_eq_instClosed {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {as : List (List S.Srt × S.Srt)}
    (args : Args (withMetas S M) as []) :
    ContextualAssignment.instantiateArgs body (CtxPartition.root Γ).ambientSub
      (CtxPartition.root Γ).localSub args =
      ContextualAssignment.instantiateArgs body idSub emptySub args := by
  congr 1
  funext _ v
  exact nomatch v

/-- Canonical renaming from `Δ` to the standard context `Ξ ++ Γ`. -/
def CtxPartition.toStd {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ) : Ren S Δ (Ξ ++ Γ) :=
  fun s z => match P.split s z with
    | .inl x => injPrefix Ξ x
    | .inr y => weakenVar Ξ y

theorem CtxPartition.toStd_inLocal {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
    (s : S.Srt) (x : Var Ξ s) :
    P.toStd s (P.inLocal s x) = injPrefix Ξ x := by
  simp only [CtxPartition.toStd, P.split_inLocal]

theorem CtxPartition.toStd_inAmbient {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
    (s : S.Srt) (y : Var Γ s) :
    P.toStd s (P.inAmbient s y) = weakenVar Ξ y := by
  simp only [CtxPartition.toStd, P.split_inAmbient]

theorem rename_toStd_instantiate {M : List (MetaArity S)} {Ξ Γ Δ : Ctx S}
    (P : CtxPartition S Ξ Γ Δ) (body : ContextualAssignment S M Γ)
    {s : S.Srt} (t : Term (withMetas S M) Ξ s) :
    rename P.toStd (ContextualAssignment.instantiate body P.ambientSub P.localSub t) =
      instAt body t := by
  rw [ContextualAssignment.rename_instantiate]
  unfold instAt
  congr 1
  · funext r y
    simp only [CtxPartition.ambientSub, rename, P.toStd_inAmbient]
  · funext r x
    simp only [CtxPartition.localSub, rename, P.toStd_inLocal]

/-- Combining a context partition `P` with a bijective Miller spine `e` gives a
renaming from `deps ++ Γ` to `Δ`. -/
def millerRen {deps Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
    (e : RenEquiv S deps Ξ) : Ren S (deps ++ Γ) Δ :=
  joinRen (fun s v => P.inLocal s (e.toFun s v)) P.inAmbient

/-- The exact two-sided inverse of `millerRen P e`. -/
def millerRenInv {deps Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
    (e : RenEquiv S deps Ξ) : Ren S Δ (deps ++ Γ) :=
  fun s z => match P.split s z with
    | .inl x => injPrefix deps (e.invFun s x)
    | .inr y => weakenVar deps y

theorem millerRenInv_millerRen {deps Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
    (e : RenEquiv S deps Ξ) (s : S.Srt) (z : Var (deps ++ Γ) s) :
    millerRenInv P e s (millerRen P e s z) = z := by
  have hJoin := join_splitVar deps z
  unfold millerRen joinRen millerRenInv
  cases hSp : splitVar deps z with
  | inl v =>
      rw [hSp] at hJoin
      simp only [P.split_inLocal, e.left_inv, hJoin]
  | inr y =>
      rw [hSp] at hJoin
      simp only [P.split_inAmbient, hJoin]

theorem millerRen_millerRenInv {deps Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
    (e : RenEquiv S deps Ξ) (s : S.Srt) (z : Var Δ s) :
    millerRen P e s (millerRenInv P e s z) = z := by
  have hP := P.join_split s z
  unfold millerRen joinRen millerRenInv
  cases hSp : P.split s z with
  | inl x =>
      rw [hSp] at hP
      simp only [splitVar_injPrefix, e.right_inv, hP]
  | inr y =>
      rw [hSp] at hP
      simp only [splitVar_weakenVar, hP]

theorem rename_millerRenInv_millerRen {deps Ξ Γ Δ : Ctx S}
    (P : CtxPartition S Ξ Γ Δ) (e : RenEquiv S deps Ξ)
    {s : S.Srt} (t : Term S (deps ++ Γ) s) :
    rename (millerRenInv P e) (rename (millerRen P e) t) = t := by
  rw [rename_comp]
  have hId : (fun r z => millerRenInv P e r (millerRen P e r z)) = fun _ z => z := by
    funext r z
    exact millerRenInv_millerRen P e r z
  rw [hId, rename_id]

theorem rename_millerRen_millerRenInv {deps Ξ Γ Δ : Ctx S}
    (P : CtxPartition S Ξ Γ Δ) (e : RenEquiv S deps Ξ)
    {s : S.Srt} (t : Term S Δ s) :
    rename (millerRen P e) (rename (millerRenInv P e) t) = t := by
  rw [rename_comp]
  have hId : (fun r z => millerRen P e r (millerRenInv P e r z)) = fun _ z => z := by
    funext r z
    exact millerRen_millerRenInv P e r z
  rw [hId, rename_id]

/-! ### Higher-Order Rewrite Rules and Syntactic Admission Predicates -/

/-- An unconditional higher-order rewrite rule over binding signature `S`. -/
structure HORule (S : Signature) where
  metas : List (MetaArity S)
  sort : S.Srt
  lhs : Term (withMetas S metas) [] sort
  rhs : Term (withMetas S metas) [] sort

/-- A higher-order rewrite rule sharing a fixed ambient metavariable signature
`M`, matching the homogeneous parameter of `Mettapedia.OSLF.Binding.EqAxiom`. -/
structure HORuleM (S : Signature) (M : List (MetaArity S)) where
  sort : S.Srt
  lhs : Term (withMetas S M) [] sort
  rhs : Term (withMetas S M) [] sort

/-- Forget the shared metavariable signature to a general `HORule`. -/
def HORuleM.toHORule {M : List (MetaArity S)} (r : HORuleM S M) : HORule S where
  metas := M
  sort := r.sort
  lhs := r.lhs
  rhs := r.rhs

/-- Convert a shared-metavariable rule to an `EqAxiom S M` in empty object context. -/
def HORuleM.toEqAxiom {M : List (MetaArity S)} (r : HORuleM S M) : EqAxiom S M where
  ctx := []
  sort := r.sort
  lhs := r.lhs
  rhs := r.rhs

/-- Convert a list of shared-metavariable rules to equational axioms. -/
def toEqAxioms {M : List (MetaArity S)} (R : List (HORuleM S M)) : List (EqAxiom S M) :=
  R.map HORuleM.toEqAxiom

/-- A left-hand side has a rigid root when its head is an object constructor of `S`
(neither a variable nor a bare metavariable). -/
def IsRigidRoot {M : List (MetaArity S)} {Ξ : Ctx S} {s : S.Srt} :
    Term (withMetas S M) Ξ s → Prop
  | .op (.inl _) _ => True
  | _ => False

/-- A metavariable argument spine is a **fully-extended Miller spine** in local
binder context `Ξ` when its arguments are variables forming a bijection between
the metavariable's declared dependencies `deps` and `Ξ`. -/
def IsMillerSpine {M : List (MetaArity S)} {deps Ξ : Ctx S}
    (args : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ) : Prop :=
  ∃ e : RenEquiv S deps Ξ,
    ∀ s (v : Var deps s), argsToSub args s v = Term.var (S := withMetas S M) (e.toFun s v)

mutual
/-- Every metavariable occurrence in a pattern is applied to a fully-extended
Miller spine of its local binder context. -/
def IsFullyExtendedMiller {M : List (MetaArity S)} :
    {Ξ : Ctx S} → {s : S.Srt} → Term (withMetas S M) Ξ s → Prop
  | _, _, .var _ => True
  | _, _, .op (.inl _) args => IsFullyExtendedMillerArgs args
  | _, _, .op (.inr (.mk _)) args => IsMillerSpine args

def IsFullyExtendedMillerArgs {M : List (MetaArity S)} :
    {as : List (List S.Srt × S.Srt)} → {Ξ : Ctx S} → Args (withMetas S M) as Ξ → Prop
  | _, _, .nil => True
  | _, _, .cons hd tl => IsFullyExtendedMiller hd ∧ IsFullyExtendedMillerArgs tl
end

mutual
/-- Number of occurrences of metavariable `i` in a schema term. -/
def metaCount {M : List (MetaArity S)} (i : Fin M.length) :
    {Ξ : Ctx S} → {s : S.Srt} → Term (withMetas S M) Ξ s → Nat
  | _, _, .var _ => 0
  | _, _, .op (.inl _) args => metaCountArgs i args
  | _, _, .op (.inr (.mk j)) args => (if j = i then 1 else 0) + metaCountArgs i args

def metaCountArgs {M : List (MetaArity S)} (i : Fin M.length) :
    {as : List (List S.Srt × S.Srt)} → {Ξ : Ctx S} → Args (withMetas S M) as Ξ → Nat
  | _, _, .nil => 0
  | _, _, .cons hd tl => metaCount i hd + metaCountArgs i tl
end

/-- A schema term is linear in its metavariables when each metavariable occurs
at most once. -/
def IsLinearTerm {M : List (MetaArity S)} {Ξ : Ctx S} {s : S.Srt}
    (t : Term (withMetas S M) Ξ s) : Prop :=
  ∀ i : Fin M.length, metaCount i t ≤ 1

/-- An argument list is linear in its metavariables when each metavariable occurs
at most once across all arguments. -/
def IsLinearArgs {M : List (MetaArity S)} {as : List (List S.Srt × S.Srt)} {Ξ : Ctx S}
    (args : Args (withMetas S M) as Ξ) : Prop :=
  ∀ i : Fin M.length, metaCountArgs i args ≤ 1

/-- Left-linearity of a higher-order rewrite rule. -/
def IsLeftLinear (r : HORule S) : Prop :=
  IsLinearTerm r.lhs

/-- Every metavariable occurring in the right-hand side also occurs in the
left-hand side. -/
def RhsVarsInLhs (r : HORule S) : Prop :=
  ∀ i : Fin r.metas.length, 0 < metaCount i r.rhs → 0 < metaCount i r.lhs

/-- A schema subterm `p` (under local binders `Ξ`) overlaps a closed schema `q`
when they share a common contextual instance in some ambient context `Γ`. -/
def OverlapsWith {M₁ M₂ : List (MetaArity S)} {Ξ : Ctx S} {s : S.Srt}
    (p : Term (withMetas S M₁) Ξ s) (q : Term (withMetas S M₂) [] s) : Prop :=
  ∃ (Γ : Ctx S) (body₁ : ContextualAssignment S M₁ Γ)
    (body₂ : ContextualAssignment S M₂ (Ξ ++ Γ)),
    instAt body₁ p = instClosed body₂ q

mutual
/-- No rigid (constructor-headed) subterm of `p` overlaps any rule left-hand
side in `R`. -/
def AllRigidNonOverlapping (R : List (HORule S)) {M : List (MetaArity S)} :
    {Ξ : Ctx S} → {s : S.Srt} → Term (withMetas S M) Ξ s → Prop
  | _, _, .var _ => True
  | _, _, .op (.inr _) _ => True
  | _, s, t@(.op (.inl _) args) =>
      (∀ (k : Fin R.length) (hs : (R.get k).sort = s),
        ¬ OverlapsWith t (hs ▸ (R.get k).lhs)) ∧
      AllRigidNonOverlappingArgs R args

def AllRigidNonOverlappingArgs (R : List (HORule S)) {M : List (MetaArity S)} :
    {as : List (List S.Srt × S.Srt)} → {Ξ : Ctx S} → Args (withMetas S M) as Ξ → Prop
  | _, _, .nil => True
  | _, _, .cons hd tl => AllRigidNonOverlapping R hd ∧ AllRigidNonOverlappingArgs R tl
end

/-- No *proper* rigid subterm of `t` overlaps any rule left-hand side in `R`. -/
def ProperRigidNonOverlapping (R : List (HORule S)) {M : List (MetaArity S)}
    {Ξ : Ctx S} {s : S.Srt} : Term (withMetas S M) Ξ s → Prop
  | .var _ => True
  | .op (.inr _) _ => True
  | .op (.inl _) args => AllRigidNonOverlappingArgs R args

/-- Non-overlappingness of a higher-order rewrite system: no two distinct rules
overlap at the root, and no rule has a proper rigid subterm overlapping any rule
(including itself). -/
def NonOverlapping (R : List (HORule S)) : Prop :=
  (∀ (k₁ k₂ : Fin R.length) (hs : (R.get k₂).sort = (R.get k₁).sort),
    k₁ ≠ k₂ → ¬ OverlapsWith (R.get k₁).lhs (hs ▸ (R.get k₂).lhs)) ∧
  (∀ (k : Fin R.length), ProperRigidNonOverlapping R (R.get k).lhs)

/-- Full orthogonal admission of a higher-order rewrite system. -/
structure Orthogonal (R : List (HORule S)) : Prop where
  rigidRoot : ∀ k : Fin R.length, IsRigidRoot (R.get k).lhs
  fullyExtendedMiller : ∀ k : Fin R.length, IsFullyExtendedMiller (R.get k).lhs
  leftLinear : ∀ k : Fin R.length, IsLeftLinear (R.get k)
  rhsVarsInLhs : ∀ k : Fin R.length, RhsVarsInLhs (R.get k)
  nonOverlapping : NonOverlapping R

/-! ### Exact Invertibility of Fully-Extended Miller Applications -/

theorem miller_instantiate_eq_rename {M : List (MetaArity S)} {Ξ Γ Δ : Ctx S}
    (P : CtxPartition S Ξ Γ Δ) (body : ContextualAssignment S M Γ)
    (i : Fin M.length)
    (args : Args (withMetas S M) ((M.get i).1.map (fun b => ([], b))) Ξ)
    (e : RenEquiv S (M.get i).1 Ξ)
    (he : ∀ s (v : Var (M.get i).1 s),
      argsToSub args s v = Term.var (S := withMetas S M) (e.toFun s v)) :
    ContextualAssignment.instantiate body P.ambientSub P.localSub
      (.op (.inr (.mk i)) args) =
      rename (millerRen P e) (body i) := by
  simp only [ContextualAssignment.instantiate, ContextualAssignment.apply]
  have hArgs :
      argsToSub (ContextualAssignment.instantiateArgs body P.ambientSub P.localSub args) =
        fun s v => Term.var (P.inLocal s (e.toFun s v)) := by
    funext s v
    rw [ContextualAssignment.argsToSub_instantiateArgs, he s v]
    rfl
  rw [hArgs]
  have hJoin :
      ContextualAssignment.joinSub
        (fun s v => Term.var (P.inLocal s (e.toFun s v))) P.ambientSub =
        fun s z => Term.var (millerRen P e s z) := by
    funext s z
    exact joinSub_var (fun r v => P.inLocal r (e.toFun r v)) P.inAmbient s z
  rw [hJoin, bind_var_eq_rename]

/-- Exact unique-body extraction for a fully-extended Miller metavariable
application: any target term `t` in `Δ` uniquely determines the body `body i`
via the inverse renaming `millerRenInv P e`. -/
theorem miller_unique_body_iff {M : List (MetaArity S)} {Ξ Γ Δ : Ctx S}
    (P : CtxPartition S Ξ Γ Δ) (body : ContextualAssignment S M Γ)
    (i : Fin M.length)
    (args : Args (withMetas S M) ((M.get i).1.map (fun b => ([], b))) Ξ)
    (e : RenEquiv S (M.get i).1 Ξ)
    (he : ∀ s (v : Var (M.get i).1 s),
      argsToSub args s v = Term.var (S := withMetas S M) (e.toFun s v))
    (t : Term S Δ (M.get i).2) :
    ContextualAssignment.instantiate body P.ambientSub P.localSub
      (.op (.inr (.mk i)) args) = t ↔
      body i = rename (millerRenInv P e) t := by
  rw [miller_instantiate_eq_rename P body i args e he]
  constructor
  · intro h
    rw [← h, rename_millerRenInv_millerRen]
  · intro h
    rw [h, rename_millerRen_millerRenInv]

theorem metaCountArgs_zero_of_varSpine {M : List (MetaArity S)} (i : Fin M.length) :
    ∀ {deps Ξ : Ctx S} (a : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ)
      (f : Ren S deps Ξ),
      (∀ s (v : Var deps s), argsToSub a s v = Term.var (S := withMetas S M) (f s v)) →
      metaCountArgs i a = 0
  | [], _, .nil, _, _ => rfl
  | _ :: rest, _, .cons hd tl, f, hf => by
      have hh : hd = Term.var (S := withMetas S M) (f _ .zero) := hf _ .zero
      rw [metaCountArgs, hh, metaCount, Nat.zero_add]
      exact metaCountArgs_zero_of_varSpine i (deps := rest) tl
        (fun r w => f r (.succ w)) (fun r w => hf r (.succ w))

theorem metaCountArgs_zero_of_millerSpine {M : List (MetaArity S)}
    (i : Fin M.length) {deps Ξ : Ctx S}
    (args : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ)
    (h : IsMillerSpine args) : metaCountArgs i args = 0 := by
  obtain ⟨e, he⟩ := h
  exact metaCountArgs_zero_of_varSpine i args e.toFun he

/-! ### Decidable Syntactic Non-Overlapping Criterion -/

section SyntacticNonOverlapping

variable [∀ s : S.Srt, DecidableEq (S.Op s)]

mutual
/-- Structural rigid disagreement of two schema patterns: returns `true` only
when their rigid constructor/variable skeletons make any common instance
impossible. -/
def rigidlyDisjoint {M₁ M₂ : List (MetaArity S)} :
    {Ξ₁ Ξ₂ : Ctx S} → {s : S.Srt} →
    Term (withMetas S M₁) Ξ₁ s → Term (withMetas S M₂) Ξ₂ s → Bool
  | _, _, _, .op (.inl f) args₁, .op (.inl g) args₂ =>
      if h : f = g then
        rigidlyDisjointArgs (h ▸ args₁) args₂
      else
        true
  | _, _, _, .var _, .op (.inl _) _ => true
  | _, _, _, .op (.inl _) _, .var _ => true
  | _, _, _, _, _ => false

def rigidlyDisjointArgs {M₁ M₂ : List (MetaArity S)} :
    {as : List (List S.Srt × S.Srt)} → {Ξ₁ Ξ₂ : Ctx S} →
    Args (withMetas S M₁) as Ξ₁ → Args (withMetas S M₂) as Ξ₂ → Bool
  | _, _, _, .nil, .nil => false
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ =>
      rigidlyDisjoint h₁ h₂ || rigidlyDisjointArgs t₁ t₂
end

mutual
theorem rigidlyDisjoint_sound {M₁ M₂ : List (MetaArity S)} :
    ∀ {Ξ₁ Ξ₂ Γ₁ Γ₂ Δ : Ctx S} {s : S.Srt}
      (body₁ : ContextualAssignment S M₁ Γ₁) (amb₁ : Sub S Γ₁ Δ) (val₁ : Ren S Ξ₁ Δ)
      (body₂ : ContextualAssignment S M₂ Γ₂) (amb₂ : Sub S Γ₂ Δ) (val₂ : Ren S Ξ₂ Δ)
      (p : Term (withMetas S M₁) Ξ₁ s) (q : Term (withMetas S M₂) Ξ₂ s),
      rigidlyDisjoint p q = true →
      ContextualAssignment.instantiate body₁ amb₁ (fun _ v => Term.var (val₁ _ v)) p ≠
      ContextualAssignment.instantiate body₂ amb₂ (fun _ v => Term.var (val₂ _ v)) q
  | _, _, _, _, _, _, body₁, amb₁, val₁, body₂, amb₂, val₂,
      .op (.inl f) args₁, .op (.inl g) args₂, hDisj => by
      simp only [rigidlyDisjoint] at hDisj
      by_cases hfg : f = g
      · subst hfg
        simp only [↓reduceDIte] at hDisj
        intro hEq
        simp only [ContextualAssignment.instantiate, Term.op.injEq, heq_eq_eq, true_and] at hEq
        exact rigidlyDisjointArgs_sound body₁ amb₁ val₁ body₂ amb₂ val₂ args₁ args₂ hDisj hEq
      · intro hEq
        simp only [ContextualAssignment.instantiate, Term.op.injEq] at hEq
        exact hfg hEq.1
  | _, _, _, _, _, _, _, _, _, _, _, _, .var _, .op (.inl _) _, _ => by
      intro hEq
      simp [ContextualAssignment.instantiate] at hEq
  | _, _, _, _, _, _, _, _, _, _, _, _, .op (.inl _) _, .var _, _ => by
      intro hEq
      simp [ContextualAssignment.instantiate] at hEq
  | _, _, _, _, _, _, _, _, _, _, _, _, .var _, .var _, hDisj => by
      simp [rigidlyDisjoint] at hDisj
  | _, _, _, _, _, _, _, _, _, _, _, _, .op (.inr _) _, _, hDisj => by
      simp [rigidlyDisjoint] at hDisj
  | _, _, _, _, _, _, _, _, _, _, _, _, .var _, .op (.inr _) _, hDisj => by
      simp [rigidlyDisjoint] at hDisj
  | _, _, _, _, _, _, _, _, _, _, _, _, .op (.inl _) _, .op (.inr _) _, hDisj => by
      simp [rigidlyDisjoint] at hDisj

theorem rigidlyDisjointArgs_sound {M₁ M₂ : List (MetaArity S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ₁ Ξ₂ Γ₁ Γ₂ Δ : Ctx S}
      (body₁ : ContextualAssignment S M₁ Γ₁) (amb₁ : Sub S Γ₁ Δ) (val₁ : Ren S Ξ₁ Δ)
      (body₂ : ContextualAssignment S M₂ Γ₂) (amb₂ : Sub S Γ₂ Δ) (val₂ : Ren S Ξ₂ Δ)
      (a₁ : Args (withMetas S M₁) as Ξ₁) (a₂ : Args (withMetas S M₂) as Ξ₂),
      rigidlyDisjointArgs a₁ a₂ = true →
      ContextualAssignment.instantiateArgs body₁ amb₁ (fun _ v => Term.var (val₁ _ v)) a₁ ≠
      ContextualAssignment.instantiateArgs body₂ amb₂ (fun _ v => Term.var (val₂ _ v)) a₂
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, .nil, hDisj => by
      simp [rigidlyDisjointArgs] at hDisj
  | _, _, _, _, _, _, body₁, amb₁, val₁, body₂, amb₂, val₂,
      .cons (bs := bs) h₁ t₁, .cons h₂ t₂, hDisj => by
      simp only [rigidlyDisjointArgs, Bool.or_eq_true] at hDisj
      intro hEq
      simp only [ContextualAssignment.instantiateArgs, Args.cons.injEq] at hEq
      rcases hDisj with hHd | hTl
      · have hL1 : liftSub (fun _ v => Term.var (val₁ _ v)) bs =
            fun _ v => Term.var (liftRen val₁ bs _ v) := by
          funext r v; exact liftSub_var_comp val₁ bs r v
        have hL2 : liftSub (fun _ v => Term.var (val₂ _ v)) bs =
            fun _ v => Term.var (liftRen val₂ bs _ v) := by
          funext r v; exact liftSub_var_comp val₂ bs r v
        have hEq1 := hEq.1
        rw [hL1, hL2] at hEq1
        exact rigidlyDisjoint_sound body₁ (ContextualAssignment.weakenSub (S := S) bs amb₁)
          (liftRen val₁ bs) body₂ (ContextualAssignment.weakenSub (S := S) bs amb₂)
          (liftRen val₂ bs) h₁ h₂ hHd hEq1
      · exact rigidlyDisjointArgs_sound body₁ amb₁ val₁ body₂ amb₂ val₂ t₁ t₂ hTl hEq.2
end

theorem not_overlapsWith_of_rigidlyDisjoint {M₁ M₂ : List (MetaArity S)}
    {Ξ : Ctx S} {s : S.Srt}
    {p : Term (withMetas S M₁) Ξ s} {q : Term (withMetas S M₂) [] s}
    (hDisj : rigidlyDisjoint p q = true) :
    ¬ OverlapsWith p q := by
  rintro ⟨Γ, body₁, body₂, hEq⟩
  let emptyRen : Ren S [] (Ξ ++ Γ) := fun _ v => nomatch v
  have hNo := rigidlyDisjoint_sound body₁
    (fun _ y => Term.var (weakenVar Ξ y)) (fun _ x => injPrefix Ξ x)
    body₂ idSub emptyRen p q hDisj
  have hEmpty : (fun (r : S.Srt) (v : Var [] r) => Term.var (emptyRen r v)) =
      (emptySub (S := S) (Γ := Ξ ++ Γ)) := by
    funext _ v; exact nomatch v
  rw [hEmpty] at hNo
  exact hNo hEq

variable [DecidableEq S.Srt]

mutual
/-- Check that every rigid subterm of `p` is structurally disjoint from `q`. -/
def rigidDisjointAll {M₁ M₂ : List (MetaArity S)} {s₂ : S.Srt}
    (q : Term (withMetas S M₂) [] s₂) :
    {Ξ : Ctx S} → {s : S.Srt} → Term (withMetas S M₁) Ξ s → Bool
  | _, _, .var _ => true
  | _, _, .op (.inr _) _ => true
  | _, s, t@(.op (.inl _) args) =>
      (if h : s₂ = s then rigidlyDisjoint t (h ▸ q) else true) &&
      rigidDisjointAllArgs q args

def rigidDisjointAllArgs {M₁ M₂ : List (MetaArity S)} {s₂ : S.Srt}
    (q : Term (withMetas S M₂) [] s₂) :
    {as : List (List S.Srt × S.Srt)} → {Ξ : Ctx S} → Args (withMetas S M₁) as Ξ → Bool
  | _, _, .nil => true
  | _, _, .cons hd tl => rigidDisjointAll q hd && rigidDisjointAllArgs q tl
end

/-- Check that every proper rigid subterm of `p` is structurally disjoint from `q`. -/
def rigidDisjointProper {M₁ M₂ : List (MetaArity S)} {s₂ : S.Srt}
    (q : Term (withMetas S M₂) [] s₂) {Ξ : Ctx S} {s : S.Srt} :
    Term (withMetas S M₁) Ξ s → Bool
  | .var _ => true
  | .op (.inr _) _ => true
  | .op (.inl _) args => rigidDisjointAllArgs q args

/-- Decidable syntactic sufficient criterion for `NonOverlapping R`. -/
def syntacticallyNonOverlapping (R : List (HORule S)) : Bool :=
  (List.finRange R.length).all fun k₁ =>
    (List.finRange R.length).all fun k₂ =>
      let r₁ := R.get k₁
      let r₂ := R.get k₂
      (if k₁ = k₂ then true
       else if h : r₂.sort = r₁.sort then rigidlyDisjoint r₁.lhs (h ▸ r₂.lhs) else true) &&
      rigidDisjointProper r₂.lhs r₁.lhs

mutual
theorem allRigidNonOverlapping_of_rigidDisjointAll {R : List (HORule S)}
    {M₁ : List (MetaArity S)} :
    ∀ {Ξ : Ctx S} {s : S.Srt} (t : Term (withMetas S M₁) Ξ s),
      (∀ k : Fin R.length, rigidDisjointAll (R.get k).lhs t = true) →
      AllRigidNonOverlapping R t
  | _, _, .var _, _ => trivial
  | _, _, .op (.inr _) _, _ => trivial
  | _, s, .op (.inl f) args, hAll => by
      refine ⟨?_, allRigidNonOverlappingArgs_of_rigidDisjointAllArgs args ?_⟩
      · intro k hs
        have hk := hAll k
        simp only [rigidDisjointAll, Bool.and_eq_true] at hk
        have hRoot := hk.1
        rw [dite_eq_left hs] at hRoot
        exact not_overlapsWith_of_rigidlyDisjoint hRoot
      · intro k
        have hk := hAll k
        simp only [rigidDisjointAll, Bool.and_eq_true] at hk
        exact hk.2

theorem allRigidNonOverlappingArgs_of_rigidDisjointAllArgs {R : List (HORule S)}
    {M₁ : List (MetaArity S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ : Ctx S} (args : Args (withMetas S M₁) as Ξ),
      (∀ k : Fin R.length, rigidDisjointAllArgs (R.get k).lhs args = true) →
      AllRigidNonOverlappingArgs R args
  | _, _, .nil, _ => trivial
  | _, _, .cons hd tl, hAll => by
      refine ⟨allRigidNonOverlapping_of_rigidDisjointAll hd ?_,
              allRigidNonOverlappingArgs_of_rigidDisjointAllArgs tl ?_⟩
      · intro k
        have hk := hAll k
        simp only [rigidDisjointAllArgs, Bool.and_eq_true] at hk
        exact hk.1
      · intro k
        have hk := hAll k
        simp only [rigidDisjointAllArgs, Bool.and_eq_true] at hk
        exact hk.2
end

theorem nonOverlapping_of_syntacticallyNonOverlapping {R : List (HORule S)}
    (h : syntacticallyNonOverlapping R = true) : NonOverlapping R := by
  have hPair : ∀ k₁ k₂ : Fin R.length,
      (if k₁ = k₂ then true
       else if hs : (R.get k₂).sort = (R.get k₁).sort then
         rigidlyDisjoint (R.get k₁).lhs (hs ▸ (R.get k₂).lhs)
       else true) = true ∧
      rigidDisjointProper (R.get k₂).lhs (R.get k₁).lhs = true := by
    intro k₁ k₂
    simp only [syntacticallyNonOverlapping, List.all_eq_true] at h
    have hk := h k₁ (List.mem_finRange k₁) k₂ (List.mem_finRange k₂)
    simp only [Bool.and_eq_true] at hk
    exact hk
  constructor
  · intro k₁ k₂ hs hne
    have h1 := (hPair k₁ k₂).1
    rw [ite_eq_right hne, dite_eq_left hs] at h1
    exact not_overlapsWith_of_rigidlyDisjoint h1
  · intro k₁
    cases hLhs : (R.get k₁).lhs with
    | var _ => trivial
    | op o args =>
        cases o with
        | inr _ => trivial
        | inl f =>
            apply allRigidNonOverlappingArgs_of_rigidDisjointAllArgs
            intro k₂
            have h2 := (hPair k₁ k₂).2
            rw [hLhs] at h2
            exact h2

end SyntacticNonOverlapping

/-! ### Contextual Higher-Order One-Step Reduction and Bridge to `EqClosure` -/

mutual
/-- One-step contextual higher-order reduction: fire any rule at the root or
reduce one argument beneath any constructor and its declared binders. -/
inductive Step (R : List (HORule S)) :
    {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Prop where
  | root {Γ : Ctx S} {s : S.Srt} (k : Fin R.length) (hs : (R.get k).sort = s)
      (body : ContextualAssignment S (R.get k).metas Γ) :
      Step R (hs ▸ instClosed body (R.get k).lhs) (hs ▸ instClosed body (R.get k).rhs)
  | op {Γ : Ctx S} {s : S.Srt} (o : S.Op s) {as as' : Args S (S.arity o) Γ} :
      StepArgs R as as' → Step R (.op o as) (.op o as')

inductive StepArgs (R : List (HORule S)) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args S as Γ → Args S as Γ → Prop where
  | head {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {h h' : Term S (bs ++ Γ) s} (t : Args S as Γ) :
      Step R h h' → StepArgs R (.cons h t) (.cons h' t)
  | tail {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      (h : Term S (bs ++ Γ) s) {t t' : Args S as Γ} :
      StepArgs R t t' → StepArgs R (.cons h t) (.cons h t')
end

/-- Convenience constructor for a root step at the rule's own sort. -/
theorem Step.root' {R : List (HORule S)} {Γ : Ctx S} (k : Fin R.length)
    (body : ContextualAssignment S (R.get k).metas Γ) :
    Step R (instClosed body (R.get k).lhs) (instClosed body (R.get k).rhs) :=
  Step.root k rfl body

/-- Inversion lemma for `Step` avoiding dependent-elimination snags on
non-variable source indices. -/
theorem step_inv {R : List (HORule S)} {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s}
    (h : Step R t u) :
    (∃ (k : Fin R.length) (hs : (R.get k).sort = s)
      (body : ContextualAssignment S (R.get k).metas Γ),
      t = hs ▸ instClosed body (R.get k).lhs ∧ u = hs ▸ instClosed body (R.get k).rhs) ∨
    (∃ (o : S.Op s) (as as' : Args S (S.arity o) Γ),
      t = .op o as ∧ u = .op o as' ∧ StepArgs R as as') := by
  cases h with
  | root k hs body => exact Or.inl ⟨k, hs, body, rfl, rfl⟩
  | op o hArgs => exact Or.inr ⟨o, _, _, rfl, rfl, hArgs⟩

theorem stepArgs_nil_false {R : List (HORule S)} {Γ : Ctx S} {b : Args S [] Γ}
    (h : StepArgs R .nil b) : False := nomatch h

theorem bind_weakenSub_nil_id {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    Mettapedia.OSLF.Binding.bind (ContextualAssignment.weakenSub (S := S) [] (idSub (Γ := Γ))) t = t := by
  rw [ContextualAssignment.weakenSub_nil, bind_id]

theorem bind_weakenSub_nil_nil_id {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    Mettapedia.OSLF.Binding.bind
      (ContextualAssignment.weakenSub (S := S) []
        (ContextualAssignment.weakenSub (S := S) [] (idSub (Γ := Γ)))) t = t := by
  rw [ContextualAssignment.weakenSub_nil, ContextualAssignment.weakenSub_nil, bind_id]

theorem bind_weakenSub_one_nil_id {Γ : Ctx S} {b s : S.Srt} (t : Term S Γ s) :
    Mettapedia.OSLF.Binding.bind
      (ContextualAssignment.weakenSub (S := S) [b]
        (ContextualAssignment.weakenSub (S := S) [] (idSub (Γ := Γ)))) t = weaken (t := b) t := by
  rw [ContextualAssignment.weakenSub_nil]
  exact bind_var_eq_rename (fun _ v => Var.succ v) t

theorem stepArgs_eqvGen_head {R : List (HORule S)}
    {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    {h h' : Term S (bs ++ Γ) s} (t : Args S as Γ)
    (hh : EqvGen (Step R) h h') :
    EqvGen (StepArgs R) (.cons h t) (.cons h' t) := by
  induction hh with
  | rel _ _ hStep => exact .rel _ _ (.head t hStep)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem stepArgs_eqvGen_tail {R : List (HORule S)}
    {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (h : Term S (bs ++ Γ) s) {t t' : Args S as Γ}
    (ht : EqvGen (StepArgs R) t t') :
    EqvGen (StepArgs R) (.cons h t) (.cons h t') := by
  induction ht with
  | rel _ _ hStep => exact .rel _ _ (.tail h hStep)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem eqvGen_step_of_eqvGen_stepArgs {R : List (HORule S)}
    {Γ : Ctx S} {s : S.Srt} (o : S.Op s) {as as' : Args S (S.arity o) Γ}
    (h : EqvGen (StepArgs R) as as') :
    EqvGen (Step R) (.op o as) (.op o as') := by
  induction h with
  | rel _ _ hStep => exact .rel _ _ (.op o hStep)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem instClosed_castSort {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {s₁ s₂ : S.Srt} (h : s₁ = s₂)
    (t : Term (withMetas S M) [] s₁) :
    h ▸ instClosed body t = instClosed body (h ▸ t) := by
  cases h; rfl

theorem eqClosure_ax_eq {M : List (MetaArity S)} {E : List (EqAxiom S M)}
    (i : Fin E.length) {e : EqAxiom S M} (he : E.get i = e)
    {Θ Γ : Ctx S} (body : ContextualAssignment S M Θ)
    (ambient : Sub S Θ Γ) (ordinary : Sub S e.ctx Γ) :
    EqClosure E (ContextualAssignment.instantiate body ambient ordinary e.lhs)
      (ContextualAssignment.instantiate body ambient ordinary e.rhs) := by
  subst he
  exact EqClosure.ax i body ambient ordinary

theorem step_root_eq {R : List (HORule S)}
    (k : Fin R.length) {r : HORule S} (hr : R.get k = r)
    {Γ : Ctx S} (body : ContextualAssignment S r.metas Γ) :
    Step R (instClosed body r.lhs) (instClosed body r.rhs) := by
  subst hr
  exact Step.root' k body

theorem get_map_toHORule {M : List (MetaArity S)} (R : List (HORuleM S M))
    (k : Fin (R.map HORuleM.toHORule).length) :
    (R.map HORuleM.toHORule).get k = (R.get ⟨k.val, by simpa using k.isLt⟩).toHORule := by
  simp [List.get_eq_getElem]

theorem get_toEqAxioms {M : List (MetaArity S)} (R : List (HORuleM S M))
    (i : Fin (toEqAxioms R).length) :
    (toEqAxioms R).get i = (R.get ⟨i.val, by simpa [toEqAxioms] using i.isLt⟩).toEqAxiom := by
  cases i with
  | mk idx hLt =>
      unfold toEqAxioms
      simp [List.get_eq_getElem]

mutual
theorem step_to_eqClosure {M : List (MetaArity S)} (R : List (HORuleM S M)) :
    ∀ {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s},
      Step (R.map HORuleM.toHORule) t u → EqClosure (toEqAxioms R) t u
  | _, _, _, _, .root k hs body => by
      cases hs
      have hkEq := get_map_toHORule R k
      generalize hRget : (R.map HORuleM.toHORule).get k = r at hkEq body ⊢
      subst hkEq
      let k' : Fin (toEqAxioms R).length := ⟨k.val, by simpa [toEqAxioms] using k.isLt⟩
      have hiEq : (toEqAxioms R).get k' = (R.get ⟨k.val, by simpa using k.isLt⟩).toEqAxiom :=
        get_toEqAxioms R k'
      exact eqClosure_ax_eq k' hiEq body idSub emptySub
  | _, _, _, _, .op o hArgs => .cong o (stepArgs_to_eqArgs R hArgs)

theorem stepArgs_to_eqArgs {M : List (MetaArity S)} (R : List (HORuleM S M)) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {a b : Args S as Γ},
      StepArgs (R.map HORuleM.toHORule) a b → EqArgs (toEqAxioms R) a b
  | _, _, _, _, .head t hHd => .cons (step_to_eqClosure R hHd) (eqArgs_refl t)
  | _, _, _, _, .tail hd hTl => .cons (.refl hd) (stepArgs_to_eqArgs R hTl)
end

mutual
theorem eqClosure_to_eqvGen_step {M : List (MetaArity S)} (R : List (HORuleM S M)) :
    ∀ {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s},
      EqClosure (toEqAxioms R) t u → EqvGen (Step (R.map HORuleM.toHORule)) t u
  | _, _, _, _, .ax i body ambient ordinary => by
      have hiEq := get_toEqAxioms R i
      generalize hEget : (toEqAxioms R).get i = e at hiEq ordinary ⊢
      subst hiEq
      dsimp only [HORuleM.toEqAxiom] at ordinary ⊢
      have hOrd : ordinary = emptySub := by
        funext _ v; exact nomatch v
      subst hOrd
      let r := R.get ⟨i.val, by simpa [toEqAxioms] using i.isLt⟩
      have hL := ContextualAssignment.instantiate_ambient_normal_form body ambient emptySub r.lhs
      have hR := ContextualAssignment.instantiate_ambient_normal_form body ambient emptySub r.rhs
      change EqvGen (Step (R.map HORuleM.toHORule))
        (ContextualAssignment.instantiate body ambient emptySub r.lhs)
        (ContextualAssignment.instantiate body ambient emptySub r.rhs)
      rw [hL, hR]
      let k : Fin (R.map HORuleM.toHORule).length := ⟨i.val, by simpa [toEqAxioms] using i.isLt⟩
      have hkEq : (R.map HORuleM.toHORule).get k = r.toHORule := get_map_toHORule R k
      exact .rel _ _ (step_root_eq k hkEq (ContextualAssignment.mapSub ambient body))
  | _, _, _, _, .refl a => .refl a
  | _, _, _, _, .symm h' => .symm _ _ (eqClosure_to_eqvGen_step R h')
  | _, _, _, _, .trans h1 h2 =>
      .trans _ _ _ (eqClosure_to_eqvGen_step R h1) (eqClosure_to_eqvGen_step R h2)
  | _, _, _, _, .cong o hArgs =>
      eqvGen_step_of_eqvGen_stepArgs o (eqArgs_to_eqvGen_stepArgs R hArgs)

theorem eqArgs_to_eqvGen_stepArgs {M : List (MetaArity S)} (R : List (HORuleM S M)) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {a b : Args S as Γ},
      EqArgs (toEqAxioms R) a b → EqvGen (StepArgs (R.map HORuleM.toHORule)) a b
  | _, _, _, _, .nil => .refl _
  | _, _, _, _, .cons (h' := hd') (t := tl) hHd hTl =>
      .trans _ (.cons hd' tl) _
        (stepArgs_eqvGen_head tl (eqClosure_to_eqvGen_step R hHd))
        (stepArgs_eqvGen_tail hd' (eqArgs_to_eqvGen_stepArgs R hTl))
end

/-- Exact bridge between `Step` on shared-metavariable rules and
`Mettapedia.OSLF.Binding.EqClosure`: symmetric contextual conversion is
identical to equational congruence closure. -/
theorem eqvGen_step_iff_eqClosure {M : List (MetaArity S)} (R : List (HORuleM S M))
    {Γ : Ctx S} {s : S.Srt} {x y : Term S Γ s} :
    EqvGen (Step (R.map HORuleM.toHORule)) x y ↔ EqClosure (toEqAxioms R) x y := by
  constructor
  · intro hEqv
    induction hEqv with
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans ih1 ih2
    | rel _ _ hStep => exact step_to_eqClosure R hStep
  · exact eqClosure_to_eqvGen_step R

/-! ## Section 3: Parallel Reduction and Orthogonal Confluence (No Termination) -/

mutual
/-- Simultaneous parallel higher-order reduction: reduces arbitrary subsets of
redexes beneath constructors, binders, and rule metavariable bodies at once. -/
inductive ParStep (R : List (HORule S)) :
    {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Prop where
  | var {Γ : Ctx S} {s : S.Srt} (v : Var Γ s) :
      ParStep R (.var v) (.var v)
  | op {Γ : Ctx S} {s : S.Srt} (o : S.Op s) {as as' : Args S (S.arity o) Γ} :
      ParArgs R as as' → ParStep R (.op o as) (.op o as')
  | rule {Γ : Ctx S} {s : S.Srt} (k : Fin R.length) (hs : (R.get k).sort = s)
      (body body' : ContextualAssignment S (R.get k).metas Γ) :
      (∀ i, ParStep R (body i) (body' i)) →
      ParStep R (hs ▸ instClosed body (R.get k).lhs) (hs ▸ instClosed body' (R.get k).rhs)

inductive ParArgs (R : List (HORule S)) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args S as Γ → Args S as Γ → Prop where
  | nil {Γ : Ctx S} : ParArgs R (Args.nil (S := S) (Γ := Γ)) .nil
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {h h' : Term S (bs ++ Γ) s} {t t' : Args S as Γ} :
      ParStep R h h' → ParArgs R t t' → ParArgs R (.cons h t) (.cons h' t')
end

theorem ParStep.rule' {R : List (HORule S)} {Γ : Ctx S} (k : Fin R.length)
    (body body' : ContextualAssignment S (R.get k).metas Γ)
    (hBody : ∀ i, ParStep R (body i) (body' i)) :
    ParStep R (instClosed body (R.get k).lhs) (instClosed body' (R.get k).rhs) :=
  ParStep.rule k rfl body body' hBody

mutual
theorem parStep_refl {R : List (HORule S)} :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s), ParStep R t t
  | _, _, .var v => .var v
  | _, _, .op o args => .op o (parArgs_refl args)

theorem parArgs_refl {R : List (HORule S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args S as Γ), ParArgs R args args
  | _, _, .nil => .nil
  | _, _, .cons hd tl => .cons (parStep_refl hd) (parArgs_refl tl)
end

mutual
theorem step_subset_parStep {R : List (HORule S)} :
    ∀ {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s}, Step R t u → ParStep R t u
  | _, _, _, _, .root k hs body =>
      .rule k hs body body (fun i => parStep_refl (body i))
  | _, _, _, _, .op o hArgs => .op o (stepArgs_subset_parArgs hArgs)

theorem stepArgs_subset_parArgs {R : List (HORule S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {a b : Args S as Γ},
      StepArgs R a b → ParArgs R a b
  | _, _, _, _, .head t hHd => .cons (step_subset_parStep hHd) (parArgs_refl t)
  | _, _, _, _, .tail hd hTl => .cons (parStep_refl hd) (stepArgs_subset_parArgs hTl)
end

/-! ### Stability of `Step` and `ParStep` under Renaming, Substitution, and Instantiation -/

theorem rename_instClosed {M : List (MetaArity S)} {Γ Δ : Ctx S}
    (rho : Ren S Γ Δ) (body : ContextualAssignment S M Γ)
    {s : S.Srt} (t : Term (withMetas S M) [] s) :
    rename rho (instClosed body t) =
      instClosed (ContextualAssignment.mapRen rho body) t := by
  unfold instClosed
  rw [ContextualAssignment.rename_instantiate,
      ContextualAssignment.instantiate_ambient_normal_form]
  have hSub : (fun s v => rename rho (idSub s v)) = fun s v => Term.var (rho s v) := rfl
  rw [hSub, ContextualAssignment.mapSub_var]
  congr 1
  funext _ v
  exact nomatch v

theorem bind_instClosed {M : List (MetaArity S)} {Γ Δ : Ctx S}
    (sigma : Sub S Γ Δ) (body : ContextualAssignment S M Γ)
    {s : S.Srt} (t : Term (withMetas S M) [] s) :
    bind sigma (instClosed body t) =
      instClosed (ContextualAssignment.mapSub sigma body) t := by
  unfold instClosed
  rw [ContextualAssignment.bind_instantiate,
      ContextualAssignment.instantiate_ambient_normal_form]
  congr 1
  funext _ v
  exact nomatch v

mutual
theorem step_rename {R : List (HORule S)} :
    ∀ {Γ Δ : Ctx S} (rho : Ren S Γ Δ) {s : S.Srt} {t u : Term S Γ s},
      Step R t u → Step R (rename rho t) (rename rho u)
  | _, _, rho, _, _, _, .root k hs body => by
      cases hs
      rw [rename_instClosed, rename_instClosed]
      exact .root' k (ContextualAssignment.mapRen rho body)
  | _, _, rho, _, _, _, .op o hArgs => .op o (stepArgs_renameArgs rho hArgs)

theorem stepArgs_renameArgs {R : List (HORule S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (rho : Ren S Γ Δ)
      {a b : Args S as Γ}, StepArgs R a b → StepArgs R (renameArgs rho a) (renameArgs rho b)
  | _, _, _, rho, _, _, .head (bs := bs) t hHd =>
      .head (renameArgs rho t) (step_rename (liftRen rho bs) hHd)
  | _, _, _, rho, _, _, .tail (bs := bs) hd hTl =>
      .tail (rename (liftRen rho bs) hd) (stepArgs_renameArgs rho hTl)
end

mutual
theorem step_bind {R : List (HORule S)} :
    ∀ {Γ Δ : Ctx S} (sigma : Sub S Γ Δ) {s : S.Srt} {t u : Term S Γ s},
      Step R t u → Step R (bind sigma t) (bind sigma u)
  | _, _, sigma, _, _, _, .root k hs body => by
      cases hs
      rw [bind_instClosed, bind_instClosed]
      exact .root' k (ContextualAssignment.mapSub sigma body)
  | _, _, sigma, _, _, _, .op o hArgs => .op o (stepArgs_bindArgs sigma hArgs)

theorem stepArgs_bindArgs {R : List (HORule S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (sigma : Sub S Γ Δ)
      {a b : Args S as Γ}, StepArgs R a b → StepArgs R (bindArgs sigma a) (bindArgs sigma b)
  | _, _, _, sigma, _, _, .head (bs := bs) t hHd =>
      .head (bindArgs sigma t) (step_bind (liftSub sigma bs) hHd)
  | _, _, _, sigma, _, _, .tail (bs := bs) hd hTl =>
      .tail (bind (liftSub sigma bs) hd) (stepArgs_bindArgs sigma hTl)
end

theorem steps_rename {R : List (HORule S)} {Γ Δ : Ctx S} (rho : Ren S Γ Δ)
    {s : S.Srt} {t u : Term S Γ s} (h : ReflTransGen (Step R) t u) :
    ReflTransGen (Step R) (rename rho t) (rename rho u) := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih => exact ih.tail (step_rename rho hStep)

theorem steps_bind {R : List (HORule S)} {Γ Δ : Ctx S} (sigma : Sub S Γ Δ)
    {s : S.Srt} {t u : Term S Γ s} (h : ReflTransGen (Step R) t u) :
    ReflTransGen (Step R) (bind sigma t) (bind sigma u) := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih => exact ih.tail (step_bind sigma hStep)

theorem steps_op_of_stepArgs {R : List (HORule S)} {Γ : Ctx S} {s : S.Srt}
    (o : S.Op s) {as as' : Args S (S.arity o) Γ}
    (h : ReflTransGen (StepArgs R) as as') :
    ReflTransGen (Step R) (.op o as) (.op o as') := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih => exact ih.tail (.op o hStep)

theorem stepArgs_reflTrans_head {R : List (HORule S)}
    {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    {h h' : Term S (bs ++ Γ) s} (t : Args S as Γ)
    (hh : ReflTransGen (Step R) h h') :
    ReflTransGen (StepArgs R) (.cons h t) (.cons h' t) := by
  induction hh with
  | refl => exact .refl
  | tail _ hStep ih => exact ih.tail (.head t hStep)

theorem stepArgs_reflTrans_tail {R : List (HORule S)}
    {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    (h : Term S (bs ++ Γ) s) {t t' : Args S as Γ}
    (ht : ReflTransGen (StepArgs R) t t') :
    ReflTransGen (StepArgs R) (.cons h t) (.cons h t') := by
  induction ht with
  | refl => exact .refl
  | tail _ hStep ih => exact ih.tail (.tail h hStep)

theorem steps_liftSub {R : List (HORule S)} {Γ Δ : Ctx S}
    (sigma sigma' : Sub S Γ Δ)
    (h : ∀ s v, ReflTransGen (Step R) (sigma s v) (sigma' s v)) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Γ) s),
      ReflTransGen (Step R) (liftSub sigma bs s v) (liftSub sigma' bs s v)
  | [], s, v => h s v
  | _ :: _, _, .zero => .refl
  | _ :: bs, s, .succ w =>
      steps_rename (fun _ x => .succ x) (steps_liftSub sigma sigma' h bs s w)

mutual
theorem steps_bind_pointwise {R : List (HORule S)} :
    ∀ {Γ Δ : Ctx S} (sigma sigma' : Sub S Γ Δ)
      (_ : ∀ r v, ReflTransGen (Step R) (sigma r v) (sigma' r v))
      {s : S.Srt} (t : Term S Γ s),
      ReflTransGen (Step R) (bind sigma t) (bind sigma' t)
  | _, _, _, _, h, _, .var v => h _ v
  | _, _, sigma, sigma', h, _, .op o args =>
      steps_op_of_stepArgs o (steps_bindArgs_pointwise sigma sigma' h args)

theorem steps_bindArgs_pointwise {R : List (HORule S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (sigma sigma' : Sub S Γ Δ)
      (_ : ∀ r v, ReflTransGen (Step R) (sigma r v) (sigma' r v))
      (args : Args S as Γ),
      ReflTransGen (StepArgs R) (bindArgs sigma args) (bindArgs sigma' args)
  | _, _, _, _, _, _, .nil => .refl
  | _, _, _, sigma, sigma', h, .cons (bs := bs) hd tl =>
      (stepArgs_reflTrans_head (bindArgs sigma tl)
        (steps_bind_pointwise (liftSub sigma bs) (liftSub sigma' bs)
          (steps_liftSub sigma sigma' h bs) hd)).trans
      (stepArgs_reflTrans_tail (bind (liftSub sigma' bs) hd)
        (steps_bindArgs_pointwise sigma sigma' h tl))
end

theorem steps_bind_both {R : List (HORule S)} {Γ Δ : Ctx S}
    (sigma sigma' : Sub S Γ Δ)
    (hSig : ∀ r v, ReflTransGen (Step R) (sigma r v) (sigma' r v))
    {s : S.Srt} {t t' : Term S Γ s} (hT : ReflTransGen (Step R) t t') :
    ReflTransGen (Step R) (bind sigma t) (bind sigma' t') :=
  (steps_bind sigma hT).trans (steps_bind_pointwise sigma sigma' hSig t')

theorem steps_joinSub {R : List (HORule S)} :
    ∀ {deps Γ Δ : Ctx S}
      (a a' : Sub S deps Δ) (b b' : Sub S Γ Δ)
      (_ : ∀ r v, ReflTransGen (Step R) (a r v) (a' r v))
      (_ : ∀ r y, ReflTransGen (Step R) (b r y) (b' r y))
      (s : S.Srt) (z : Var (deps ++ Γ) s),
      ReflTransGen (Step R) (ContextualAssignment.joinSub a b s z)
        (ContextualAssignment.joinSub a' b' s z)
  | [], _, _, _, _, _, _, _, hb, s, z => hb s z
  | _ :: _, _, _, _, _, _, _, ha, _, _, .zero => ha _ .zero
  | _ :: rest, _, _, a, a', b, b', ha, hb, s, .succ w =>
      steps_joinSub (deps := rest)
        (fun r v => a r (.succ v)) (fun r v => a' r (.succ v)) b b'
        (fun r v => ha r (.succ v)) hb s w

theorem steps_weakenSub {R : List (HORule S)} {Γ Δ : Ctx S} (bs : Ctx S)
    (amb amb' : Sub S Γ Δ)
    (h : ∀ r y, ReflTransGen (Step R) (amb r y) (amb' r y))
    (s : S.Srt) (y : Var Γ s) :
    ReflTransGen (Step R) (ContextualAssignment.weakenSub bs amb s y)
      (ContextualAssignment.weakenSub bs amb' s y) :=
  steps_rename (fun _ w => weakenVar bs w) (h s y)

theorem steps_argsToSub {R : List (HORule S)} :
    ∀ {deps : Ctx S} {Γ : Ctx S}
      {a b : Args S (deps.map (fun b => ([], b))) Γ},
      ReflTransGen (StepArgs R) a b →
      ∀ s (v : Var deps s), ReflTransGen (Step R) (argsToSub a s v) (argsToSub b s v)
  | [], _, _, _, _, _, v => nomatch v
  | _ :: rest, _, a, b, h, s, v => by
      induction h with
      | refl => exact .refl
      | tail _ hStep ih =>
          cases hStep with
          | head _ hHd =>
              cases v with
              | zero => exact ih.tail hHd
              | succ _ => exact ih
          | tail _ hTl =>
              cases v with
              | zero => exact ih
              | succ w =>
                  have hSub := steps_argsToSub (deps := rest) (.single hTl) s w
                  exact ih.trans hSub

mutual
theorem steps_instantiate {R : List (HORule S)} {M : List (MetaArity S)} :
    ∀ {Γ Ξ Δ : Ctx S}
      (body body' : ContextualAssignment S M Γ)
      (_ : ∀ i, ReflTransGen (Step R) (body i) (body' i))
      (amb amb' : Sub S Γ Δ)
      (_ : ∀ r y, ReflTransGen (Step R) (amb r y) (amb' r y))
      (val val' : Sub S Ξ Δ)
      (_ : ∀ r x, ReflTransGen (Step R) (val r x) (val' r x))
      {s : S.Srt} (t : Term (withMetas S M) Ξ s),
      ReflTransGen (Step R) (ContextualAssignment.instantiate body amb val t)
        (ContextualAssignment.instantiate body' amb' val' t)
  | _, _, _, _, _, _, _, _, _, _, _, hVal, _, .var v => hVal _ v
  | _, _, _, body, body', hBody, amb, amb', hAmb, val, val', hVal, _, .op (.inl f) args =>
      steps_op_of_stepArgs f
        (steps_instantiateArgs body body' hBody amb amb' hAmb val val' hVal args)
  | _, _, _, body, body', hBody, amb, amb', hAmb, val, val', hVal, _, .op (.inr (.mk i)) args =>
      steps_bind_both _ _
        (steps_joinSub _ _ amb amb'
          (steps_argsToSub
            (steps_instantiateArgs body body' hBody amb amb' hAmb val val' hVal args))
          hAmb)
        (hBody i)

theorem steps_instantiateArgs {R : List (HORule S)} {M : List (MetaArity S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Ξ Δ : Ctx S}
      (body body' : ContextualAssignment S M Γ)
      (_ : ∀ i, ReflTransGen (Step R) (body i) (body' i))
      (amb amb' : Sub S Γ Δ)
      (_ : ∀ r y, ReflTransGen (Step R) (amb r y) (amb' r y))
      (val val' : Sub S Ξ Δ)
      (_ : ∀ r x, ReflTransGen (Step R) (val r x) (val' r x))
      (args : Args (withMetas S M) as Ξ),
      ReflTransGen (StepArgs R) (ContextualAssignment.instantiateArgs body amb val args)
        (ContextualAssignment.instantiateArgs body' amb' val' args)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .nil => .refl
  | _, _, _, _, body, body', hBody, amb, amb', hAmb, val, val', hVal,
      .cons (bs := bs) hd tl =>
      (stepArgs_reflTrans_head _
        (steps_instantiate body body' hBody
          (ContextualAssignment.weakenSub (S := S) bs amb)
          (ContextualAssignment.weakenSub (S := S) bs amb')
          (steps_weakenSub (S := S) bs amb amb' hAmb)
          (liftSub val bs) (liftSub val' bs)
          (steps_liftSub val val' hVal bs) hd)).trans
      (stepArgs_reflTrans_tail _
        (steps_instantiateArgs body body' hBody amb amb' hAmb val val' hVal tl))
end

mutual
theorem parStep_subset_steps {R : List (HORule S)} :
    ∀ {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s},
      ParStep R t u → ReflTransGen (Step R) t u
  | _, _, _, _, .var _ => .refl
  | _, _, _, _, .op o hArgs => steps_op_of_stepArgs o (parArgs_subset_stepArgs hArgs)
  | _, _, _, _, .rule k hs body body' hBody => by
      cases hs
      refine ReflTransGen.head (Step.root' k body) ?_
      exact steps_instantiate body body' (fun i => parStep_subset_steps (hBody i))
        idSub idSub (fun _ _ => .refl) emptySub emptySub (fun _ v => nomatch v) (R.get k).rhs

theorem parArgs_subset_stepArgs {R : List (HORule S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {a b : Args S as Γ},
      ParArgs R a b → ReflTransGen (StepArgs R) a b
  | _, _, _, _, .nil => .refl
  | _, _, _, _, .cons (h' := hd') (t := tl) hHd hTl =>
      (stepArgs_reflTrans_head tl (parStep_subset_steps hHd)).trans
      (stepArgs_reflTrans_tail hd' (parArgs_subset_stepArgs hTl))
end

/-- Multi-step parallel reduction coincides with multi-step one-step reduction. -/
theorem reflTransGen_parStep_iff {R : List (HORule S)} {Γ : Ctx S} {s : S.Srt}
    {t u : Term S Γ s} :
    ReflTransGen (ParStep R) t u ↔ ReflTransGen (Step R) t u := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hPar ih => exact ih.trans (parStep_subset_steps hPar)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hStep ih => exact ih.tail (step_subset_parStep hStep)

mutual
/-- Parallel reduction is stable under arbitrary variable renamings. -/
theorem parStep_rename {R : List (HORule S)} :
    ∀ {Γ Δ : Ctx S} (rho : Ren S Γ Δ) {s : S.Srt} {t u : Term S Γ s},
      ParStep R t u → ParStep R (rename rho t) (rename rho u)
  | _, _, rho, _, _, _, .var v => .var (rho _ v)
  | _, _, rho, _, _, _, .op o hArgs => .op o (parArgs_renameArgs rho hArgs)
  | _, _, rho, _, _, _, .rule k hs body body' hBody => by
      cases hs
      rw [rename_instClosed, rename_instClosed]
      exact .rule' k (ContextualAssignment.mapRen rho body)
        (ContextualAssignment.mapRen rho body')
        (fun i => parStep_rename (liftRen rho ((R.get k).metas.get i).1) (hBody i))

theorem parArgs_renameArgs {R : List (HORule S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (rho : Ren S Γ Δ)
      {a b : Args S as Γ}, ParArgs R a b → ParArgs R (renameArgs rho a) (renameArgs rho b)
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, rho, _, _, .cons (bs := bs) hHd hTl =>
      .cons (parStep_rename (liftRen rho bs) hHd) (parArgs_renameArgs rho hTl)
end

theorem parStep_liftSub {R : List (HORule S)} {Γ Δ : Ctx S}
    (sigma sigma' : Sub S Γ Δ)
    (h : ∀ r v, ParStep R (sigma r v) (sigma' r v)) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Γ) s),
      ParStep R (liftSub sigma bs s v) (liftSub sigma' bs s v)
  | [], s, v => h s v
  | _ :: _, _, .zero => .var .zero
  | _ :: bs, s, .succ w =>
      parStep_rename (fun _ x => .succ x) (parStep_liftSub sigma sigma' h bs s w)

mutual
/-- Parallel reduction is closed under simultaneous parallel object substitution. -/
theorem parStep_bind {R : List (HORule S)} :
    ∀ {Γ Δ : Ctx S} (sigma sigma' : Sub S Γ Δ)
      (_ : ∀ r v, ParStep R (sigma r v) (sigma' r v))
      {s : S.Srt} {t u : Term S Γ s},
      ParStep R t u → ParStep R (bind sigma t) (bind sigma' u)
  | _, _, _, _, hSig, _, _, _, .var v => hSig _ v
  | _, _, sigma, sigma', hSig, _, _, _, .op o hArgs =>
      .op o (parArgs_bindArgs sigma sigma' hSig hArgs)
  | _, _, sigma, sigma', hSig, _, _, _, .rule k hs body body' hBody => by
      cases hs
      rw [bind_instClosed, bind_instClosed]
      exact .rule' k (ContextualAssignment.mapSub sigma body)
        (ContextualAssignment.mapSub sigma' body')
        (fun i => parStep_bind (liftSub sigma ((R.get k).metas.get i).1)
          (liftSub sigma' ((R.get k).metas.get i).1)
          (parStep_liftSub sigma sigma' hSig ((R.get k).metas.get i).1) (hBody i))

theorem parArgs_bindArgs {R : List (HORule S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S}
      (sigma sigma' : Sub S Γ Δ)
      (_ : ∀ r v, ParStep R (sigma r v) (sigma' r v))
      {a b : Args S as Γ}, ParArgs R a b → ParArgs R (bindArgs sigma a) (bindArgs sigma' b)
  | _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, sigma, sigma', hSig, _, _, .cons (bs := bs) hHd hTl =>
      .cons (parStep_bind (liftSub sigma bs) (liftSub sigma' bs)
        (parStep_liftSub sigma sigma' hSig bs) hHd)
        (parArgs_bindArgs sigma sigma' hSig hTl)
end

theorem parStep_joinSub {R : List (HORule S)} :
    ∀ {deps Γ Δ : Ctx S}
      (a a' : Sub S deps Δ) (b b' : Sub S Γ Δ)
      (_ : ∀ r v, ParStep R (a r v) (a' r v))
      (_ : ∀ r y, ParStep R (b r y) (b' r y))
      (s : S.Srt) (z : Var (deps ++ Γ) s),
      ParStep R (ContextualAssignment.joinSub a b s z)
        (ContextualAssignment.joinSub a' b' s z)
  | [], _, _, _, _, _, _, _, hb, s, z => hb s z
  | _ :: _, _, _, _, _, _, _, ha, _, _, .zero => ha _ .zero
  | _ :: rest, _, _, a, a', b, b', ha, hb, s, .succ w =>
      parStep_joinSub (deps := rest)
        (fun r v => a r (.succ v)) (fun r v => a' r (.succ v)) b b'
        (fun r v => ha r (.succ v)) hb s w

theorem parStep_weakenSub {R : List (HORule S)} {Γ Δ : Ctx S} (bs : Ctx S)
    (amb amb' : Sub S Γ Δ)
    (h : ∀ r y, ParStep R (amb r y) (amb' r y))
    (s : S.Srt) (y : Var Γ s) :
    ParStep R (ContextualAssignment.weakenSub bs amb s y)
      (ContextualAssignment.weakenSub bs amb' s y) :=
  parStep_rename (fun _ w => weakenVar bs w) (h s y)

theorem parArgs_argsToSub {R : List (HORule S)} :
    ∀ {deps : Ctx S} {Γ : Ctx S}
      {a b : Args S (deps.map (fun b => ([], b))) Γ},
      ParArgs R a b →
      ∀ s (v : Var deps s), ParStep R (argsToSub a s v) (argsToSub b s v)
  | [], _, _, _, _, _, v => nomatch v
  | _ :: _, _, .cons _ _, .cons _ _, .cons hHd _, _, .zero => hHd
  | _ :: rest, _, .cons _ _, .cons _ _, .cons _ hTl, s, .succ w =>
      parArgs_argsToSub (deps := rest) hTl s w

mutual
/-- Parallel contextual metavariable instantiation, requiring parallel steps
only on metavariables that actually occur in the template. -/
theorem parStep_instantiate_occurs {R : List (HORule S)} {M : List (MetaArity S)} :
    ∀ {Γ Ξ Δ : Ctx S}
      (body body' : ContextualAssignment S M Γ)
      (amb amb' : Sub S Γ Δ)
      (_ : ∀ r y, ParStep R (amb r y) (amb' r y))
      (val val' : Sub S Ξ Δ)
      (_ : ∀ r x, ParStep R (val r x) (val' r x))
      {s : S.Srt} (t : Term (withMetas S M) Ξ s)
      (_ : ∀ i, 0 < metaCount i t → ParStep R (body i) (body' i)),
      ParStep R (ContextualAssignment.instantiate body amb val t)
        (ContextualAssignment.instantiate body' amb' val' t)
  | _, _, _, _, _, _, _, _, _, _, hVal, _, .var v, _ => hVal _ v
  | _, _, _, body, body', amb, amb', hAmb, val, val', hVal, _, .op (.inl f) args, hBody =>
      .op f (parArgs_instantiateArgs_occurs body body' amb amb' hAmb val val' hVal args hBody)
  | _, _, _, body, body', amb, amb', hAmb, val, val', hVal, _, .op (.inr (.mk i)) args, hBody => by
      have hArgs := parArgs_instantiateArgs_occurs body body' amb amb' hAmb val val' hVal args
        (fun j hj => hBody j (by simp only [metaCount]; omega))
      have hi : ParStep R (body i) (body' i) :=
        hBody i (by simp only [metaCount, ↓reduceIte]; omega)
      exact parStep_bind _ _ (parStep_joinSub _ _ amb amb' (parArgs_argsToSub hArgs) hAmb) hi

theorem parArgs_instantiateArgs_occurs {R : List (HORule S)} {M : List (MetaArity S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Ξ Δ : Ctx S}
      (body body' : ContextualAssignment S M Γ)
      (amb amb' : Sub S Γ Δ)
      (_ : ∀ r y, ParStep R (amb r y) (amb' r y))
      (val val' : Sub S Ξ Δ)
      (_ : ∀ r x, ParStep R (val r x) (val' r x))
      (args : Args (withMetas S M) as Ξ)
      (_ : ∀ i, 0 < metaCountArgs i args → ParStep R (body i) (body' i)),
      ParArgs R (ContextualAssignment.instantiateArgs body amb val args)
        (ContextualAssignment.instantiateArgs body' amb' val' args)
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, body, body', amb, amb', hAmb, val, val', hVal,
      .cons (bs := bs) hd tl, hBody =>
      .cons
        (parStep_instantiate_occurs body body'
          (ContextualAssignment.weakenSub (S := S) bs amb)
          (ContextualAssignment.weakenSub (S := S) bs amb')
          (parStep_weakenSub (S := S) bs amb amb' hAmb)
          (liftSub val bs) (liftSub val' bs)
          (parStep_liftSub val val' hVal bs) hd
          (fun j hj => hBody j (by simp only [metaCountArgs]; omega)))
        (parArgs_instantiateArgs_occurs body body' amb amb' hAmb val val' hVal tl
          (fun j hj => hBody j (by simp only [metaCountArgs]; omega)))
end

/-- Closed-schema specialization of parallel contextual instantiation. -/
theorem parStep_instClosed_occurs {R : List (HORule S)} {M : List (MetaArity S)}
    {Γ : Ctx S} (body body' : ContextualAssignment S M Γ)
    {s : S.Srt} (t : Term (withMetas S M) [] s)
    (hBody : ∀ i, 0 < metaCount i t → ParStep R (body i) (body' i)) :
    ParStep R (instClosed body t) (instClosed body' t) :=
  parStep_instantiate_occurs body body' idSub idSub (fun _ v => .var v)
    emptySub emptySub (fun _ v => nomatch v) t hBody

theorem parStep_instantiate {R : List (HORule S)} {M : List (MetaArity S)}
    {Γ : Ctx S} (body body' : ContextualAssignment S M Γ)
    {s : S.Srt} (t : Term (withMetas S M) [] s)
    (hBody : ∀ i, ParStep R (body i) (body' i)) :
    ParStep R (instClosed body t) (instClosed body' t) :=
  parStep_instClosed_occurs body body' t (fun i _ => hBody i)

/-- A fully-extended Miller application preserves and reflects parallel steps
on its body. -/
theorem parStep_miller_iff {R : List (HORule S)} {M : List (MetaArity S)}
    {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
    (body₁ body₂ : ContextualAssignment S M Γ) (i : Fin M.length)
    (args : Args (withMetas S M) ((M.get i).1.map (fun b => ([], b))) Ξ)
    (e : RenEquiv S (M.get i).1 Ξ)
    (he : ∀ s (v : Var (M.get i).1 s),
      argsToSub args s v = Term.var (S := withMetas S M) (e.toFun s v)) :
    ParStep R
      (ContextualAssignment.instantiate body₁ P.ambientSub P.localSub (.op (.inr (.mk i)) args))
      (ContextualAssignment.instantiate body₂ P.ambientSub P.localSub (.op (.inr (.mk i)) args)) ↔
      ParStep R (body₁ i) (body₂ i) := by
  rw [miller_instantiate_eq_rename P body₁ i args e he,
      miller_instantiate_eq_rename P body₂ i args e he]
  constructor
  · intro h
    have h' := parStep_rename (millerRenInv P e) h
    rwa [rename_millerRenInv_millerRen, rename_millerRenInv_millerRen] at h'
  · exact parStep_rename (millerRen P e)

/-! ### Instantiation Congruence, Term-Size Bounds, and Unique Miller Matching -/

mutual
theorem instantiate_congr_occurs {M : List (MetaArity S)} :
    ∀ {Γ Ξ Δ : Ctx S} (body₁ body₂ : ContextualAssignment S M Γ)
      (amb : Sub S Γ Δ) (val : Sub S Ξ Δ) {s : S.Srt}
      (t : Term (withMetas S M) Ξ s)
      (_ : ∀ i, 0 < metaCount i t → body₁ i = body₂ i),
      ContextualAssignment.instantiate body₁ amb val t =
        ContextualAssignment.instantiate body₂ amb val t
  | _, _, _, _, _, _, _, _, .var _, _ => rfl
  | _, _, _, body₁, body₂, amb, val, _, .op (.inl f) args, hEq => by
      simp only [ContextualAssignment.instantiate]
      exact congrArg (Term.op f) (instantiateArgs_congr_occurs body₁ body₂ amb val args hEq)
  | _, _, _, body₁, body₂, amb, val, _, .op (.inr (.mk i)) args, hEq => by
      simp only [ContextualAssignment.instantiate, ContextualAssignment.apply]
      have hArgs := instantiateArgs_congr_occurs body₁ body₂ amb val args
        (fun j hj => hEq j (by simp only [metaCount]; omega))
      have hi : body₁ i = body₂ i :=
        hEq i (by simp only [metaCount, ↓reduceIte]; omega)
      rw [hArgs, hi]

theorem instantiateArgs_congr_occurs {M : List (MetaArity S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Ξ Δ : Ctx S}
      (body₁ body₂ : ContextualAssignment S M Γ)
      (amb : Sub S Γ Δ) (val : Sub S Ξ Δ)
      (args : Args (withMetas S M) as Ξ)
      (_ : ∀ i, 0 < metaCountArgs i args → body₁ i = body₂ i),
      ContextualAssignment.instantiateArgs body₁ amb val args =
        ContextualAssignment.instantiateArgs body₂ amb val args
  | _, _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, body₁, body₂, amb, val, .cons (bs := bs) hd tl, hEq => by
      simp only [ContextualAssignment.instantiateArgs]
      rw [instantiate_congr_occurs body₁ body₂
            (ContextualAssignment.weakenSub (S := S) bs amb) (liftSub val bs) hd
            (fun j hj => hEq j (by simp only [metaCountArgs]; omega)),
          instantiateArgs_congr_occurs body₁ body₂ amb val tl
            (fun j hj => hEq j (by simp only [metaCountArgs]; omega))]
end

mutual
theorem termSize_body_le_instantiate {M : List (MetaArity S)} :
    ∀ {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
      (body : ContextualAssignment S M Γ) {s : S.Srt}
      (p : Term (withMetas S M) Ξ s) (_ : IsFullyExtendedMiller p)
      (i : Fin M.length) (_ : 0 < metaCount i p),
      termSize (body i) ≤
        termSize (ContextualAssignment.instantiate body P.ambientSub P.localSub p)
  | _, _, _, _, _, _, .var _, _, _, hOcc => by simp [metaCount] at hOcc
  | _, _, _, P, body, _, .op (.inl f) args, hMiller, i, hOcc => by
      have hArgs := termSize_body_le_instantiateArgs P body args hMiller i hOcc
      simp only [ContextualAssignment.instantiate, termSize]
      omega
  | _, _, _, P, body, _, .op (.inr (.mk j)) margs, hMiller, i, hOcc => by
      have hZero := metaCountArgs_zero_of_millerSpine i margs hMiller
      simp only [metaCount, hZero, Nat.add_zero] at hOcc
      have hji : j = i := by
        by_cases h : j = i
        · exact h
        · simp [h] at hOcc
      subst hji
      obtain ⟨e, he⟩ := hMiller
      rw [miller_instantiate_eq_rename P body j margs e he, termSize_rename]

theorem termSize_body_le_instantiateArgs {M : List (MetaArity S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Γ Δ : Ctx S}
      (P : CtxPartition S Ξ Γ Δ) (body : ContextualAssignment S M Γ)
      (args : Args (withMetas S M) as Ξ) (_ : IsFullyExtendedMillerArgs args)
      (i : Fin M.length) (_ : 0 < metaCountArgs i args),
      termSize (body i) ≤
        argsSize (ContextualAssignment.instantiateArgs body P.ambientSub P.localSub args)
  | _, _, _, _, _, _, .nil, _, _, hOcc => by simp [metaCountArgs] at hOcc
  | _, _, _, _, P, body, .cons (bs := bs) hd tl, hMiller, i, hOcc => by
      obtain ⟨hHdM, hTlM⟩ := hMiller
      simp only [ContextualAssignment.instantiateArgs, argsSize,
        P.weakenSub_ambientSub, P.liftSub_localSub]
      simp only [metaCountArgs] at hOcc
      by_cases hInHd : 0 < metaCount i hd
      · have h1 := termSize_body_le_instantiate (P.lift bs) body hd hHdM i hInHd
        omega
      · have hInTl : 0 < metaCountArgs i tl := by omega
        have h2 := termSize_body_le_instantiateArgs P body tl hTlM i hInTl
        omega
end

/-- For a rigid-root fully-extended Miller pattern, every occurring metavariable
body has strictly smaller `termSize` than the instantiated left-hand side. -/
theorem termSize_body_lt_instClosed {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {s : S.Srt}
    (p : Term (withMetas S M) [] s)
    (hRigid : IsRigidRoot p) (hMiller : IsFullyExtendedMiller p)
    (i : Fin M.length) (hOcc : 0 < metaCount i p) :
    termSize (body i) < termSize (instClosed body p) := by
  cases p with
  | var v => exact nomatch v
  | op o args =>
      cases o with
      | inr _ => cases hRigid
      | inl f =>
          have hLe := termSize_body_le_instantiateArgs (CtxPartition.root Γ) body args hMiller i hOcc
          have hEq : instClosed body (.op (.inl f) args) =
              .op f (ContextualAssignment.instantiateArgs body
                (CtxPartition.root Γ).ambientSub (CtxPartition.root Γ).localSub args) := by
            unfold instClosed
            simp only [ContextualAssignment.instantiate]
            congr 2
            funext _ v
            exact nomatch v
          rw [hEq, termSize]
          omega

mutual
/-- Pattern matching uniqueness for fully-extended Miller patterns: if two
assignments yield the same contextual instance, they agree on every
metavariable occurring in the pattern. -/
theorem miller_match_unique {M : List (MetaArity S)} :
    ∀ {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
      (body₁ body₂ : ContextualAssignment S M Γ) {s : S.Srt}
      (p : Term (withMetas S M) Ξ s) (_ : IsFullyExtendedMiller p)
      (_ : ContextualAssignment.instantiate body₁ P.ambientSub P.localSub p =
           ContextualAssignment.instantiate body₂ P.ambientSub P.localSub p)
      (i : Fin M.length) (_ : 0 < metaCount i p),
      body₁ i = body₂ i
  | _, _, _, _, _, _, _, .var _, _, _, _, hOcc => by simp [metaCount] at hOcc
  | _, _, _, P, body₁, body₂, _, .op (.inl f) args, hMiller, hEq, i, hOcc => by
      simp only [ContextualAssignment.instantiate, Term.op.injEq, heq_eq_eq, true_and] at hEq
      exact miller_match_uniqueArgs P body₁ body₂ args hMiller hEq i hOcc
  | _, _, _, P, body₁, body₂, _, .op (.inr (.mk j)) margs, hMiller, hEq, i, hOcc => by
      have hZero := metaCountArgs_zero_of_millerSpine i margs hMiller
      simp only [metaCount, hZero, Nat.add_zero] at hOcc
      have hji : j = i := by
        by_cases h : j = i
        · exact h
        · simp [h] at hOcc
      subst hji
      obtain ⟨e, he⟩ := hMiller
      rw [miller_instantiate_eq_rename P body₁ j margs e he,
          miller_instantiate_eq_rename P body₂ j margs e he] at hEq
      have hInv := congrArg (rename (millerRenInv P e)) hEq
      rwa [rename_millerRenInv_millerRen, rename_millerRenInv_millerRen] at hInv

theorem miller_match_uniqueArgs {M : List (MetaArity S)} :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Γ Δ : Ctx S}
      (P : CtxPartition S Ξ Γ Δ) (body₁ body₂ : ContextualAssignment S M Γ)
      (args : Args (withMetas S M) as Ξ) (_ : IsFullyExtendedMillerArgs args)
      (_ : ContextualAssignment.instantiateArgs body₁ P.ambientSub P.localSub args =
           ContextualAssignment.instantiateArgs body₂ P.ambientSub P.localSub args)
      (i : Fin M.length) (_ : 0 < metaCountArgs i args),
      body₁ i = body₂ i
  | _, _, _, _, _, _, _, .nil, _, _, _, hOcc => by simp [metaCountArgs] at hOcc
  | _, _, _, _, P, body₁, body₂, .cons (bs := bs) hd tl, hMiller, hEq, i, hOcc => by
      obtain ⟨hHdM, hTlM⟩ := hMiller
      simp only [ContextualAssignment.instantiateArgs, Args.cons.injEq,
        P.weakenSub_ambientSub, P.liftSub_localSub] at hEq
      simp only [metaCountArgs] at hOcc
      by_cases hInHd : 0 < metaCount i hd
      · exact miller_match_unique (P.lift bs) body₁ body₂ hd hHdM hEq.1 i hInHd
      · exact miller_match_uniqueArgs P body₁ body₂ tl hTlM hEq.2 i (by omega)
end

/-- Closed-schema specialization of Miller pattern matching uniqueness. -/
theorem miller_linear_match_unique {M : List (MetaArity S)} {Γ : Ctx S}
    (body₁ body₂ : ContextualAssignment S M Γ) {s : S.Srt}
    (lhs : Term (withMetas S M) [] s)
    (hMiller : IsFullyExtendedMiller lhs)
    (hEq : instClosed body₁ lhs = instClosed body₂ lhs)
    (i : Fin M.length) (hOcc : 0 < metaCount i lhs) :
    body₁ i = body₂ i := by
  have hP : ContextualAssignment.instantiate body₁ (CtxPartition.root Γ).ambientSub
      (CtxPartition.root Γ).localSub lhs =
      ContextualAssignment.instantiate body₂ (CtxPartition.root Γ).ambientSub
      (CtxPartition.root Γ).localSub lhs := by
    rw [instantiate_root_eq_instClosed, instantiate_root_eq_instClosed]
    exact hEq
  exact miller_match_unique (CtxPartition.root Γ) body₁ body₂ lhs hMiller hP i hOcc

/-! ### Orthogonal Pattern Decomposition -/

theorem rigidRoot_ne_var {R : List (HORule S)} (hRigid : ∀ k : Fin R.length, IsRigidRoot (R.get k).lhs)
    {Γ : Ctx S} {s : S.Srt} (k : Fin R.length) (hs : (R.get k).sort = s)
    (body : ContextualAssignment S (R.get k).metas Γ) (v : Var Γ s) :
    hs ▸ instClosed body (R.get k).lhs ≠ Term.var v := by
  cases hs
  have hr := hRigid k
  cases hLhs : (R.get k).lhs with
  | var w => exact nomatch w
  | op o args =>
      cases o with
      | inr _ => rw [hLhs] at hr; exact False.elim hr
      | inl f =>
          simp [instClosed, ContextualAssignment.instantiate]

/-- Inversion lemma for `ParStep` avoiding dependent-elimination snags on
non-variable source indices. -/
theorem parStep_inv {R : List (HORule S)} {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s}
    (h : ParStep R t u) :
    (∃ v : Var Γ s, t = .var v ∧ u = .var v) ∨
    (∃ (o : S.Op s) (as as' : Args S (S.arity o) Γ),
      t = .op o as ∧ u = .op o as' ∧ ParArgs R as as') ∨
    (∃ (k : Fin R.length) (hs : (R.get k).sort = s)
      (body body' : ContextualAssignment S (R.get k).metas Γ),
      (∀ i, ParStep R (body i) (body' i)) ∧
      t = hs ▸ instClosed body (R.get k).lhs ∧
      u = hs ▸ instClosed body' (R.get k).rhs) := by
  cases h with
  | var v => exact Or.inl ⟨v, rfl, rfl⟩
  | op o hArgs => exact Or.inr (Or.inl ⟨o, _, _, rfl, rfl, hArgs⟩)
  | rule k hs body body' hBody =>
      exact Or.inr (Or.inr ⟨k, hs, body, body', hBody, rfl, rfl⟩)

theorem parArgs_nil_inv {R : List (HORule S)} {Γ : Ctx S} {u : Args S [] Γ}
    (_ : ParArgs R .nil u) : u = .nil := by
  cases u; rfl

theorem parArgs_cons_inv {R : List (HORule S)} {bs : List S.Srt} {s : S.Srt}
    {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
    {h : Term S (bs ++ Γ) s} {t : Args S as Γ} {u : Args S ((bs, s) :: as) Γ}
    (hPar : ParArgs R (.cons h t) u) :
    ∃ (h' : Term S (bs ++ Γ) s) (t' : Args S as Γ),
      u = .cons h' t' ∧ ParStep R h h' ∧ ParArgs R t t' := by
  cases hPar with
  | cons hHd hTl => exact ⟨_, _, rfl, hHd, hTl⟩

mutual
/-- Orthogonal pattern decomposition: any parallel step from an instance of a
fully-extended linear pattern whose rigid subterms do not overlap `R` factors
as parallel steps on the metavariable bodies. -/
theorem parStep_pattern_decomp {R : List (HORule S)} {M : List (MetaArity S)}
    (hRigid : ∀ k : Fin R.length, IsRigidRoot (R.get k).lhs) :
    ∀ {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ) {s : S.Srt}
      (p : Term (withMetas S M) Ξ s)
      (_ : IsFullyExtendedMiller p) (_ : IsLinearTerm p)
      (_ : AllRigidNonOverlapping R p)
      (body : ContextualAssignment S M Γ) {u : Term S Δ s}
      (_ : ParStep R (ContextualAssignment.instantiate body P.ambientSub P.localSub p) u),
      ∃ body' : ContextualAssignment S M Γ,
        u = ContextualAssignment.instantiate body' P.ambientSub P.localSub p ∧
        (∀ i, ParStep R (body i) (body' i)) ∧
        (∀ i, metaCount i p = 0 → body' i = body i)
  | _, _, _, P, _, .var x, _, _, _, body, u, hStep => by
      rcases parStep_inv hStep with
        ⟨v, htv, huv⟩ | ⟨o, as, as', hto, _, _⟩ | ⟨k, hs, body₂, _, _, htr, _⟩
      · simp only [ContextualAssignment.instantiate, CtxPartition.localSub, Term.var.injEq] at htv
        subst htv
        exact ⟨body, huv, fun i => parStep_refl (body i), fun _ _ => rfl⟩
      · simp [ContextualAssignment.instantiate, CtxPartition.localSub] at hto
      · exact False.elim (rigidRoot_ne_var hRigid k hs body₂ (P.inLocal _ x) htr.symm)
  | _, _, _, P, _, .op (.inl f) args, hMiller, hLin, hNo, body, u, hStep => by
      obtain ⟨hNoRoot, hNoArgs⟩ := hNo
      rcases parStep_inv hStep with
        ⟨v, htv, _⟩ | ⟨o, as, as', hto, huo, hArgs⟩ | ⟨k, hs, body₂, _, _, htr, _⟩
      · simp [ContextualAssignment.instantiate] at htv
      · simp only [ContextualAssignment.instantiate, Term.op.injEq] at hto
        rcases hto with ⟨rfl, hAs⟩
        have hAsEq : ContextualAssignment.instantiateArgs body P.ambientSub P.localSub args = as :=
          eq_of_heq hAs
        rw [← hAsEq] at hArgs
        obtain ⟨body', hu, hPar, hKeep⟩ :=
          parArgs_pattern_decomp hRigid P args hMiller hLin hNoArgs body hArgs
        exact ⟨body', by rw [huo, hu]; rfl, hPar, hKeep⟩
      · exfalso
        apply hNoRoot k hs
        refine ⟨_, body, ContextualAssignment.mapRen P.toStd body₂, ?_⟩
        have hRen := congrArg (rename P.toStd) htr
        cases hs
        rw [rename_toStd_instantiate, rename_instClosed] at hRen
        exact hRen
  | _, _, _, P, _, .op (.inr (.mk i)) margs, hMiller, _, _, body, u, hStep => by
      obtain ⟨e, he⟩ := hMiller
      rw [miller_instantiate_eq_rename P body i margs e he] at hStep
      let b' : Term S ((M.get i).1 ++ _) (M.get i).2 := rename (millerRenInv P e) u
      let body' : ContextualAssignment S M _ :=
        fun j => if hj : j = i then hj ▸ b' else body j
      refine ⟨body', ?_, ?_, ?_⟩
      · rw [miller_instantiate_eq_rename P body' i margs e he]
        have hSelf : body' i = b' := dite_eq_left rfl
        rw [hSelf, rename_millerRen_millerRenInv]
      · intro j
        by_cases hj : j = i
        · subst hj
          have hSelf : body' j = b' := dite_eq_left rfl
          rw [hSelf]
          have hPar := parStep_rename (millerRenInv P e) hStep
          rwa [rename_millerRenInv_millerRen] at hPar
        · have hOther : body' j = body j := dite_eq_right hj
          rw [hOther]
          exact parStep_refl (body j)
      · intro j hZero
        by_cases hj : j = i
        · subst hj
          simp [metaCount] at hZero
        · exact dite_eq_right hj

theorem parArgs_pattern_decomp {R : List (HORule S)} {M : List (MetaArity S)}
    (hRigid : ∀ k : Fin R.length, IsRigidRoot (R.get k).lhs) :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
      (args : Args (withMetas S M) as Ξ)
      (_ : IsFullyExtendedMillerArgs args) (_ : IsLinearArgs args)
      (_ : AllRigidNonOverlappingArgs R args)
      (body : ContextualAssignment S M Γ) {uArgs : Args S as Δ}
      (_ : ParArgs R (ContextualAssignment.instantiateArgs body P.ambientSub P.localSub args) uArgs),
      ∃ body' : ContextualAssignment S M Γ,
        uArgs = ContextualAssignment.instantiateArgs body' P.ambientSub P.localSub args ∧
        (∀ i, ParStep R (body i) (body' i)) ∧
        (∀ i, metaCountArgs i args = 0 → body' i = body i)
  | _, _, _, _, P, .nil, _, _, _, body, _, hArgs =>
      ⟨body, parArgs_nil_inv hArgs, fun i => parStep_refl (body i), fun _ _ => rfl⟩
  | _, _, _, _, P, .cons (bs := bs) hd tl, hMiller, hLin, hNo, body, _, hArgs => by
      obtain ⟨hHdM, hTlM⟩ := hMiller
      obtain ⟨hNoHd, hNoTl⟩ := hNo
      obtain ⟨uHd, uTl, huEq, hHd, hTl⟩ := parArgs_cons_inv hArgs
      have hLinHd : IsLinearTerm hd := fun i => by
        have := hLin i; simp only [metaCountArgs] at this; omega
      have hLinTl : IsLinearArgs tl := fun i => by
        have := hLin i; simp only [metaCountArgs] at this; omega
      rw [P.weakenSub_ambientSub, P.liftSub_localSub] at hHd
      obtain ⟨body₁, huHd, hPar₁, _⟩ :=
        parStep_pattern_decomp hRigid (P.lift bs) hd hHdM hLinHd hNoHd body hHd
      obtain ⟨body₂, huTl, hPar₂, hKeep₂⟩ :=
        parArgs_pattern_decomp hRigid P tl hTlM hLinTl hNoTl body hTl
      let body' : ContextualAssignment S M _ :=
        fun i => if 0 < metaCount i hd then body₁ i else body₂ i
      refine ⟨body', ?_, ?_, ?_⟩
      · rw [huEq]
        simp only [ContextualAssignment.instantiateArgs,
          P.weakenSub_ambientSub, P.liftSub_localSub]
        congr 1
        · rw [huHd]
          exact instantiate_congr_occurs body₁ body'
            (P.lift bs).ambientSub (P.lift bs).localSub hd
            (fun i hi => (ite_eq_left hi).symm)
        · rw [huTl]
          exact instantiateArgs_congr_occurs body₂ body' P.ambientSub P.localSub tl
            (fun i hi => by
              have hSum := hLin i
              simp only [metaCountArgs] at hSum
              have hNotHd : ¬ 0 < metaCount i hd := by omega
              exact (ite_eq_right hNotHd).symm)
      · intro i
        by_cases hi : 0 < metaCount i hd
        · simpa [body', hi] using hPar₁ i
        · simpa [body', hi] using hPar₂ i
      · intro i hZero
        simp only [metaCountArgs] at hZero
        have hNotHd : ¬ 0 < metaCount i hd := by omega
        have hZ2 : metaCountArgs i tl = 0 := by omega
        simpa [body', hNotHd] using hKeep₂ i hZ2
end

/-- Root-congruence specialization: if an instance of an orthogonal rule's
left-hand side takes a non-root (`ParStep.op`) parallel step, the reduct is
again an instance of the same left-hand side via parallel-reduced bodies. -/
theorem parStep_of_instance {R : List (HORule S)} (hOrth : Orthogonal R)
    {Γ : Ctx S} (k : Fin R.length)
    (body : ContextualAssignment S (R.get k).metas Γ)
    {o : S.Op (R.get k).sort}
    {as as' : Args S (S.arity o) Γ}
    (hEq : instClosed body (R.get k).lhs = Term.op o as)
    (hArgs : ParArgs R as as') :
    ∃ body' : ContextualAssignment S (R.get k).metas Γ,
      Term.op o as' = instClosed body' (R.get k).lhs ∧
      (∀ i, ParStep R (body i) (body' i)) ∧
      (∀ i, metaCount i (R.get k).lhs = 0 → body' i = body i) := by
  have hRigid := hOrth.rigidRoot k
  have hMiller := hOrth.fullyExtendedMiller k
  have hLin : IsLinearTerm (R.get k).lhs := hOrth.leftLinear k
  have hProper := hOrth.nonOverlapping.2 k
  cases hLhs : (R.get k).lhs with
  | var v => exact nomatch v
  | op head patArgs =>
      cases head with
      | inr _ => rw [hLhs] at hRigid; exact False.elim hRigid
      | inl f =>
          rw [hLhs] at hEq hMiller hLin hProper
          have hEq' :
              Term.op f (ContextualAssignment.instantiateArgs body
                (CtxPartition.root Γ).ambientSub (CtxPartition.root Γ).localSub patArgs) =
              Term.op o as := by
            rw [instantiateArgs_root_eq_instClosed]
            exact hEq
          injection hEq' with _ _ hfo hAsEq
          subst hfo
          have hAsEq' :
              ContextualAssignment.instantiateArgs body
                (CtxPartition.root Γ).ambientSub (CtxPartition.root Γ).localSub patArgs = as :=
            eq_of_heq hAsEq
          rw [← hAsEq'] at hArgs
          obtain ⟨body', hu, hPar, hKeep⟩ :=
            parArgs_pattern_decomp hOrth.rigidRoot (CtxPartition.root Γ) patArgs
              hMiller hLin hProper body hArgs
          refine ⟨body', ?_, hPar, ?_⟩
          · rw [← instantiate_root_eq_instClosed]
            exact congrArg (Term.op f) hu
          · intro i hZero
            exact hKeep i hZero

/-! ### One-Step Parallel Diamond and Main Confluence Theorems (Zero Termination Assumption) -/

theorem parStep_diamond_rule_vs_op {R : List (HORule S)} (hOrth : Orthogonal R)
    {n : Nat}
    (ih : ∀ {Γ' : Ctx S} {s' : S.Srt} {t' v₁ v₂ : Term S Γ' s'},
      termSize t' ≤ n → ParStep R t' v₁ → ParStep R t' v₂ →
      ∃ w, ParStep R v₁ w ∧ ParStep R v₂ w)
    {Γ : Ctx S} (k : Fin R.length)
    (body₁ body₁' : ContextualAssignment S (R.get k).metas Γ)
    (hBody₁ : ∀ i, ParStep R (body₁ i) (body₁' i))
    {o : S.Op (R.get k).sort} {as as₂ : Args S (S.arity o) Γ}
    (hEq : instClosed body₁ (R.get k).lhs = Term.op o as)
    (hSize : termSize (instClosed body₁ (R.get k).lhs) ≤ n + 1)
    (hArgs₂ : ParArgs R as as₂) :
    ∃ w, ParStep R (instClosed body₁' (R.get k).rhs) w ∧
         ParStep R (Term.op o as₂) w := by
  obtain ⟨body₂, hu₂, hPar₂, hKeep₂⟩ :=
    parStep_of_instance hOrth k body₁ hEq hArgs₂
  have hJoinEach : ∀ i : Fin (R.get k).metas.length,
      ∃ w : Term S (((R.get k).metas.get i).1 ++ Γ) ((R.get k).metas.get i).2,
        ParStep R (body₁' i) w ∧ ParStep R (body₂ i) w := by
    intro i
    by_cases hOcc : 0 < metaCount i (R.get k).lhs
    · have hLt := termSize_body_lt_instClosed body₁ (R.get k).lhs
        (hOrth.rigidRoot k) (hOrth.fullyExtendedMiller k) i hOcc
      exact ih (by omega) (hBody₁ i) (hPar₂ i)
    · have hZero : metaCount i (R.get k).lhs = 0 := by omega
      refine ⟨body₁' i, parStep_refl (body₁' i), ?_⟩
      rw [hKeep₂ i hZero]
      exact hBody₁ i
  obtain ⟨bodyW, hW⟩ := fin_choice_prop hJoinEach
  refine ⟨instClosed bodyW (R.get k).rhs, ?_, ?_⟩
  · exact parStep_instantiate body₁' bodyW (R.get k).rhs (fun i => (hW i).1)
  · rw [hu₂]
    exact ParStep.rule' k body₂ bodyW (fun i => (hW i).2)

theorem parArgs_diamond_of_ih {R : List (HORule S)} {n : Nat}
    (ih : ∀ {Γ' : Ctx S} {s' : S.Srt} {t' v₁ v₂ : Term S Γ' s'},
      termSize t' ≤ n → ParStep R t' v₁ → ParStep R t' v₂ →
      ∃ w, ParStep R v₁ w ∧ ParStep R v₂ w) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {a a₁ a₂ : Args S as Γ},
      argsSize a ≤ n → ParArgs R a a₁ → ParArgs R a a₂ →
      ∃ w, ParArgs R a₁ w ∧ ParArgs R a₂ w
  | _, _, _, _, _, _, .nil, .nil => ⟨.nil, .nil, .nil⟩
  | _, _, .cons hd tl, _, _, hSize, .cons hHd₁ hTl₁, .cons hHd₂ hTl₂ => by
      simp only [argsSize] at hSize
      obtain ⟨wHd, hwHd₁, hwHd₂⟩ := ih (by omega) hHd₁ hHd₂
      obtain ⟨wTl, hwTl₁, hwTl₂⟩ := parArgs_diamond_of_ih ih (by omega) hTl₁ hTl₂
      exact ⟨.cons wHd wTl, .cons hwHd₁ hwTl₁, .cons hwHd₂ hwTl₂⟩

theorem parStep_diamond_aux {R : List (HORule S)} (hOrth : Orthogonal R) :
    ∀ (n : Nat) {Γ : Ctx S} {s : S.Srt} {t u₁ u₂ : Term S Γ s},
      termSize t ≤ n → ParStep R t u₁ → ParStep R t u₂ →
      ∃ w, ParStep R u₁ w ∧ ParStep R u₂ w
  | 0, _, _, t, _, _, hSize, _, _ => by
      have hPos := termSize_pos t
      omega
  | n + 1, _, _, t, u₁, u₂, hSize, h₁, h₂ => by
      cases h₁ with
      | var v =>
          rcases parStep_inv h₂ with
            ⟨w, htv, huv⟩ | ⟨o, as, as', hto, _, _⟩ | ⟨k, hs, body₂, _, _, htr, _⟩
          · rw [huv]
            injection htv with _ _ hvw
            subst hvw
            exact ⟨.var v, .var v, .var v⟩
          · cases hto
          · exact False.elim (rigidRoot_ne_var hOrth.rigidRoot k hs body₂ v htr.symm)
      | op o hArgs₁ =>
          rcases parStep_inv h₂ with
            ⟨v, htv, _⟩ | ⟨o', as', as₂, hto, huo, hArgs₂⟩ | ⟨k, hs, body₂, body₂', hBody₂, htr, hur⟩
          · cases htv
          · injection hto with _ _ ho hAs
            subst ho
            have hAsEq : _ = as' := eq_of_heq hAs
            rw [← hAsEq] at hArgs₂
            simp only [termSize] at hSize
            obtain ⟨wArgs, hw₁, hw₂⟩ :=
              parArgs_diamond_of_ih (fun hS a b => parStep_diamond_aux hOrth n hS a b)
                (by omega) hArgs₁ hArgs₂
            exact ⟨.op o wArgs, .op o hw₁, by rw [huo]; exact .op o hw₂⟩
          · cases hs
            dsimp only at htr hur
            have hSize' : termSize (instClosed body₂ (R.get k).lhs) ≤ n + 1 := by
              rw [← htr]; exact hSize
            obtain ⟨w, hw₂, hw₁⟩ :=
              parStep_diamond_rule_vs_op hOrth
                (fun hS a b => parStep_diamond_aux hOrth n hS a b)
                k body₂ body₂' hBody₂ htr.symm hSize' hArgs₁
            exact ⟨w, hw₁, by rw [hur]; exact hw₂⟩
      | rule k₁ hs₁ body₁ body₁' hBody₁ =>
          cases hs₁
          dsimp only at hSize
          rcases parStep_inv h₂ with
            ⟨v, htv, _⟩ | ⟨o, as, as₂, hto, huo, hArgs₂⟩ | ⟨k₂, hs₂, body₂, body₂', hBody₂, htr, hur⟩
          · exact False.elim (rigidRoot_ne_var hOrth.rigidRoot k₁ rfl body₁ v htv)
          · obtain ⟨w, hw₁, hw₂⟩ := parStep_diamond_rule_vs_op hOrth
              (fun hS a b => parStep_diamond_aux hOrth n hS a b)
              k₁ body₁ body₁' hBody₁ hto hSize hArgs₂
            exact ⟨w, hw₁, by rw [huo]; exact hw₂⟩
          · have hSameRule : k₁ = k₂ := by
              by_cases hk : k₁ = k₂
              · exact hk
              · exfalso
                apply hOrth.nonOverlapping.1 k₁ k₂ hs₂ hk
                refine ⟨_, body₁, body₂, ?_⟩
                rw [instAt_nil, ← instClosed_castSort]
                exact htr
            subst hSameRule
            cases hs₂
            dsimp only at htr hur
            have hJoinEach : ∀ i : Fin (R.get k₁).metas.length,
                ∃ w : Term S (((R.get k₁).metas.get i).1 ++ _) ((R.get k₁).metas.get i).2,
                  0 < metaCount i (R.get k₁).lhs →
                    ParStep R (body₁' i) w ∧ ParStep R (body₂' i) w := by
              intro i
              by_cases hOcc : 0 < metaCount i (R.get k₁).lhs
              · have hBodyEq : body₁ i = body₂ i :=
                  miller_linear_match_unique body₁ body₂ (R.get k₁).lhs
                    (hOrth.fullyExtendedMiller k₁) htr i hOcc
                have hLt := termSize_body_lt_instClosed body₁ (R.get k₁).lhs
                  (hOrth.rigidRoot k₁) (hOrth.fullyExtendedMiller k₁) i hOcc
                have hBody₂i : ParStep R (body₁ i) (body₂' i) := by
                  rw [hBodyEq]; exact hBody₂ i
                obtain ⟨w, hw₁, hw₂⟩ :=
                  parStep_diamond_aux hOrth n (by omega) (hBody₁ i) hBody₂i
                exact ⟨w, fun _ => ⟨hw₁, hw₂⟩⟩
              · exact ⟨body₁' i, fun h => False.elim (hOcc h)⟩
            obtain ⟨bodyW, hW⟩ := fin_choice_prop hJoinEach
            refine ⟨instClosed bodyW (R.get k₁).rhs, ?_, ?_⟩
            · exact parStep_instClosed_occurs body₁' bodyW (R.get k₁).rhs
                (fun i hi => (hW i (hOrth.rhsVarsInLhs k₁ i hi)).1)
            · rw [hur]
              exact parStep_instClosed_occurs body₂' bodyW (R.get k₁).rhs
                (fun i hi => (hW i (hOrth.rhsVarsInLhs k₁ i hi)).2)

/-- **One-Step Parallel Diamond** for orthogonal higher-order rewrite systems,
proved with no termination assumption. -/
theorem parStep_diamond {R : List (HORule S)} (hOrth : Orthogonal R)
    {Γ : Ctx S} {s : S.Srt} {t u₁ u₂ : Term S Γ s}
    (h₁ : ParStep R t u₁) (h₂ : ParStep R t u₂) :
    Relation.Join (ParStep R) u₁ u₂ :=
  parStep_diamond_aux hOrth (termSize t) (Nat.le_refl _) h₁ h₂

/-- **Main Theorem 1 (Orthogonal Higher-Order Confluence)**: every orthogonal
higher-order rewrite system over any free binding signature is confluent in
every context and sort, without any termination assumption. -/
theorem orthogonal_ho_confluent {R : List (HORule S)} (hOrth : Orthogonal R)
    (Γ : Ctx S) (s : S.Srt) :
    Confluent (Step R (Γ := Γ) (s := s)) := by
  have hParConf : Confluent (ParStep R (Γ := Γ) (s := s)) :=
    confluent_of_diamond (fun h₁ h₂ => parStep_diamond hOrth h₁ h₂)
  intro source left right hL hR
  obtain ⟨common, hLC, hRC⟩ := hParConf source left right
    (reflTransGen_parStep_iff.mpr hL) (reflTransGen_parStep_iff.mpr hR)
  exact ⟨common, reflTransGen_parStep_iff.mp hLC, reflTransGen_parStep_iff.mp hRC⟩

/-- **Main Theorem 2 (Orthogonal Higher-Order Church-Rosser)**: symmetric
conversion coincides with having a common forward reduct. -/
theorem orthogonal_ho_church_rosser {R : List (HORule S)} (hOrth : Orthogonal R)
    (Γ : Ctx S) (s : S.Srt) (x y : Term S Γ s) :
    EqvGen (Step R) x y ↔ Relation.Join (ReflTransGen (Step R)) x y :=
  (orthogonal_ho_confluent hOrth Γ s).eqvGen_iff_join

/-- **Main Theorem 3 (Two-Sided Forward Pair-Joinability Equivalence)**:
forward pair reduction reaches the diagonal iff the two terms are convertible. -/
theorem orthogonal_ho_pair_join_iff_eqvGen {R : List (HORule S)} (hOrth : Orthogonal R)
    (Γ : Ctx S) (s : S.Srt) (x y : Term S Γ s) :
    PairJoinable (Step R) x y ↔ EqvGen (Step R) x y :=
  pairJoinable_iff_eqvGen_of_confluent (orthogonal_ho_confluent hOrth Γ s)

/-- **Main Theorem 4 (Equational Quotient Bridge)**: for an orthogonal
shared-metavariable rewrite system, contextual equational closure `EqClosure`
coincides with forward joinability and `PairJoinable`. -/
theorem orthogonal_ho_eqClosure_iff_pairJoinable {M : List (MetaArity S)}
    (R : List (HORuleM S M)) (hOrth : Orthogonal (R.map HORuleM.toHORule))
    (Γ : Ctx S) (s : S.Srt) (x y : Term S Γ s) :
    EqClosure (toEqAxioms R) x y ↔ PairJoinable (Step (R.map HORuleM.toHORule)) x y :=
  (eqvGen_step_iff_eqClosure R).symm.trans
    (orthogonal_ho_pair_join_iff_eqvGen hOrth Γ s x y).symm

theorem orthogonal_ho_eqClosure_iff_join {M : List (MetaArity S)}
    (R : List (HORuleM S M)) (hOrth : Orthogonal (R.map HORuleM.toHORule))
    (Γ : Ctx S) (s : S.Srt) (x y : Term S Γ s) :
    EqClosure (toEqAxioms R) x y ↔
      Relation.Join (ReflTransGen (Step (R.map HORuleM.toHORule))) x y :=
  (orthogonal_ho_eqClosure_iff_pairJoinable R hOrth Γ s x y).trans pairJoinable_iff_join

/-- The identity renaming equivalence on any context. -/
def RenEquiv.refl (Γ : Ctx S) : RenEquiv S Γ Γ where
  toFun := fun _ v => v
  invFun := fun _ v => v
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

end HORewriteSystems

/-! ## Section 4: Positive Controls (Genuinely Higher-Order, Including Non-Terminating) -/

namespace PositiveControls

/-- Single term sort for the untyped lambda calculus. -/
inductive LamSrt where
  | tm
  deriving DecidableEq

/-- Operators of the untyped lambda calculus with a ground constant `c0`. -/
inductive LamOp : LamSrt → Type where
  | lam : LamOp .tm
  | app : LamOp .tm
  | c0 : LamOp .tm

instance (s : LamSrt) : DecidableEq (LamOp s) := fun a b =>
  match s, a, b with
  | .tm, .lam, .lam => isTrue rfl
  | .tm, .app, .app => isTrue rfl
  | .tm, .c0, .c0 => isTrue rfl
  | .tm, .lam, .app => isFalse (fun h => by cases h)
  | .tm, .lam, .c0 => isFalse (fun h => by cases h)
  | .tm, .app, .lam => isFalse (fun h => by cases h)
  | .tm, .app, .c0 => isFalse (fun h => by cases h)
  | .tm, .c0, .lam => isFalse (fun h => by cases h)
  | .tm, .c0, .app => isFalse (fun h => by cases h)

/-- Binding signature of the untyped lambda calculus with a constant. -/
abbrev LamSig : Signature where
  Srt := LamSrt
  Op := LamOp
  arity := fun {_} o => match o with
    | .lam => [([.tm], .tm)]
    | .app => [([], .tm), ([], .tm)]
    | .c0 => []

abbrev lamTerm {Γ : Ctx LamSig} (body : Term LamSig (.tm :: Γ) .tm) : Term LamSig Γ .tm :=
  Term.op (S := LamSig) LamOp.lam (.cons body .nil)

abbrev appTerm {Γ : Ctx LamSig} (f a : Term LamSig Γ .tm) : Term LamSig Γ .tm :=
  Term.op (S := LamSig) LamOp.app (.cons f (.cons a .nil))

abbrev c0Term {Γ : Ctx LamSig} : Term LamSig Γ .tm :=
  Term.op (S := LamSig) LamOp.c0 .nil

/-- Metavariable signature for beta-reduction: `B[x]` and `A[]`. -/
abbrev betaMetas : List (MetaArity LamSig) := [([.tm], .tm), ([], .tm)]

/-- Higher-order beta-reduction rule: `app (lam x. B[x]) A → B[A]`. -/
abbrev betaRuleM : HORuleM LamSig betaMetas where
  sort := .tm
  lhs :=
    Term.op (S := withMetas LamSig betaMetas) (Sum.inl LamOp.app)
      (.cons (bs := [])
        (Term.op (S := withMetas LamSig betaMetas) (Sum.inl LamOp.lam)
          (.cons (bs := [LamSrt.tm])
            (Term.op (S := withMetas LamSig betaMetas)
              (Sum.inr (MetaOp.mk (M := betaMetas) (0 : Fin 2)))
              (.cons (bs := []) (.var .zero) .nil))
            .nil))
        (.cons (bs := [])
          (Term.op (S := withMetas LamSig betaMetas)
            (Sum.inr (MetaOp.mk (M := betaMetas) (1 : Fin 2))) .nil)
          .nil))
  rhs :=
    Term.op (S := withMetas LamSig betaMetas)
      (Sum.inr (MetaOp.mk (M := betaMetas) (0 : Fin 2)))
      (.cons (bs := [])
        (Term.op (S := withMetas LamSig betaMetas)
          (Sum.inr (MetaOp.mk (M := betaMetas) (1 : Fin 2))) .nil) .nil)

abbrev lamRulesM : List (HORuleM LamSig betaMetas) := [betaRuleM]

abbrev lamRules : List (HORule LamSig) := lamRulesM.map HORuleM.toHORule

/-- Beta-reduction is an orthogonal higher-order rewrite system. -/
theorem orthogonal_lamRules : Orthogonal lamRules where
  rigidRoot := fun k => match k with
    | ⟨0, _⟩ => trivial
    | ⟨_ + 1, h⟩ => by simp [lamRules, lamRulesM] at h
  fullyExtendedMiller := fun k => match k with
    | ⟨0, _⟩ => by
        refine ⟨⟨⟨RenEquiv.refl (S := LamSig) [LamSrt.tm], ?_⟩, trivial⟩,
                ⟨⟨RenEquiv.refl (S := LamSig) [], ?_⟩, trivial⟩⟩
        · intro s v
          cases v with
          | zero => rfl
          | succ w => exact nomatch w
        · intro s v
          exact nomatch v
    | ⟨_ + 1, h⟩ => by simp [lamRules, lamRulesM] at h
  leftLinear := fun k => match k with
    | ⟨0, _⟩ => fun i => match i with
        | ⟨0, _⟩ => Nat.le_refl 1
        | ⟨1, _⟩ => Nat.le_refl 1
        | ⟨_ + 2, h⟩ => by simp [lamRules, lamRulesM, HORuleM.toHORule, betaMetas] at h; omega
    | ⟨_ + 1, h⟩ => by simp [lamRules, lamRulesM] at h
  rhsVarsInLhs := fun k => match k with
    | ⟨0, _⟩ => fun i _ => match i with
        | ⟨0, _⟩ => Nat.zero_lt_one
        | ⟨1, _⟩ => Nat.zero_lt_one
        | ⟨_ + 2, h⟩ => by simp [lamRules, lamRulesM, HORuleM.toHORule, betaMetas] at h; omega
    | ⟨_ + 1, h⟩ => by simp [lamRules, lamRulesM] at h
  nonOverlapping := nonOverlapping_of_syntacticallyNonOverlapping (by decide)

/-- Untyped lambda calculus is confluent in every context without termination. -/
theorem lam_confluent (Γ : Ctx LamSig) :
    Confluent (Step lamRules (Γ := Γ) (s := .tm)) :=
  orthogonal_ho_confluent orthogonal_lamRules Γ .tm

/-- Church-Rosser equivalence for untyped lambda calculus. -/
theorem lam_church_rosser (Γ : Ctx LamSig) (x y : Term LamSig Γ .tm) :
    EqvGen (Step lamRules) x y ↔ Relation.Join (ReflTransGen (Step lamRules)) x y :=
  orthogonal_ho_church_rosser orthogonal_lamRules Γ .tm x y

/-- Forward pair-joinability coincides with conversion for untyped lambda calculus. -/
theorem lam_pairJoin_iff_eqvGen (Γ : Ctx LamSig) (x y : Term LamSig Γ .tm) :
    PairJoinable (Step lamRules) x y ↔ EqvGen (Step lamRules) x y :=
  orthogonal_ho_pair_join_iff_eqvGen orthogonal_lamRules Γ .tm x y

/-- Equational quotient bridge for untyped lambda calculus. -/
theorem lam_eqClosure_iff_pairJoinable (Γ : Ctx LamSig) (x y : Term LamSig Γ .tm) :
    EqClosure (toEqAxioms lamRulesM) x y ↔ PairJoinable (Step lamRules) x y :=
  orthogonal_ho_eqClosure_iff_pairJoinable lamRulesM orthogonal_lamRules Γ .tm x y

/-- Helper assignment supplying body `b` and argument `a` for beta-reduction. -/
abbrev betaBody {Γ : Ctx LamSig} (b : Term LamSig (.tm :: Γ) .tm) (a : Term LamSig Γ .tm) :
    ContextualAssignment LamSig betaMetas Γ
  | ⟨0, _⟩ => b
  | ⟨1, _⟩ => a

/-- Firing beta-reduction at the root: `app (lam x. b) a → inst b a`. -/
theorem beta_step {Γ : Ctx LamSig} (b : Term LamSig (.tm :: Γ) .tm) (a : Term LamSig Γ .tm) :
    Step lamRules (appTerm (lamTerm b) a) (inst b a) := by
  have hStep := Step.root' (R := lamRules) (Γ := Γ) ⟨0, by decide⟩ (betaBody b a)
  have hL : instClosed (betaBody b a) betaRuleM.lhs = appTerm (lamTerm b) a := by
    unfold instClosed
    simp only [ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs,
      ContextualAssignment.apply]
    have h1 :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := LamSig) (dependencies := [LamSrt.tm])
            (argsToSub (S := LamSig) (bs := [LamSrt.tm]) (Args.cons (bs := [])
              (Term.var (S := LamSig) (Var.zero : Var (LamSrt.tm :: Γ) LamSrt.tm)) Args.nil))
            (ContextualAssignment.weakenSub (S := LamSig) [LamSrt.tm]
              (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ)))))
          b = b := by
      have hId :
          ContextualAssignment.joinSub (S := LamSig) (dependencies := [LamSrt.tm])
            (argsToSub (S := LamSig) (bs := [LamSrt.tm]) (Args.cons (bs := [])
              (Term.var (S := LamSig) (Var.zero : Var (LamSrt.tm :: Γ) LamSrt.tm)) Args.nil))
            (ContextualAssignment.weakenSub (S := LamSig) [LamSrt.tm]
              (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ)))) =
          (fun _ v => Term.var v) := by
        funext s v
        cases v with
        | zero => rfl
        | succ w => rfl
      rw [hId, bind_id]
    have h2 :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := LamSig) (dependencies := [])
            (argsToSub (S := LamSig) (bs := []) Args.nil)
            (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ))))
          a = a :=
      bind_weakenSub_nil_id a
    exact congrArg₂ (fun x y => appTerm (lamTerm x) y) h1 h2
  have hR : instClosed (betaBody b a) betaRuleM.rhs = inst b a := by
    unfold instClosed inst
    simp only [ContextualAssignment.instantiate, ContextualAssignment.apply]
    have hA :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := LamSig) (dependencies := [])
            (argsToSub (S := LamSig) (bs := []) Args.nil)
            (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ))))
          a = a :=
      bind_weakenSub_nil_id a
    have hExt :
        ContextualAssignment.joinSub (S := LamSig) (dependencies := [LamSrt.tm])
          (argsToSub (S := LamSig) (bs := [LamSrt.tm]) (Args.cons (bs := []) a Args.nil))
          (idSub (Γ := Γ)) = extend a := by
      funext s v
      cases v with
      | zero => rfl
      | succ w => rfl
    calc Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := LamSig) (dependencies := [LamSrt.tm])
            (argsToSub (S := LamSig) (bs := [LamSrt.tm]) (Args.cons (bs := [])
              (Mettapedia.OSLF.Binding.bind
                (ContextualAssignment.joinSub (S := LamSig) (dependencies := [])
                  (argsToSub (S := LamSig) (bs := []) Args.nil)
                  (ContextualAssignment.weakenSub (S := LamSig) [] (idSub (Γ := Γ))))
                a) Args.nil))
            (idSub (Γ := Γ)))
          b
        = Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := LamSig) (dependencies := [LamSrt.tm])
            (argsToSub (S := LamSig) (bs := [LamSrt.tm]) (Args.cons (bs := []) a Args.nil))
            (idSub (Γ := Γ)))
          b := by rw [hA]
      _ = Mettapedia.OSLF.Binding.bind (extend a) b := by rw [hExt]
  change Step lamRules (instClosed (betaBody b a) betaRuleM.lhs)
    (instClosed (betaBody b a) betaRuleM.rhs) at hStep
  rwa [hL, hR] at hStep

/-- The self-application term `λx. x x`. -/
abbrev omegaHalf : Term LamSig [] .tm :=
  lamTerm (appTerm (.var .zero) (.var .zero))

/-- The non-terminating combinator `Ω = (λx. x x) (λx. x x)`. -/
abbrev omega : Term LamSig [] .tm :=
  appTerm omegaHalf omegaHalf

/-- `Ω` beta-reduces to itself in one step. -/
theorem omega_step_omega : Step lamRules omega omega :=
  beta_step (appTerm (.var .zero) (.var .zero)) omegaHalf

/-- Untyped lambda calculus is genuinely non-terminating (`Ω` is not accessible). -/
theorem lam_not_terminating :
    ¬ Acc (fun target source => Step lamRules source target) omega := by
  intro hAcc
  have hNe : ∀ t : Term LamSig [] .tm,
      Acc (fun target source => Step lamRules source target) t → t ≠ omega := by
    intro t h
    induction h with
    | intro x _ ih =>
        intro hx
        subst hx
        exact ih omega omega_step_omega rfl
  exact hNe omega hAcc rfl

/-- `(λx. c0) Ω`, which both diverges (reducing `Ω`) and beta-reduces to `c0`. -/
abbrev kConstOmega : Term LamSig [] .tm :=
  appTerm (lamTerm c0Term) omega

/-- `(λx. x) c0`, another redex convertible to `c0` and `(λx. c0) Ω`. -/
abbrev idC0 : Term LamSig [] .tm :=
  appTerm (lamTerm (.var .zero)) c0Term

theorem kConstOmega_self_step : Step lamRules kConstOmega kConstOmega :=
  Step.op (S := LamSig) LamOp.app (.tail (lamTerm c0Term) (.head .nil omega_step_omega))

theorem kConstOmega_step_c0 : Step lamRules kConstOmega c0Term :=
  beta_step c0Term omega

theorem idC0_step_c0 : Step lamRules idC0 c0Term :=
  beta_step (.var .zero) c0Term

/-- Positive control 1: despite non-termination of `Ω` and the infinite loop on
`(λx. c0) Ω`, `(λx. c0) Ω` and `c0` (and `(λx. x) c0`) are convertible and
forward pair-joinable by `orthogonal_ho_pair_join_iff_eqvGen`. -/
theorem lam_k_omega_joinable :
    EqvGen (Step lamRules) kConstOmega c0Term ∧
    PairJoinable (Step lamRules) kConstOmega c0Term ∧
    EqvGen (Step lamRules) kConstOmega idC0 ∧
    PairJoinable (Step lamRules) kConstOmega idC0 := by
  have hEq1 : EqvGen (Step lamRules) kConstOmega c0Term := .rel _ _ kConstOmega_step_c0
  have hEq2 : EqvGen (Step lamRules) kConstOmega idC0 :=
    .trans _ c0Term _ hEq1 (.symm _ _ (.rel _ _ idC0_step_c0))
  exact ⟨hEq1, (lam_pairJoin_iff_eqvGen [] _ _).mpr hEq1,
         hEq2, (lam_pairJoin_iff_eqvGen [] _ _).mpr hEq2⟩

/-- `λx. (λy. y x) c0` — a redex strictly beneath a binder, referring to `x`. -/
abbrev underBinder₁ : Term LamSig [] .tm :=
  lamTerm (appTerm (lamTerm (appTerm (.var .zero) (.var (.succ .zero)))) c0Term)

/-- `λx. c0 x` — the common reduct strictly beneath the binder. -/
abbrev underBinderTarget : Term LamSig [] .tm :=
  lamTerm (appTerm c0Term (.var .zero))

/-- `λx. (λy. y) (c0 x)` — a second redex beneath the binder joining at `λx. c0 x`. -/
abbrev underBinder₂ : Term LamSig [] .tm :=
  lamTerm (appTerm (lamTerm (.var .zero)) (appTerm c0Term (.var .zero)))

theorem underBinder₁_step : Step lamRules underBinder₁ underBinderTarget :=
  Step.op (S := LamSig) LamOp.lam
    (.head .nil (beta_step (appTerm (.var .zero) (.var (.succ .zero))) c0Term))

theorem underBinder₂_step : Step lamRules underBinder₂ underBinderTarget :=
  Step.op (S := LamSig) LamOp.lam
    (.head .nil (beta_step (.var .zero) (appTerm c0Term (.var .zero))))

/-- Positive control 2: nontrivial higher-order reduction strictly beneath a
binder preserving outer bound variables without capture, with `PairJoinable ↔ EqvGen`. -/
theorem lam_under_binder_joinable :
    EqvGen (Step lamRules) underBinder₁ underBinder₂ ∧
    PairJoinable (Step lamRules) underBinder₁ underBinder₂ ∧
    EqClosure (toEqAxioms lamRulesM) underBinder₁ underBinder₂ := by
  have hEq : EqvGen (Step lamRules) underBinder₁ underBinder₂ :=
    .trans _ underBinderTarget _
      (.rel _ _ underBinder₁_step)
      (.symm _ _ (.rel _ _ underBinder₂_step))
  have hPair : PairJoinable (Step lamRules) underBinder₁ underBinder₂ :=
    (lam_pairJoin_iff_eqvGen [] _ _).mpr hEq
  exact ⟨hEq, hPair, (lam_eqClosure_iff_pairJoinable [] _ _).mpr hPair⟩

/-! ### Positive Control 3: Multi-Rule 2-Binder System with Nontrivial Permutation (`swap`)

Rules:
- `swap (lam2 x y. B[y, x]) → lam2 x y. B[x, y]` (2-binder nontrivial `RenEquiv` transposition)
- `app2 (lam2 x y. B[x, y]) A₁ A₂ → B[A₁, A₂]` (simultaneous 2-binder beta-reduction)

Exercises multiple rules with distinct metavariable lists, a 2-binder prefix
`[.tm, .tm]`, a genuinely non-identity `RenEquiv` (`swapRenEquiv`), automatic
`NonOverlapping` via `syntacticallyNonOverlapping`, and a concrete commuting
confluence diamond where root `swap` and inner `app2` beneath 2 binders join. -/
namespace Swap2

inductive Srt where
  | tm
  deriving DecidableEq

inductive Op : Srt → Type where
  | lam2 : Op .tm
  | swap : Op .tm
  | app2 : Op .tm
  | pair : Op .tm
  | c0 : Op .tm
  | c1 : Op .tm

instance (s : Srt) : DecidableEq (Op s) := fun a b =>
  match s, a, b with
  | .tm, .lam2, .lam2 => isTrue rfl
  | .tm, .swap, .swap => isTrue rfl
  | .tm, .app2, .app2 => isTrue rfl
  | .tm, .pair, .pair => isTrue rfl
  | .tm, .c0, .c0 => isTrue rfl
  | .tm, .c1, .c1 => isTrue rfl
  | .tm, .lam2, .swap => isFalse (fun h => by cases h)
  | .tm, .lam2, .app2 => isFalse (fun h => by cases h)
  | .tm, .lam2, .pair => isFalse (fun h => by cases h)
  | .tm, .lam2, .c0 => isFalse (fun h => by cases h)
  | .tm, .lam2, .c1 => isFalse (fun h => by cases h)
  | .tm, .swap, .lam2 => isFalse (fun h => by cases h)
  | .tm, .swap, .app2 => isFalse (fun h => by cases h)
  | .tm, .swap, .pair => isFalse (fun h => by cases h)
  | .tm, .swap, .c0 => isFalse (fun h => by cases h)
  | .tm, .swap, .c1 => isFalse (fun h => by cases h)
  | .tm, .app2, .lam2 => isFalse (fun h => by cases h)
  | .tm, .app2, .swap => isFalse (fun h => by cases h)
  | .tm, .app2, .pair => isFalse (fun h => by cases h)
  | .tm, .app2, .c0 => isFalse (fun h => by cases h)
  | .tm, .app2, .c1 => isFalse (fun h => by cases h)
  | .tm, .pair, .lam2 => isFalse (fun h => by cases h)
  | .tm, .pair, .swap => isFalse (fun h => by cases h)
  | .tm, .pair, .app2 => isFalse (fun h => by cases h)
  | .tm, .pair, .c0 => isFalse (fun h => by cases h)
  | .tm, .pair, .c1 => isFalse (fun h => by cases h)
  | .tm, .c0, .lam2 => isFalse (fun h => by cases h)
  | .tm, .c0, .swap => isFalse (fun h => by cases h)
  | .tm, .c0, .app2 => isFalse (fun h => by cases h)
  | .tm, .c0, .pair => isFalse (fun h => by cases h)
  | .tm, .c0, .c1 => isFalse (fun h => by cases h)
  | .tm, .c1, .lam2 => isFalse (fun h => by cases h)
  | .tm, .c1, .swap => isFalse (fun h => by cases h)
  | .tm, .c1, .app2 => isFalse (fun h => by cases h)
  | .tm, .c1, .pair => isFalse (fun h => by cases h)
  | .tm, .c1, .c0 => isFalse (fun h => by cases h)

abbrev SwapSig : Signature where
  Srt := Srt
  Op := Op
  arity := fun {_} o => match o with
    | .lam2 => [([.tm, .tm], .tm)]
    | .swap => [([], .tm)]
    | .app2 => [([], .tm), ([], .tm), ([], .tm)]
    | .pair => [([], .tm), ([], .tm)]
    | .c0 => []
    | .c1 => []

abbrev lam2Term {Γ : Ctx SwapSig} (b : Term SwapSig (.tm :: .tm :: Γ) .tm) : Term SwapSig Γ .tm :=
  Term.op (S := SwapSig) Op.lam2 (.cons b .nil)

abbrev swapTerm {Γ : Ctx SwapSig} (t : Term SwapSig Γ .tm) : Term SwapSig Γ .tm :=
  Term.op (S := SwapSig) Op.swap (.cons t .nil)

abbrev app2Term {Γ : Ctx SwapSig} (f a₁ a₂ : Term SwapSig Γ .tm) : Term SwapSig Γ .tm :=
  Term.op (S := SwapSig) Op.app2 (.cons f (.cons a₁ (.cons a₂ .nil)))

abbrev pairTerm {Γ : Ctx SwapSig} (x y : Term SwapSig Γ .tm) : Term SwapSig Γ .tm :=
  Term.op (S := SwapSig) Op.pair (.cons x (.cons y .nil))

abbrev c0Term {Γ : Ctx SwapSig} : Term SwapSig Γ .tm :=
  Term.op (S := SwapSig) Op.c0 .nil

abbrev c1Term {Γ : Ctx SwapSig} : Term SwapSig Γ .tm :=
  Term.op (S := SwapSig) Op.c1 .nil

/-- Nontrivial transposition on the 2-binder prefix `[.tm, .tm]`. -/
def swapRenEquiv : RenEquiv SwapSig [.tm, .tm] [.tm, .tm] where
  toFun := fun _ v => match v with
    | .zero => .succ .zero
    | .succ .zero => .zero
    | .succ (.succ w) => nomatch w
  invFun := fun _ v => match v with
    | .zero => .succ .zero
    | .succ .zero => .zero
    | .succ (.succ w) => nomatch w
  left_inv := fun _ v => match v with
    | .zero => rfl
    | .succ .zero => rfl
    | .succ (.succ w) => nomatch w
  right_inv := fun _ v => match v with
    | .zero => rfl
    | .succ .zero => rfl
    | .succ (.succ w) => nomatch w

/-- Witness that `swapRenEquiv` is genuinely not the identity renaming. -/
theorem swapRenEquiv_nontrivial :
    swapRenEquiv.toFun .tm .zero ≠ .zero := by
  intro h; cases h

/-- Ambient-preserving transposition of the two innermost bound variables. -/
def swapTwoRen {Γ : Ctx SwapSig} : Ren SwapSig (.tm :: .tm :: Γ) (.tm :: .tm :: Γ) :=
  fun _ v => match v with
    | .zero => .succ .zero
    | .succ .zero => .zero
    | .succ (.succ w) => .succ (.succ w)

theorem rename_swapTwoRen_involutive {Γ : Ctx SwapSig} {s : Srt}
    (t : Term SwapSig (.tm :: .tm :: Γ) s) :
    rename swapTwoRen (rename swapTwoRen t) = t := by
  rw [rename_comp]
  have hId : (fun r v => swapTwoRen (Γ := Γ) r (swapTwoRen (Γ := Γ) r v)) = fun _ v => v := by
    funext r v
    cases v with
    | zero => rfl
    | succ w =>
      cases w with
      | zero => rfl
      | succ u => rfl
  rw [hId, rename_id]

/-- Simultaneous substitution of the two innermost bound variables. -/
def inst2Sub {Γ : Ctx SwapSig} (a₁ a₂ : Term SwapSig Γ .tm) :
    Sub SwapSig (.tm :: .tm :: Γ) Γ :=
  fun _ v => match v with
    | .zero => a₁
    | .succ .zero => a₂
    | .succ (.succ w) => .var w

abbrev swapMetas : List (MetaArity SwapSig) := [([.tm, .tm], .tm)]

/-- Rule 1: `swap (lam2 x y. B[y, x]) → lam2 x y. B[x, y]` (nontrivial 2-binder permutation). -/
abbrev swapRule : HORule SwapSig where
  metas := swapMetas
  sort := .tm
  lhs :=
    Term.op (S := withMetas SwapSig swapMetas) (Sum.inl Op.swap)
      (.cons (bs := [])
        (Term.op (S := withMetas SwapSig swapMetas) (Sum.inl Op.lam2)
          (.cons (bs := [Srt.tm, Srt.tm])
            (Term.op (S := withMetas SwapSig swapMetas)
              (Sum.inr (MetaOp.mk (M := swapMetas) (0 : Fin 1)))
              (.cons (bs := [])
                (Term.var (S := withMetas SwapSig swapMetas)
                  (Var.succ Var.zero : Var [Srt.tm, Srt.tm] Srt.tm))
                (.cons (bs := [])
                  (Term.var (S := withMetas SwapSig swapMetas)
                    (Var.zero : Var [Srt.tm, Srt.tm] Srt.tm))
                  .nil)))
            .nil))
        .nil)
  rhs :=
    Term.op (S := withMetas SwapSig swapMetas) (Sum.inl Op.lam2)
      (.cons (bs := [Srt.tm, Srt.tm])
        (Term.op (S := withMetas SwapSig swapMetas)
          (Sum.inr (MetaOp.mk (M := swapMetas) (0 : Fin 1)))
          (.cons (bs := [])
            (Term.var (S := withMetas SwapSig swapMetas)
              (Var.zero : Var [Srt.tm, Srt.tm] Srt.tm))
            (.cons (bs := [])
              (Term.var (S := withMetas SwapSig swapMetas)
                (Var.succ Var.zero : Var [Srt.tm, Srt.tm] Srt.tm))
              .nil)))
        .nil)

abbrev beta2Metas : List (MetaArity SwapSig) := [([.tm, .tm], .tm), ([], .tm), ([], .tm)]

/-- Rule 2: `app2 (lam2 x y. B[x, y]) A₁ A₂ → B[A₁, A₂]` (2-binder beta-reduction). -/
abbrev beta2Rule : HORule SwapSig where
  metas := beta2Metas
  sort := .tm
  lhs :=
    Term.op (S := withMetas SwapSig beta2Metas) (Sum.inl Op.app2)
      (.cons (bs := [])
        (Term.op (S := withMetas SwapSig beta2Metas) (Sum.inl Op.lam2)
          (.cons (bs := [Srt.tm, Srt.tm])
            (Term.op (S := withMetas SwapSig beta2Metas)
              (Sum.inr (MetaOp.mk (M := beta2Metas) (0 : Fin 3)))
              (.cons (bs := [])
                (Term.var (S := withMetas SwapSig beta2Metas)
                  (Var.zero : Var [Srt.tm, Srt.tm] Srt.tm))
                (.cons (bs := [])
                  (Term.var (S := withMetas SwapSig beta2Metas)
                    (Var.succ Var.zero : Var [Srt.tm, Srt.tm] Srt.tm))
                  .nil)))
            .nil))
        (.cons (bs := [])
          (Term.op (S := withMetas SwapSig beta2Metas)
            (Sum.inr (MetaOp.mk (M := beta2Metas) (1 : Fin 3))) .nil)
          (.cons (bs := [])
            (Term.op (S := withMetas SwapSig beta2Metas)
              (Sum.inr (MetaOp.mk (M := beta2Metas) (2 : Fin 3))) .nil)
            .nil)))
  rhs :=
    Term.op (S := withMetas SwapSig beta2Metas)
      (Sum.inr (MetaOp.mk (M := beta2Metas) (0 : Fin 3)))
      (.cons (bs := [])
        (Term.op (S := withMetas SwapSig beta2Metas)
          (Sum.inr (MetaOp.mk (M := beta2Metas) (1 : Fin 3))) .nil)
        (.cons (bs := [])
          (Term.op (S := withMetas SwapSig beta2Metas)
            (Sum.inr (MetaOp.mk (M := beta2Metas) (2 : Fin 3))) .nil)
          .nil))

abbrev swapRules : List (HORule SwapSig) := [swapRule, beta2Rule]

/-- Both rules form a genuinely orthogonal multi-rule 2-binder HO system,
using the nontrivial transposition `swapRenEquiv` and decidable
`syntacticallyNonOverlapping`. -/
theorem orthogonal_swapRules : Orthogonal swapRules where
  rigidRoot := fun k => match k with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
    | ⟨_ + 2, h⟩ => by simp [swapRules] at h; omega
  fullyExtendedMiller := fun k => match k with
    | ⟨0, _⟩ => by
        refine ⟨⟨⟨swapRenEquiv, ?_⟩, trivial⟩, trivial⟩
        intro s v
        cases v with
        | zero => rfl
        | succ w =>
          cases w with
          | zero => rfl
          | succ u => exact nomatch u
    | ⟨1, _⟩ => by
        refine ⟨⟨⟨RenEquiv.refl (S := SwapSig) [.tm, .tm], ?_⟩, trivial⟩,
                ⟨⟨RenEquiv.refl (S := SwapSig) [], ?_⟩,
                 ⟨⟨RenEquiv.refl (S := SwapSig) [], ?_⟩, trivial⟩⟩⟩
        · intro s v
          cases v with
          | zero => rfl
          | succ w =>
            cases w with
            | zero => rfl
            | succ u => exact nomatch u
        · intro s v; exact nomatch v
        · intro s v; exact nomatch v
    | ⟨_ + 2, h⟩ => by simp [swapRules] at h; omega
  leftLinear := fun k => match k with
    | ⟨0, _⟩ => fun i => match i with
        | ⟨0, _⟩ => Nat.le_refl 1
        | ⟨_ + 1, h⟩ => by simp [swapRules, swapMetas] at h
    | ⟨1, _⟩ => fun i => match i with
        | ⟨0, _⟩ => Nat.le_refl 1
        | ⟨1, _⟩ => Nat.le_refl 1
        | ⟨2, _⟩ => Nat.le_refl 1
        | ⟨_ + 3, h⟩ => by simp [swapRules, beta2Metas] at h; omega
    | ⟨_ + 2, h⟩ => by simp [swapRules] at h; omega
  rhsVarsInLhs := fun k => match k with
    | ⟨0, _⟩ => fun i _ => match i with
        | ⟨0, _⟩ => Nat.zero_lt_one
        | ⟨_ + 1, h⟩ => by simp [swapRules, swapMetas] at h
    | ⟨1, _⟩ => fun i _ => match i with
        | ⟨0, _⟩ => Nat.zero_lt_one
        | ⟨1, _⟩ => Nat.zero_lt_one
        | ⟨2, _⟩ => Nat.zero_lt_one
        | ⟨_ + 3, h⟩ => by simp [swapRules, beta2Metas] at h; omega
    | ⟨_ + 2, h⟩ => by simp [swapRules] at h; omega
  nonOverlapping := nonOverlapping_of_syntacticallyNonOverlapping (by decide)

theorem swap_confluent (Γ : Ctx SwapSig) :
    Confluent (Step swapRules (Γ := Γ) (s := .tm)) :=
  orthogonal_ho_confluent orthogonal_swapRules Γ .tm

theorem swap_pairJoin_iff_eqvGen (Γ : Ctx SwapSig) (x y : Term SwapSig Γ .tm) :
    PairJoinable (Step swapRules) x y ↔ EqvGen (Step swapRules) x y :=
  orthogonal_ho_pair_join_iff_eqvGen orthogonal_swapRules Γ .tm x y

abbrev swapBody {Γ : Ctx SwapSig} (b : Term SwapSig (.tm :: .tm :: Γ) .tm) :
    ContextualAssignment SwapSig swapMetas Γ
  | ⟨0, _⟩ => b

theorem swap_step {Γ : Ctx SwapSig} (b : Term SwapSig (.tm :: .tm :: Γ) .tm) :
    Step swapRules (swapTerm (lam2Term b)) (lam2Term (rename swapTwoRen b)) := by
  have hStep := Step.root' (R := swapRules) (Γ := Γ) (0 : Fin 2) (swapBody (rename swapTwoRen b))
  have hL : instClosed (swapBody (rename swapTwoRen b)) swapRule.lhs = swapTerm (lam2Term b) := by
    unfold instClosed
    simp only [ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs,
      ContextualAssignment.apply]
    have hSub :
        ContextualAssignment.joinSub (S := SwapSig) (dependencies := [.tm, .tm])
          (argsToSub (S := SwapSig) (bs := [.tm, .tm])
            (Args.cons (bs := [])
              (Term.var (S := SwapSig) (Var.succ Var.zero : Var (.tm :: .tm :: Γ) .tm))
              (Args.cons (bs := [])
                (Term.var (S := SwapSig) (Var.zero : Var (.tm :: .tm :: Γ) .tm))
                Args.nil)))
          (ContextualAssignment.weakenSub (S := SwapSig) [.tm, .tm]
            (ContextualAssignment.weakenSub (S := SwapSig) [] (idSub (Γ := Γ)))) =
        fun s v => Term.var (swapTwoRen (Γ := Γ) s v) := by
      funext s v
      cases v with
      | zero => rfl
      | succ w =>
        cases w with
        | zero => rfl
        | succ u => rfl
    have hInner :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := SwapSig) (dependencies := [.tm, .tm])
            (argsToSub (S := SwapSig) (bs := [.tm, .tm])
              (Args.cons (bs := [])
                (Term.var (S := SwapSig) (Var.succ Var.zero : Var (.tm :: .tm :: Γ) .tm))
                (Args.cons (bs := [])
                  (Term.var (S := SwapSig) (Var.zero : Var (.tm :: .tm :: Γ) .tm))
                  Args.nil)))
            (ContextualAssignment.weakenSub (S := SwapSig) [.tm, .tm]
              (ContextualAssignment.weakenSub (S := SwapSig) [] (idSub (Γ := Γ)))))
          (rename swapTwoRen b) = b := by
      rw [hSub, bind_var_eq_rename (rho := swapTwoRen (Γ := Γ)), rename_swapTwoRen_involutive]
    exact congrArg (fun x => swapTerm (lam2Term x)) hInner
  have hR : instClosed (swapBody (rename swapTwoRen b)) swapRule.rhs =
      lam2Term (rename swapTwoRen b) := by
    unfold instClosed
    simp only [ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs,
      ContextualAssignment.apply]
    have hId :
        ContextualAssignment.joinSub (S := SwapSig) (dependencies := [.tm, .tm])
          (argsToSub (S := SwapSig) (bs := [.tm, .tm])
            (Args.cons (bs := [])
              (Term.var (S := SwapSig) (Var.zero : Var (.tm :: .tm :: Γ) .tm))
              (Args.cons (bs := [])
                (Term.var (S := SwapSig) (Var.succ Var.zero : Var (.tm :: .tm :: Γ) .tm))
                Args.nil)))
          (ContextualAssignment.weakenSub (S := SwapSig) [.tm, .tm] (idSub (Γ := Γ))) =
        fun _ v => Term.var v := by
      funext s v
      cases v with
      | zero => rfl
      | succ w =>
        cases w with
        | zero => rfl
        | succ u => rfl
    have hInner :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := SwapSig) (dependencies := [.tm, .tm])
            (argsToSub (S := SwapSig) (bs := [.tm, .tm])
              (Args.cons (bs := [])
                (Term.var (S := SwapSig) (Var.zero : Var (.tm :: .tm :: Γ) .tm))
                (Args.cons (bs := [])
                  (Term.var (S := SwapSig) (Var.succ Var.zero : Var (.tm :: .tm :: Γ) .tm))
                  Args.nil)))
            (ContextualAssignment.weakenSub (S := SwapSig) [.tm, .tm] (idSub (Γ := Γ))))
          (rename swapTwoRen b) = rename swapTwoRen b := by
      rw [hId, bind_id]
    exact congrArg lam2Term hInner
  change Step swapRules
    (instClosed (swapBody (rename swapTwoRen b)) swapRule.lhs)
    (instClosed (swapBody (rename swapTwoRen b)) swapRule.rhs) at hStep
  rwa [hL, hR] at hStep

abbrev beta2Body {Γ : Ctx SwapSig}
    (b : Term SwapSig (.tm :: .tm :: Γ) .tm) (a₁ a₂ : Term SwapSig Γ .tm) :
    ContextualAssignment SwapSig beta2Metas Γ
  | ⟨0, _⟩ => b
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂

theorem beta2_step {Γ : Ctx SwapSig}
    (b : Term SwapSig (.tm :: .tm :: Γ) .tm) (a₁ a₂ : Term SwapSig Γ .tm) :
    Step swapRules (app2Term (lam2Term b) a₁ a₂)
      (Mettapedia.OSLF.Binding.bind (inst2Sub a₁ a₂) b) := by
  have hStep := Step.root' (R := swapRules) (Γ := Γ) (1 : Fin 2) (beta2Body b a₁ a₂)
  have hL : instClosed (beta2Body b a₁ a₂) beta2Rule.lhs = app2Term (lam2Term b) a₁ a₂ := by
    unfold instClosed
    simp only [ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs,
      ContextualAssignment.apply]
    have hId :
        ContextualAssignment.joinSub (S := SwapSig) (dependencies := [.tm, .tm])
          (argsToSub (S := SwapSig) (bs := [.tm, .tm])
            (Args.cons (bs := [])
              (Term.var (S := SwapSig) (Var.zero : Var (.tm :: .tm :: Γ) .tm))
              (Args.cons (bs := [])
                (Term.var (S := SwapSig) (Var.succ Var.zero : Var (.tm :: .tm :: Γ) .tm))
                Args.nil)))
          (ContextualAssignment.weakenSub (S := SwapSig) [.tm, .tm]
            (ContextualAssignment.weakenSub (S := SwapSig) [] (idSub (Γ := Γ)))) =
        fun _ v => Term.var v := by
      funext s v
      cases v with
      | zero => rfl
      | succ w =>
        cases w with
        | zero => rfl
        | succ u => rfl
    have hB :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := SwapSig) (dependencies := [.tm, .tm])
            (argsToSub (S := SwapSig) (bs := [.tm, .tm])
              (Args.cons (bs := [])
                (Term.var (S := SwapSig) (Var.zero : Var (.tm :: .tm :: Γ) .tm))
                (Args.cons (bs := [])
                  (Term.var (S := SwapSig) (Var.succ Var.zero : Var (.tm :: .tm :: Γ) .tm))
                  Args.nil)))
            (ContextualAssignment.weakenSub (S := SwapSig) [.tm, .tm]
              (ContextualAssignment.weakenSub (S := SwapSig) [] (idSub (Γ := Γ)))))
          b = b := by
      rw [hId, bind_id]
    have hA1 :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := SwapSig) (dependencies := [])
            (argsToSub (S := SwapSig) (bs := []) Args.nil)
            (ContextualAssignment.weakenSub (S := SwapSig) [] (idSub (Γ := Γ))))
          a₁ = a₁ :=
      bind_weakenSub_nil_id (S := SwapSig) a₁
    have hA2 :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := SwapSig) (dependencies := [])
            (argsToSub (S := SwapSig) (bs := []) Args.nil)
            (ContextualAssignment.weakenSub (S := SwapSig) [] (idSub (Γ := Γ))))
          a₂ = a₂ :=
      bind_weakenSub_nil_id (S := SwapSig) a₂
    have hRes := congr (congr (congrArg (fun x y z => app2Term (lam2Term x) y z) hB) hA1) hA2
    exact hRes
  have hR : instClosed (beta2Body b a₁ a₂) beta2Rule.rhs =
      Mettapedia.OSLF.Binding.bind (inst2Sub a₁ a₂) b := by
    unfold instClosed
    simp only [ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs,
      ContextualAssignment.apply]
    have hA1 :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := SwapSig) (dependencies := [])
            (argsToSub (S := SwapSig) (bs := []) Args.nil)
            (ContextualAssignment.weakenSub (S := SwapSig) [] (idSub (Γ := Γ))))
          a₁ = a₁ :=
      bind_weakenSub_nil_id (S := SwapSig) a₁
    have hA2 :
        Mettapedia.OSLF.Binding.bind
          (ContextualAssignment.joinSub (S := SwapSig) (dependencies := [])
            (argsToSub (S := SwapSig) (bs := []) Args.nil)
            (ContextualAssignment.weakenSub (S := SwapSig) [] (idSub (Γ := Γ))))
          a₂ = a₂ :=
      bind_weakenSub_nil_id (S := SwapSig) a₂
    have hSub :
        ContextualAssignment.joinSub (S := SwapSig) (dependencies := [.tm, .tm])
          (argsToSub (S := SwapSig) (bs := [.tm, .tm])
            (Args.cons (bs := []) a₁ (Args.cons (bs := []) a₂ Args.nil)))
          (idSub (Γ := Γ)) = inst2Sub a₁ a₂ := by
      funext s v
      cases v with
      | zero => rfl
      | succ w =>
        cases w with
        | zero => rfl
        | succ u => rfl
    dsimp only [beta2Body]
    rw [hA1, hA2, hSub]
  change Step swapRules
    (instClosed (beta2Body b a₁ a₂) beta2Rule.lhs)
    (instClosed (beta2Body b a₁ a₂) beta2Rule.rhs) at hStep
  rwa [hL, hR] at hStep

/-- `swap (λ x y. (λ u v. pair u v) x y)` — both `swap` at root and `app2`
beneath 2 binders fire simultaneously. -/
abbrev startTerm : Term SwapSig [] .tm :=
  swapTerm (lam2Term
    (app2Term (lam2Term (pairTerm (.var .zero) (.var (.succ .zero))))
      (.var .zero) (.var (.succ .zero))))

/-- `λ x y. (λ u v. pair u v) y x` — result of firing `swap` first. -/
abbrev afterSwap : Term SwapSig [] .tm :=
  lam2Term
    (app2Term (lam2Term (pairTerm (.var .zero) (.var (.succ .zero))))
      (.var (.succ .zero)) (.var .zero))

/-- `swap (λ x y. pair x y)` — result of firing `app2` beneath 2 binders first. -/
abbrev afterBeta2 : Term SwapSig [] .tm :=
  swapTerm (lam2Term (pairTerm (.var .zero) (.var (.succ .zero))))

/-- `λ x y. pair y x` — common reduct joining both branches. -/
abbrev joinedTerm : Term SwapSig [] .tm :=
  lam2Term (pairTerm (.var (.succ .zero)) (.var .zero))

theorem start_to_afterSwap : Step swapRules startTerm afterSwap :=
  swap_step (app2Term (lam2Term (pairTerm (.var .zero) (.var (.succ .zero))))
    (.var .zero) (.var (.succ .zero)))

theorem afterSwap_to_joined : Step swapRules afterSwap joinedTerm :=
  Step.op (S := SwapSig) Op.lam2
    (.head .nil (beta2_step (pairTerm (.var .zero) (.var (.succ .zero)))
      (.var (.succ .zero)) (.var .zero)))

theorem start_to_afterBeta2 : Step swapRules startTerm afterBeta2 :=
  Step.op (S := SwapSig) Op.swap
    (.head .nil (Step.op (S := SwapSig) Op.lam2
      (.head .nil (beta2_step (pairTerm (.var .zero) (.var (.succ .zero)))
        (.var .zero) (.var (.succ .zero))))))

theorem afterBeta2_to_joined : Step swapRules afterBeta2 joinedTerm :=
  swap_step (pairTerm (.var .zero) (.var (.succ .zero)))

theorem joined_app_step :
    Step swapRules (app2Term joinedTerm c0Term c1Term) (pairTerm c1Term c0Term) :=
  beta2_step (pairTerm (.var (.succ .zero)) (.var .zero)) c0Term c1Term

/-- Positive control 3: concrete 2-binder permutation and multi-rule commuting
diamond where `swap` at root and `app2` under 2 binders produce distinct
reducts that join forward at `λ x y. pair y x`, and applying the result to
`(c0, c1)` swaps them to `pair c1 c0`. -/
theorem swap_commuting_diamond :
    afterSwap ≠ afterBeta2 ∧
    EqvGen (Step swapRules) afterSwap afterBeta2 ∧
    PairJoinable (Step swapRules) afterSwap afterBeta2 ∧
    Step swapRules (app2Term joinedTerm c0Term c1Term) (pairTerm c1Term c0Term) := by
  have hNe : afterSwap ≠ afterBeta2 := fun h => by cases h
  have hEq : EqvGen (Step swapRules) afterSwap afterBeta2 :=
    .trans _ startTerm _
      (.symm _ _ (.rel _ _ start_to_afterSwap))
      (.rel _ _ start_to_afterBeta2)
  exact ⟨hNe, hEq, (swap_pairJoin_iff_eqvGen [] _ _).mpr hEq, joined_app_step⟩

end Swap2

end PositiveControls

/-! ## Section 5: Negative Controls and Structural Boundary Control

Seven isolated confluence negative controls (`NegLeftLinear`, `NegMillerSpine`,
`NegRootOverlap`, `NegSubtermOverlap`, `NegExtraRhs`, `NegAmbientLaw`,
`NegConditional`) each drop a single strictly necessary condition while
preserving all others and establish `EqvGen ∧ ¬ Join ∧ ¬ PairJoinable`.

One structural boundary control (`BoundaryFullExtended`) documents why full
extendedness is conservatively enforced in `Orthogonal`: under full
`NonOverlapping` + `IsLeftLinear` + `RhsVarsInLhs`, injective Miller spines
already suffice for confluence (Nipkow 1993 / Mayr–Nipkow 1998), whereas
dropping full extendedness breaks escape-free bijective body extraction and
allows upward redex creation (Klop–van Oostrom–van Raamsdonk 1993). -/

namespace NegativeControls

/-! ### Negative Control 1: Left-Linearity Dropped (Huet 1980)

Rules: `f(X, X) → a`, `f(X, g(X)) → b`, `c → g(c)`.
Rigid-root, fully-extended Miller, no extra RHS metavariables, and genuinely
`NonOverlapping` (by the occurs check `u ≠ g(u)`), yet `a ← f(c, c) → f(c, g(c)) → b`
with normal forms `a ≠ b`. -/
namespace NegLeftLinear

inductive Op : Unit → Type where
  | f : Op ()
  | g : Op ()
  | a : Op ()
  | b : Op ()
  | c : Op ()

abbrev Sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun {_} o => match o with
    | .f => [([], ()), ([], ())]
    | .g => [([], ())]
    | .a => []
    | .b => []
    | .c => []

abbrev fTerm {Γ : Ctx Sig} (x y : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.f (.cons x (.cons y .nil))
abbrev gTerm {Γ : Ctx Sig} (x : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.g (.cons x .nil)
abbrev aTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.a .nil
abbrev bTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.b .nil
abbrev cTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.c .nil

abbrev oneMeta : List (MetaArity Sig) := [([], ())]
abbrev mX : Term (withMetas Sig oneMeta) [] () :=
  Term.op (S := withMetas Sig oneMeta) (Sum.inr (MetaOp.mk (M := oneMeta) (0 : Fin 1))) .nil

/-- `f(X, X) → a` (non-left-linear). -/
abbrev r1 : HORule Sig where
  metas := oneMeta
  sort := ()
  lhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.f) (.cons (bs := []) mX (.cons (bs := []) mX .nil))
  rhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.a) .nil

/-- `f(X, g(X)) → b` (non-left-linear). -/
abbrev r2 : HORule Sig where
  metas := oneMeta
  sort := ()
  lhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.f)
    (.cons (bs := []) mX
      (.cons (bs := []) (Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.g) (.cons (bs := []) mX .nil)) .nil))
  rhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.b) .nil

/-- `c → g(c)`. -/
abbrev r3 : HORule Sig where
  metas := []
  sort := ()
  lhs := Term.op (S := withMetas Sig []) (Sum.inl Op.c) .nil
  rhs := Term.op (S := withMetas Sig []) (Sum.inl Op.g)
    (.cons (bs := []) (Term.op (S := withMetas Sig []) (Sum.inl Op.c) .nil) .nil)

abbrev huetRules : List (HORule Sig) := [r1, r2, r3]

theorem huet_rigidRoot : ∀ k : Fin huetRules.length, IsRigidRoot (huetRules.get k).lhs
  | ⟨0, _⟩ => trivial
  | ⟨1, _⟩ => trivial
  | ⟨2, _⟩ => trivial
  | ⟨_ + 3, h⟩ => by simp at h; omega

theorem huet_fullyExtendedMiller :
    ∀ k : Fin huetRules.length, IsFullyExtendedMiller (huetRules.get k).lhs
  | ⟨0, _⟩ => ⟨⟨RenEquiv.refl [], fun _ v => nomatch v⟩,
      ⟨⟨RenEquiv.refl [], fun _ v => nomatch v⟩, trivial⟩⟩
  | ⟨1, _⟩ => ⟨⟨RenEquiv.refl [], fun _ v => nomatch v⟩,
      ⟨⟨⟨RenEquiv.refl [], fun _ v => nomatch v⟩, trivial⟩, trivial⟩⟩
  | ⟨2, _⟩ => trivial
  | ⟨_ + 3, h⟩ => by simp at h; omega

theorem huet_rhsVarsInLhs : ∀ k : Fin huetRules.length, RhsVarsInLhs (huetRules.get k)
  | ⟨0, _⟩ => fun i hi => by simp [metaCount, metaCountArgs] at hi
  | ⟨1, _⟩ => fun i hi => by simp [metaCount, metaCountArgs] at hi
  | ⟨2, _⟩ => fun i => Fin.elim0 i
  | ⟨_ + 3, h⟩ => by simp at h; omega

theorem huet_not_leftLinear : ¬ IsLeftLinear r1 := by
  intro h
  have h0 := h (0 : Fin 1)
  have hCnt : metaCount (M := oneMeta) (0 : Fin 1) r1.lhs = 2 := rfl
  omega

theorem r1_instClosed_eq {Γ : Ctx Sig} (body : ContextualAssignment Sig oneMeta Γ) :
    instClosed body r1.lhs = fTerm (body (0 : Fin 1)) (body (0 : Fin 1)) :=
  congrArg (fun x => fTerm x x) (bind_weakenSub_nil_id (S := Sig) (body (0 : Fin 1)))

theorem r2_instClosed_eq {Γ : Ctx Sig} (body : ContextualAssignment Sig oneMeta Γ) :
    instClosed body r2.lhs = fTerm (body (0 : Fin 1)) (gTerm (body (0 : Fin 1))) :=
  congrArg₂ (fun x y => fTerm x (gTerm y))
    (bind_weakenSub_nil_id (S := Sig) (body (0 : Fin 1)))
    (bind_weakenSub_nil_nil_id (S := Sig) (body (0 : Fin 1)))

theorem r1_r2_no_overlap : ¬ OverlapsWith r1.lhs r2.lhs := by
  rintro ⟨Γ, body₁, body₂, hEq⟩
  have hOccurs : ∀ (u : Term Sig Γ ()), u ≠ gTerm u := by
    intro u hu
    have hSz := congrArg termSize hu
    simp only [termSize, argsSize] at hSz
    omega
  rw [instAt_nil, r1_instClosed_eq, r2_instClosed_eq] at hEq
  injection hEq with _ _ _ hA
  injection hA with _ _ _ _ h1 hRest
  injection hRest with _ _ _ _ h2 _
  exact hOccurs (body₂ (0 : Fin 1)) (h1.symm.trans h2)

theorem r2_r1_no_overlap : ¬ OverlapsWith r2.lhs r1.lhs := by
  rintro ⟨Γ, body₁, body₂, hEq⟩
  apply r1_r2_no_overlap
  refine ⟨Γ, body₂, body₁, ?_⟩
  rw [instAt_nil] at hEq ⊢
  exact hEq.symm

/-- Genuine occurs-check proof that `huetRules` has ZERO overlaps. -/
theorem huet_nonOverlapping : NonOverlapping huetRules := by
  constructor
  · intro k₁ k₂ hs hne
    match k₁, k₂ with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hne rfl)
    | ⟨0, _⟩, ⟨1, _⟩ => exact r1_r2_no_overlap
    | ⟨0, _⟩, ⟨2, _⟩ =>
        rintro ⟨Γ, body₁, body₂, hEq⟩
        simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩, ⟨0, _⟩ => exact r2_r1_no_overlap
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hne rfl)
    | ⟨1, _⟩, ⟨2, _⟩ =>
        rintro ⟨Γ, body₁, body₂, hEq⟩
        simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨2, _⟩, ⟨0, _⟩ =>
        rintro ⟨Γ, body₁, body₂, hEq⟩
        simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨2, _⟩, ⟨1, _⟩ =>
        rintro ⟨Γ, body₁, body₂, hEq⟩
        simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hne rfl)
    | ⟨_ + 3, h⟩, _ => simp at h; omega
    | _, ⟨_ + 3, h⟩ => simp at h; omega
  · intro k₁
    match k₁ with
    | ⟨0, _⟩ => exact ⟨trivial, trivial, trivial⟩
    | ⟨1, _⟩ =>
        refine ⟨trivial, ⟨⟨?_, trivial, trivial⟩, trivial⟩⟩
        intro k₂ _
        match k₂ with
        | ⟨0, _⟩ =>
            rintro ⟨_, _, _, hEq⟩
            simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
        | ⟨1, _⟩ =>
            rintro ⟨_, _, _, hEq⟩
            simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
        | ⟨2, _⟩ =>
            rintro ⟨_, _, _, hEq⟩
            simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
        | ⟨_ + 3, h⟩ => simp at h; omega
    | ⟨2, _⟩ => exact trivial
    | ⟨_ + 3, h⟩ => simp at h; omega

theorem aTerm_normal : IsNormal (Step huetRules) (aTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, body, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨2, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 3, h⟩ => simp at h; omega
  · cases hEq; exact stepArgs_nil_false hArgs

theorem bTerm_normal : IsNormal (Step huetRules) (bTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, body, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨2, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 3, h⟩ => simp at h; omega
  · cases hEq; exact stepArgs_nil_false hArgs

/-- Negative control 1: dropping left-linearity breaks confluence even when
rigid-root, fully-extended Miller, no extra RHS vars, and `NonOverlapping` all hold. -/
theorem huet_non_confluent :
    EqvGen (Step huetRules) (aTerm (Γ := [])) (bTerm (Γ := [])) ∧
    ¬ Relation.Join (ReflTransGen (Step huetRules)) (aTerm (Γ := [])) (bTerm (Γ := [])) ∧
    ¬ PairJoinable (Step huetRules) (aTerm (Γ := [])) (bTerm (Γ := [])) := by
  let bodyC : ContextualAssignment Sig oneMeta [] := fun i => match i with | ⟨0, _⟩ => cTerm
  have h1 : Step huetRules (fTerm cTerm cTerm) (aTerm (Γ := [])) := by
    have h := Step.root' (R := huetRules) (Γ := []) (0 : Fin 3) bodyC
    change Step huetRules (instClosed bodyC r1.lhs) (aTerm (Γ := [])) at h
    rw [r1_instClosed_eq] at h
    exact h
  have hc : Step huetRules (cTerm (Γ := [])) (gTerm cTerm) :=
    Step.root' (R := huetRules) (Γ := []) (2 : Fin 3) (fun i => Fin.elim0 i)
  have h2 : Step huetRules (fTerm cTerm cTerm) (fTerm cTerm (gTerm cTerm)) :=
    Step.op (S := Sig) Op.f (.tail cTerm (.head .nil hc))
  have h3 : Step huetRules (fTerm cTerm (gTerm cTerm)) (bTerm (Γ := [])) := by
    have h := Step.root' (R := huetRules) (Γ := []) (1 : Fin 3) bodyC
    change Step huetRules (instClosed bodyC r2.lhs) (bTerm (Γ := [])) at h
    rw [r2_instClosed_eq] at h
    exact h
  have hEqv : EqvGen (Step huetRules) (aTerm (Γ := [])) (bTerm (Γ := [])) :=
    .trans _ (fTerm cTerm cTerm) _
      (.symm _ _ (.rel _ _ h1))
      (.trans _ (fTerm cTerm (gTerm cTerm)) _ (.rel _ _ h2) (.rel _ _ h3))
  have hNe : (aTerm (Γ := [])) ≠ (bTerm (Γ := [])) := fun h => by cases h
  exact ⟨hEqv,
    not_join_of_normal_ne aTerm_normal bTerm_normal hNe,
    not_pairJoinable_of_normal_ne aTerm_normal bTerm_normal hNe⟩

end NegLeftLinear

/-! ### Negative Control 2a: Miller Pattern Spine Condition Dropped (Strictly Non-Overlapping)

Single rule: `f(lam x. M[x, x]) → M[b, c]`.
Rigid-root, left-linear, no extra RHS metavariables, AND strictly `NonOverlapping`
(checked by `syntacticallyNonOverlapping`), yet `b ← f(lam x. x) → c` with normal
forms `b ≠ c`. -/
namespace NegMillerSpine

inductive Op : Unit → Type where
  | f : Op ()
  | lam : Op ()
  | b : Op ()
  | c : Op ()

instance (s : Unit) : DecidableEq (Op s) := fun x y =>
  match s, x, y with
  | (), .f, .f => isTrue rfl
  | (), .lam, .lam => isTrue rfl
  | (), .b, .b => isTrue rfl
  | (), .c, .c => isTrue rfl
  | (), .f, .lam => isFalse (fun h => by cases h)
  | (), .f, .b => isFalse (fun h => by cases h)
  | (), .f, .c => isFalse (fun h => by cases h)
  | (), .lam, .f => isFalse (fun h => by cases h)
  | (), .lam, .b => isFalse (fun h => by cases h)
  | (), .lam, .c => isFalse (fun h => by cases h)
  | (), .b, .f => isFalse (fun h => by cases h)
  | (), .b, .lam => isFalse (fun h => by cases h)
  | (), .b, .c => isFalse (fun h => by cases h)
  | (), .c, .f => isFalse (fun h => by cases h)
  | (), .c, .lam => isFalse (fun h => by cases h)
  | (), .c, .b => isFalse (fun h => by cases h)

abbrev Sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun {_} o => match o with
    | .f => [([], ())]
    | .lam => [([()], ())]
    | .b => []
    | .c => []

abbrev fTerm {Γ : Ctx Sig} (x : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.f (.cons x .nil)
abbrev lamTerm {Γ : Ctx Sig} (x : Term Sig (() :: Γ) ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.lam (.cons x .nil)
abbrev bTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.b .nil
abbrev cTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.c .nil

abbrev dupMeta : List (MetaArity Sig) := [([(), ()], ())]

/-- `f(lam x. M[x, x]) → M[b, c]` (repeated bound variable in metavariable spine). -/
abbrev dupRule : HORule Sig where
  metas := dupMeta
  sort := ()
  lhs := Term.op (S := withMetas Sig dupMeta) (Sum.inl Op.f)
    (.cons (bs := [])
      (Term.op (S := withMetas Sig dupMeta) (Sum.inl Op.lam)
        (.cons (bs := [()])
          (Term.op (S := withMetas Sig dupMeta) (Sum.inr (MetaOp.mk (M := dupMeta) (0 : Fin 1)))
            (.cons (bs := []) (.var .zero) (.cons (bs := []) (.var .zero) .nil))) .nil))
      .nil)
  rhs := Term.op (S := withMetas Sig dupMeta) (Sum.inr (MetaOp.mk (M := dupMeta) (0 : Fin 1)))
    (.cons (bs := []) (Term.op (S := withMetas Sig dupMeta) (Sum.inl Op.b) .nil)
      (.cons (bs := []) (Term.op (S := withMetas Sig dupMeta) (Sum.inl Op.c) .nil) .nil))

abbrev nonMillerRules : List (HORule Sig) := [dupRule]

theorem nonMiller_rigidRoot :
    ∀ k : Fin nonMillerRules.length, IsRigidRoot (nonMillerRules.get k).lhs
  | ⟨0, _⟩ => trivial
  | ⟨_ + 1, h⟩ => by simp at h

theorem nonMiller_leftLinear :
    ∀ k : Fin nonMillerRules.length, IsLeftLinear (nonMillerRules.get k)
  | ⟨0, _⟩ => fun i => match i with
      | ⟨0, _⟩ => Nat.le_refl 1
      | ⟨_ + 1, h⟩ => by simp at h
  | ⟨_ + 1, h⟩ => by simp at h

theorem nonMiller_rhsVarsInLhs :
    ∀ k : Fin nonMillerRules.length, RhsVarsInLhs (nonMillerRules.get k)
  | ⟨0, _⟩ => fun i _ => match i with
      | ⟨0, _⟩ => Nat.zero_lt_one
      | ⟨_ + 1, h⟩ => by simp at h
  | ⟨_ + 1, h⟩ => by simp at h

theorem nonMiller_nonOverlapping : NonOverlapping nonMillerRules :=
  nonOverlapping_of_syntacticallyNonOverlapping (by decide)

theorem dupRule_not_fullyExtendedMiller : ¬ IsFullyExtendedMiller dupRule.lhs := by
  intro hM
  obtain ⟨hLam, _⟩ := hM
  obtain ⟨hSpine, _⟩ := hLam
  obtain ⟨e, _⟩ := hSpine
  change RenEquiv Sig [(), ()] [()] at e
  have h0 : e.toFun () .zero = .zero := by
    cases h : e.toFun () .zero with
    | zero => rfl
    | succ w => exact nomatch w
  have h1 : e.toFun () (.succ .zero) = .zero := by
    cases h : e.toFun () (.succ .zero) with
    | zero => rfl
    | succ w => exact nomatch w
  have hEq : (Var.zero : Var [(), ()] ()) = Var.succ Var.zero := by
    calc (Var.zero : Var [(), ()] ())
        = e.invFun () (e.toFun () .zero) := (e.left_inv () .zero).symm
      _ = e.invFun () (e.toFun () (.succ .zero)) := by rw [h0, h1]
      _ = Var.succ Var.zero := e.left_inv () (.succ .zero)
  cases hEq

theorem bTerm_normal : IsNormal (Step nonMillerRules) (bTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 1, h⟩ => simp at h
  · cases hEq; exact stepArgs_nil_false hArgs

theorem cTerm_normal : IsNormal (Step nonMillerRules) (cTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 1, h⟩ => simp at h
  · cases hEq; exact stepArgs_nil_false hArgs

/-- Negative control 2a: dropping the injective Miller spine condition breaks
confluence even for a single terminating, left-linear, strictly non-overlapping rule. -/
theorem nonMiller_non_confluent :
    EqvGen (Step nonMillerRules) (bTerm (Γ := [])) (cTerm (Γ := [])) ∧
    ¬ Relation.Join (ReflTransGen (Step nonMillerRules)) (bTerm (Γ := [])) (cTerm (Γ := [])) ∧
    ¬ PairJoinable (Step nonMillerRules) (bTerm (Γ := [])) (cTerm (Γ := [])) := by
  let body0 : ContextualAssignment Sig dupMeta [] :=
    fun i => match i with | ⟨0, _⟩ => Term.var (Var.zero : Var [(), ()] ())
  let body1 : ContextualAssignment Sig dupMeta [] :=
    fun i => match i with | ⟨0, _⟩ => Term.var (Var.succ Var.zero : Var [(), ()] ())
  have hb : Step nonMillerRules (fTerm (lamTerm (.var .zero))) (bTerm (Γ := [])) :=
    Step.root' (R := nonMillerRules) (Γ := []) (0 : Fin 1) body0
  have hc : Step nonMillerRules (fTerm (lamTerm (.var .zero))) (cTerm (Γ := [])) :=
    Step.root' (R := nonMillerRules) (Γ := []) (0 : Fin 1) body1
  have hEqv : EqvGen (Step nonMillerRules) (bTerm (Γ := [])) (cTerm (Γ := [])) :=
    .trans _ (fTerm (lamTerm (.var .zero))) _ (.symm _ _ (.rel _ _ hb)) (.rel _ _ hc)
  have hNe : (bTerm (Γ := [])) ≠ (cTerm (Γ := [])) := fun h => by cases h
  exact ⟨hEqv,
    not_join_of_normal_ne bTerm_normal cTerm_normal hNe,
    not_pairJoinable_of_normal_ne bTerm_normal cTerm_normal hNe⟩

end NegMillerSpine

/-! ### Structural Boundary Control: Full Extendedness Dropped (Klop-van Oostrom-van Raamsdonk)

Rules: `f(lam x. M[]) → a` (non-fully-extended: `M` takes empty spine `[]` under binder `x`),
`f(lam x. g(x)) → c`, `g(X) → b`.

Unlike the seven isolated confluence negative controls in this section, this is
a **structural boundary control** rather than an isolated confluence
counterexample: under full `NonOverlapping` + `IsLeftLinear` + `RhsVarsInLhs`,
injective Miller spines already suffice for confluence (Nipkow 1993 /
Mayr–Nipkow 1998). Here `r2` and `r3` genuinely overlap at proper rigid subterm
`g(x)` (proved explicitly below in `r2_r3_proper_subterm_overlap`), while the
two `f`-rules `r1` and `r2` have ZERO root overlap (`r1_r2_no_root_overlap`)
precisely because `M[]` omits `x`.

The boundary control isolates the two structural consequences of dropping full
extendedness that motivate keeping it as a conservative guard in `Orthogonal`:
1. **Escape-check requirement / failure of surjective body extraction**
   (`r1_cannot_match_bound_var`): `f(lam x. M[])` cannot match `f(lam x. x)`.
2. **Upward redex creation** (`r1_upward_redex_creation`): `f(lam x. g(x))` is
   not an `r1`-redex, yet an inner `r3`-step erasing `x` produces `f(lam x. b)`,
   creating an outer `r1`-redex that fires to `a`. -/
namespace BoundaryFullExtended

inductive Op : Unit → Type where
  | f : Op ()
  | lam : Op ()
  | g : Op ()
  | a : Op ()
  | b : Op ()
  | c : Op ()

abbrev Sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun {_} o => match o with
    | .f => [([], ())]
    | .lam => [([()], ())]
    | .g => [([], ())]
    | .a => []
    | .b => []
    | .c => []

abbrev fTerm {Γ : Ctx Sig} (x : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.f (.cons x .nil)
abbrev lamTerm {Γ : Ctx Sig} (x : Term Sig (() :: Γ) ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.lam (.cons x .nil)
abbrev gTerm {Γ : Ctx Sig} (x : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.g (.cons x .nil)
abbrev aTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.a .nil
abbrev bTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.b .nil
abbrev cTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.c .nil

abbrev zeroMeta : List (MetaArity Sig) := [([], ())]

/-- `f(lam x. M[]) → a` (NOT fully extended: `M` has 0 arguments under binder `x`). -/
abbrev r1 : HORule Sig where
  metas := zeroMeta
  sort := ()
  lhs := Term.op (S := withMetas Sig zeroMeta) (Sum.inl Op.f)
    (.cons (bs := []) (Term.op (S := withMetas Sig zeroMeta) (Sum.inl Op.lam)
      (.cons (bs := [()])
        (Term.op (S := withMetas Sig zeroMeta) (Sum.inr (MetaOp.mk (M := zeroMeta) (0 : Fin 1))) .nil)
        .nil)) .nil)
  rhs := Term.op (S := withMetas Sig zeroMeta) (Sum.inl Op.a) .nil

/-- `f(lam x. g(x)) → c`. -/
abbrev r2 : HORule Sig where
  metas := []
  sort := ()
  lhs := Term.op (S := withMetas Sig []) (Sum.inl Op.f)
    (.cons (bs := []) (Term.op (S := withMetas Sig []) (Sum.inl Op.lam)
      (.cons (bs := [()]) (Term.op (S := withMetas Sig []) (Sum.inl Op.g)
        (.cons (bs := []) (.var .zero) .nil)) .nil)) .nil)
  rhs := Term.op (S := withMetas Sig []) (Sum.inl Op.c) .nil

/-- `g(X) → b`. -/
abbrev r3 : HORule Sig where
  metas := zeroMeta
  sort := ()
  lhs := Term.op (S := withMetas Sig zeroMeta) (Sum.inl Op.g)
    (.cons (bs := [])
      (Term.op (S := withMetas Sig zeroMeta) (Sum.inr (MetaOp.mk (M := zeroMeta) (0 : Fin 1))) .nil) .nil)
  rhs := Term.op (S := withMetas Sig zeroMeta) (Sum.inl Op.b) .nil

abbrev nonFullExtRules : List (HORule Sig) := [r1, r2, r3]

theorem nonFullExt_rigidRoot :
    ∀ k : Fin nonFullExtRules.length, IsRigidRoot (nonFullExtRules.get k).lhs
  | ⟨0, _⟩ => trivial
  | ⟨1, _⟩ => trivial
  | ⟨2, _⟩ => trivial
  | ⟨_ + 3, h⟩ => by simp at h; omega

theorem nonFullExt_leftLinear :
    ∀ k : Fin nonFullExtRules.length, IsLeftLinear (nonFullExtRules.get k)
  | ⟨0, _⟩ => fun i => match i with
      | ⟨0, _⟩ => Nat.le_refl 1
      | ⟨_ + 1, h⟩ => by simp at h
  | ⟨1, _⟩ => fun i => Fin.elim0 i
  | ⟨2, _⟩ => fun i => match i with
      | ⟨0, _⟩ => Nat.le_refl 1
      | ⟨_ + 1, h⟩ => by simp at h
  | ⟨_ + 3, h⟩ => by simp at h; omega

theorem nonFullExt_rhsVarsInLhs :
    ∀ k : Fin nonFullExtRules.length, RhsVarsInLhs (nonFullExtRules.get k)
  | ⟨0, _⟩ => fun i hi => by simp [metaCount, metaCountArgs] at hi
  | ⟨1, _⟩ => fun i => Fin.elim0 i
  | ⟨2, _⟩ => fun i hi => by simp [metaCount, metaCountArgs] at hi
  | ⟨_ + 3, h⟩ => by simp at h; omega

theorem r1_not_fullyExtendedMiller : ¬ IsFullyExtendedMiller r1.lhs := by
  intro hM
  obtain ⟨hLam, _⟩ := hM
  obtain ⟨hSpine, _⟩ := hLam
  obtain ⟨e, _⟩ := hSpine
  change RenEquiv Sig [] [()] at e
  exact nomatch (e.invFun () .zero)

theorem r1_instClosed_eq {Γ : Ctx Sig} (body : ContextualAssignment Sig zeroMeta Γ) :
    instClosed body r1.lhs = fTerm (lamTerm (weaken (body (0 : Fin 1)))) :=
  congrArg (fun x => fTerm (lamTerm x))
    (bind_weakenSub_one_nil_id (S := Sig) (b := ()) (body (0 : Fin 1)))

theorem r3_instClosed_eq {Γ : Ctx Sig} (body : ContextualAssignment Sig zeroMeta Γ) :
    instClosed body r3.lhs = gTerm (body (0 : Fin 1)) :=
  congrArg gTerm (bind_weakenSub_nil_id (S := Sig) (body (0 : Fin 1)))

/-- `f(lam x. M[])` fails surjective body extraction: it cannot match `f(lam x. x)`. -/
theorem r1_cannot_match_bound_var :
    ¬ ∃ body : ContextualAssignment Sig zeroMeta [],
      instClosed body r1.lhs = fTerm (lamTerm (.var .zero)) := by
  rintro ⟨body, hEq⟩
  rw [r1_instClosed_eq] at hEq
  injection hEq with _ _ _ h1
  injection h1 with _ _ _ _ h2 _
  injection h2 with _ _ _ h3
  injection h3 with _ _ _ _ hInner _
  have hCnt := congrArg holeCount hInner
  rw [holeCount_weaken, holeCount_hole] at hCnt
  cases hCnt

/-- The two `f`-rules `f(lam x. M[])` and `f(lam x. g(x))` have ZERO root overlap,
precisely because `M[]` omits the bound variable `x`. -/
theorem r1_r2_no_root_overlap : ¬ OverlapsWith r1.lhs r2.lhs := by
  rintro ⟨Γ, body₁, body₂, hEq⟩
  rw [instAt_nil, r1_instClosed_eq] at hEq
  have hR2 : instClosed body₂ r2.lhs = fTerm (lamTerm (gTerm (.var .zero))) := rfl
  rw [hR2] at hEq
  injection hEq with _ _ _ h1
  injection h1 with _ _ _ _ h2 _
  injection h2 with _ _ _ h3
  injection h3 with _ _ _ _ hInner _
  have hCnt := congrArg holeCount hInner
  rw [holeCount_weaken] at hCnt
  simp [holeCount, countVar, countVarArgs, weakenVar, sameVar_self] at hCnt

/-- Explicit transparency: `r2` (`f(lam x. g(x)) → c`) and `r3` (`g(X) → b`)
genuinely overlap at the proper rigid subterm `g(x)`, so `nonFullExtRules` does
NOT satisfy `NonOverlapping`. -/
theorem r2_r3_proper_subterm_overlap : ¬ NonOverlapping nonFullExtRules := by
  intro hNO
  have hProp := hNO.2 (1 : Fin 3)
  have hNoG : ¬ OverlapsWith
      (Term.op (S := withMetas Sig []) (Sum.inl Op.g)
        (.cons (bs := []) (.var (.zero : Var [()] ())) .nil))
      r3.lhs :=
    hProp.1.2.1.1 (2 : Fin 3) rfl
  apply hNoG
  let body₁ : ContextualAssignment Sig [] [] := fun i => Fin.elim0 i
  let body₂ : ContextualAssignment Sig zeroMeta [()] :=
    fun i => match i with | ⟨0, _⟩ => Term.var (Var.zero : Var [()] ())
  refine ⟨[], body₁, body₂, ?_⟩
  rw [r3_instClosed_eq]
  rfl

/-- Upward redex creation when full extendedness is dropped:
`f(lam x. g(x))` does not match `r1`, reduces via inner rule `r3` to
`f(lam x. b)` (erasing the bound variable `x`), and the resulting term fires
`r1` to `a`. -/
theorem r1_upward_redex_creation :
    (¬ ∃ body : ContextualAssignment Sig zeroMeta [],
      instClosed body r1.lhs = fTerm (lamTerm (gTerm (.var .zero)))) ∧
    Step nonFullExtRules (fTerm (lamTerm (gTerm (.var .zero))))
      (fTerm (lamTerm (bTerm (Γ := [()])))) ∧
    Step nonFullExtRules (fTerm (lamTerm (bTerm (Γ := [()]))))
      (aTerm (Γ := [])) := by
  have hNoMatch :
      ¬ ∃ body : ContextualAssignment Sig zeroMeta [],
        instClosed body r1.lhs = fTerm (lamTerm (gTerm (.var .zero))) := by
    rintro ⟨body, hEq⟩
    apply r1_r2_no_root_overlap
    refine ⟨[], body, (fun i => Fin.elim0 i), ?_⟩
    rw [instAt_nil]
    exact hEq
  let bodyVar0 : ContextualAssignment Sig zeroMeta [()] :=
    fun i => match i with | ⟨0, _⟩ => Term.var (Var.zero : Var [()] ())
  have hGStep : Step nonFullExtRules (gTerm (Γ := [()]) (.var .zero)) (bTerm (Γ := [()])) := by
    have h := Step.root' (R := nonFullExtRules) (Γ := [()]) (2 : Fin 3) bodyVar0
    change Step nonFullExtRules (instClosed bodyVar0 r3.lhs) (bTerm (Γ := [()])) at h
    rw [r3_instClosed_eq] at h
    exact h
  have hToFB : Step nonFullExtRules
      (fTerm (lamTerm (gTerm (.var .zero)))) (fTerm (lamTerm (bTerm (Γ := [()])))) :=
    Step.op (S := Sig) Op.f (.head .nil (Step.op (S := Sig) Op.lam (.head .nil hGStep)))
  let bodyB : ContextualAssignment Sig zeroMeta [] :=
    fun i => match i with | ⟨0, _⟩ => bTerm
  have hToA : Step nonFullExtRules (fTerm (lamTerm (bTerm (Γ := [()])))) (aTerm (Γ := [])) := by
    have h := Step.root' (R := nonFullExtRules) (Γ := []) (0 : Fin 3) bodyB
    change Step nonFullExtRules (instClosed bodyB r1.lhs) (aTerm (Γ := [])) at h
    rw [r1_instClosed_eq] at h
    exact h
  exact ⟨hNoMatch, hToFB, hToA⟩

theorem aTerm_normal : IsNormal (Step nonFullExtRules) (aTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨2, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 3, h⟩ => simp at h; omega
  · cases hEq; exact stepArgs_nil_false hArgs

theorem cTerm_normal : IsNormal (Step nonFullExtRules) (cTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨2, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 3, h⟩ => simp at h; omega
  · cases hEq; exact stepArgs_nil_false hArgs

/-- Combined boundary fork witness: `c ← f(lam x. g(x)) → f(lam x. b) → a`
shows `EqvGen a c` with distinct normal forms `a` and `c` (arising from the
`r2`/`r3` proper-subterm overlap together with `r1`'s upward redex creation). -/
theorem boundaryFullExt_fork_witness :
    EqvGen (Step nonFullExtRules) (aTerm (Γ := [])) (cTerm (Γ := [])) ∧
    ¬ Relation.Join (ReflTransGen (Step nonFullExtRules)) (aTerm (Γ := [])) (cTerm (Γ := [])) ∧
    ¬ PairJoinable (Step nonFullExtRules) (aTerm (Γ := [])) (cTerm (Γ := [])) := by
  have hToC : Step nonFullExtRules (fTerm (lamTerm (gTerm (.var .zero)))) (cTerm (Γ := [])) :=
    Step.root' (R := nonFullExtRules) (Γ := []) (1 : Fin 3) (fun i => Fin.elim0 i)
  obtain ⟨_, hToFB, hToA⟩ := r1_upward_redex_creation
  have hEqv : EqvGen (Step nonFullExtRules) (aTerm (Γ := [])) (cTerm (Γ := [])) :=
    .trans _ (fTerm (lamTerm (bTerm (Γ := [()])))) _
      (.symm _ _ (.rel _ _ hToA))
      (.trans _ (fTerm (lamTerm (gTerm (.var .zero)))) _
        (.symm _ _ (.rel _ _ hToFB))
        (.rel _ _ hToC))
  have hNe : (aTerm (Γ := [])) ≠ (cTerm (Γ := [])) := fun h => by cases h
  exact ⟨hEqv,
    not_join_of_normal_ne aTerm_normal cTerm_normal hNe,
    not_pairJoinable_of_normal_ne aTerm_normal cTerm_normal hNe⟩

end BoundaryFullExtended

/-! ### Negative Control 3a: Non-Overlapping Dropped (Root Overlap)

Rules: `f → a`, `f → b`. -/
namespace NegRootOverlap

inductive Op : Unit → Type where
  | f : Op ()
  | a : Op ()
  | b : Op ()

abbrev Sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun {_} _ => []

abbrev fTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.f .nil
abbrev aTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.a .nil
abbrev bTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.b .nil

abbrev r1 : HORule Sig :=
  ⟨[], (), Term.op (S := withMetas Sig []) (Sum.inl Op.f) .nil,
           Term.op (S := withMetas Sig []) (Sum.inl Op.a) .nil⟩
abbrev r2 : HORule Sig :=
  ⟨[], (), Term.op (S := withMetas Sig []) (Sum.inl Op.f) .nil,
           Term.op (S := withMetas Sig []) (Sum.inl Op.b) .nil⟩
abbrev rootOverlapRules : List (HORule Sig) := [r1, r2]

theorem rootOverlap_other_conditions :
    (∀ k : Fin rootOverlapRules.length, IsRigidRoot (rootOverlapRules.get k).lhs) ∧
    (∀ k : Fin rootOverlapRules.length, IsFullyExtendedMiller (rootOverlapRules.get k).lhs) ∧
    (∀ k : Fin rootOverlapRules.length, IsLeftLinear (rootOverlapRules.get k)) ∧
    (∀ k : Fin rootOverlapRules.length, RhsVarsInLhs (rootOverlapRules.get k)) ∧
    ¬ NonOverlapping rootOverlapRules := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; match k with | ⟨0, _⟩ => trivial | ⟨1, _⟩ => trivial | ⟨_ + 2, h⟩ => simp at h; omega
  · intro k; match k with | ⟨0, _⟩ => trivial | ⟨1, _⟩ => trivial | ⟨_ + 2, h⟩ => simp at h; omega
  · intro k; match k with
    | ⟨0, _⟩ => exact fun i => Fin.elim0 i
    | ⟨1, _⟩ => exact fun i => Fin.elim0 i
    | ⟨_ + 2, h⟩ => simp at h; omega
  · intro k; match k with
    | ⟨0, _⟩ => exact fun i => Fin.elim0 i
    | ⟨1, _⟩ => exact fun i => Fin.elim0 i
    | ⟨_ + 2, h⟩ => simp at h; omega
  · intro hNo
    exact hNo.1 (0 : Fin 2) (1 : Fin 2) rfl (by decide)
      ⟨[], fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩

theorem aTerm_normal : IsNormal (Step rootOverlapRules) (aTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 2, h⟩ => simp at h; omega
  · cases hEq; exact stepArgs_nil_false hArgs

theorem bTerm_normal : IsNormal (Step rootOverlapRules) (bTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 2, h⟩ => simp at h; omega
  · cases hEq; exact stepArgs_nil_false hArgs

theorem rootOverlap_non_confluent :
    EqvGen (Step rootOverlapRules) (aTerm (Γ := [])) (bTerm (Γ := [])) ∧
    ¬ Relation.Join (ReflTransGen (Step rootOverlapRules)) (aTerm (Γ := [])) (bTerm (Γ := [])) ∧
    ¬ PairJoinable (Step rootOverlapRules) (aTerm (Γ := [])) (bTerm (Γ := [])) := by
  have ha : Step rootOverlapRules (fTerm (Γ := [])) aTerm :=
    Step.root' (R := rootOverlapRules) (Γ := []) (0 : Fin 2) (fun i => Fin.elim0 i)
  have hb : Step rootOverlapRules (fTerm (Γ := [])) bTerm :=
    Step.root' (R := rootOverlapRules) (Γ := []) (1 : Fin 2) (fun i => Fin.elim0 i)
  have hEqv : EqvGen (Step rootOverlapRules) (aTerm (Γ := [])) bTerm :=
    .trans _ fTerm _ (.symm _ _ (.rel _ _ ha)) (.rel _ _ hb)
  have hNe : (aTerm (Γ := [])) ≠ bTerm := fun h => by cases h
  exact ⟨hEqv,
    not_join_of_normal_ne aTerm_normal bTerm_normal hNe,
    not_pairJoinable_of_normal_ne aTerm_normal bTerm_normal hNe⟩

end NegRootOverlap

/-! ### Negative Control 3b: Non-Overlapping Dropped (Proper-Subterm Overlap Only)

Rules: `f(g(X)) → a`, `g(b) → c`.
Zero root overlaps (`f ≠ g`), yet the proper rigid subterm `g(X)` overlaps `g(b)`,
yielding `a ← f(g(b)) → f(c)` with normal forms `a ≠ f(c)`. -/
namespace NegSubtermOverlap

inductive Op : Unit → Type where
  | f : Op ()
  | g : Op ()
  | a : Op ()
  | b : Op ()
  | c : Op ()

abbrev Sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun {_} o => match o with
    | .f => [([], ())]
    | .g => [([], ())]
    | .a => []
    | .b => []
    | .c => []

abbrev fTerm {Γ : Ctx Sig} (x : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.f (.cons x .nil)
abbrev gTerm {Γ : Ctx Sig} (x : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.g (.cons x .nil)
abbrev aTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.a .nil
abbrev bTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.b .nil
abbrev cTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.c .nil

abbrev oneMeta : List (MetaArity Sig) := [([], ())]

abbrev r1 : HORule Sig where
  metas := oneMeta
  sort := ()
  lhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.f)
    (.cons (bs := []) (Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.g)
      (.cons (bs := [])
        (Term.op (S := withMetas Sig oneMeta) (Sum.inr (MetaOp.mk (M := oneMeta) (0 : Fin 1))) .nil)
        .nil)) .nil)
  rhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.a) .nil

abbrev r2 : HORule Sig where
  metas := []
  sort := ()
  lhs := Term.op (S := withMetas Sig []) (Sum.inl Op.g)
    (.cons (bs := []) (Term.op (S := withMetas Sig []) (Sum.inl Op.b) .nil) .nil)
  rhs := Term.op (S := withMetas Sig []) (Sum.inl Op.c) .nil

abbrev subtermOverlapRules : List (HORule Sig) := [r1, r2]

theorem r1_instClosed_eq {Γ : Ctx Sig} (body : ContextualAssignment Sig oneMeta Γ) :
    instClosed body r1.lhs = fTerm (gTerm (body (0 : Fin 1))) :=
  congrArg (fun x => fTerm (gTerm x)) (bind_weakenSub_nil_nil_id (S := Sig) (body (0 : Fin 1)))

theorem subtermOverlap_other_conditions :
    (∀ k : Fin subtermOverlapRules.length, IsRigidRoot (subtermOverlapRules.get k).lhs) ∧
    (∀ k : Fin subtermOverlapRules.length, IsFullyExtendedMiller (subtermOverlapRules.get k).lhs) ∧
    (∀ k : Fin subtermOverlapRules.length, IsLeftLinear (subtermOverlapRules.get k)) ∧
    (∀ k : Fin subtermOverlapRules.length, RhsVarsInLhs (subtermOverlapRules.get k)) ∧
    (∀ (k₁ k₂ : Fin subtermOverlapRules.length)
      (hs : (subtermOverlapRules.get k₂).sort = (subtermOverlapRules.get k₁).sort),
      k₁ ≠ k₂ → ¬ OverlapsWith (subtermOverlapRules.get k₁).lhs (hs ▸ (subtermOverlapRules.get k₂).lhs)) ∧
    ¬ NonOverlapping subtermOverlapRules := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; match k with | ⟨0, _⟩ => trivial | ⟨1, _⟩ => trivial | ⟨_ + 2, h⟩ => simp at h; omega
  · intro k
    match k with
    | ⟨0, _⟩ => exact ⟨⟨⟨RenEquiv.refl [], fun _ v => nomatch v⟩, trivial⟩, trivial⟩
    | ⟨1, _⟩ => exact ⟨trivial, trivial⟩
    | ⟨_ + 2, h⟩ => simp at h; omega
  · intro k
    match k with
    | ⟨0, _⟩ => exact fun i => match i with
        | ⟨0, _⟩ => Nat.le_refl 1
        | ⟨_ + 1, h⟩ => by simp at h
    | ⟨1, _⟩ => exact fun i => Fin.elim0 i
    | ⟨_ + 2, h⟩ => simp at h; omega
  · intro k i hi
    match k with
    | ⟨0, _⟩ => simp [metaCount, metaCountArgs] at hi
    | ⟨1, _⟩ => exact Fin.elim0 i
    | ⟨_ + 2, h⟩ => simp at h; omega
  · intro k₁ k₂ _ hne
    match k₁, k₂ with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hne rfl)
    | ⟨0, _⟩, ⟨1, _⟩ =>
        rintro ⟨_, _, _, hEq⟩
        simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩, ⟨0, _⟩ =>
        rintro ⟨_, _, _, hEq⟩
        simp [instAt, instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hne rfl)
    | ⟨_ + 2, h⟩, _ => simp at h; omega
    | _, ⟨_ + 2, h⟩ => simp at h; omega
  · intro hNo
    have hProp := (hNo.2 (0 : Fin 2)).1.1 (1 : Fin 2) rfl
    apply hProp
    refine ⟨[], fun i => match i with | ⟨0, _⟩ => bTerm, fun i => Fin.elim0 i, ?_⟩
    rfl

theorem aTerm_normal : IsNormal (Step subtermOverlapRules) (aTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 2, h⟩ => simp at h; omega
  · cases hEq; exact stepArgs_nil_false hArgs

theorem fcTerm_normal : IsNormal (Step subtermOverlapRules) (fTerm (cTerm (Γ := []))) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, body, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ =>
        change fTerm (cTerm (Γ := [])) = instClosed body r1.lhs at hEq
        rw [r1_instClosed_eq] at hEq
        injection hEq with _ _ _ h1
        injection h1 with _ _ _ _ hC _
        cases hC
    | ⟨1, _⟩ =>
        simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 2, h⟩ => simp at h; omega
  · cases hEq
    cases hArgs with
    | head _ hC =>
        rcases step_inv hC with ⟨k, hs, _, hEqC, _⟩ | ⟨o', as₁, as₂, hEqC, _, hSub⟩
        · cases hs
          match k with
          | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEqC
          | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEqC
          | ⟨_ + 2, h⟩ => simp at h; omega
        · cases hEqC; exact stepArgs_nil_false hSub
    | tail _ hTail => exact stepArgs_nil_false hTail

theorem subtermOverlap_non_confluent :
    EqvGen (Step subtermOverlapRules) (aTerm (Γ := [])) (fTerm cTerm) ∧
    ¬ Relation.Join (ReflTransGen (Step subtermOverlapRules)) (aTerm (Γ := [])) (fTerm cTerm) ∧
    ¬ PairJoinable (Step subtermOverlapRules) (aTerm (Γ := [])) (fTerm cTerm) := by
  let bodyB : ContextualAssignment Sig oneMeta [] := fun i => match i with | ⟨0, _⟩ => bTerm
  have h1 : Step subtermOverlapRules (fTerm (gTerm bTerm)) (aTerm (Γ := [])) := by
    have h := Step.root' (R := subtermOverlapRules) (Γ := []) (0 : Fin 2) bodyB
    change Step subtermOverlapRules (instClosed bodyB r1.lhs) (aTerm (Γ := [])) at h
    rw [r1_instClosed_eq] at h
    exact h
  have h2 : Step subtermOverlapRules (fTerm (gTerm bTerm)) (fTerm (cTerm (Γ := []))) :=
    Step.op (S := Sig) Op.f
      (.head .nil (Step.root' (R := subtermOverlapRules) (Γ := []) (1 : Fin 2) (fun i => Fin.elim0 i)))
  have hEqv : EqvGen (Step subtermOverlapRules) (aTerm (Γ := [])) (fTerm cTerm) :=
    .trans _ (fTerm (gTerm bTerm)) _ (.symm _ _ (.rel _ _ h1)) (.rel _ _ h2)
  have hNe : (aTerm (Γ := [])) ≠ fTerm cTerm := fun h => by cases h
  exact ⟨hEqv,
    not_join_of_normal_ne aTerm_normal fcTerm_normal hNe,
    not_pairJoinable_of_normal_ne aTerm_normal fcTerm_normal hNe⟩

end NegSubtermOverlap

/-! ### Negative Control 4: No Extra RHS Variables Dropped (`RhsVarsInLhs`)

Single rule: `f → X` where `X` does not occur in `lhs`.
Rigid-root, fully-extended Miller, left-linear, and strictly `NonOverlapping`,
yet `a ← f → b` with normal forms `a ≠ b`. -/
namespace NegExtraRhs

inductive Op : Unit → Type where
  | f : Op ()
  | a : Op ()
  | b : Op ()

instance (s : Unit) : DecidableEq (Op s) := fun x y =>
  match s, x, y with
  | (), .f, .f => isTrue rfl
  | (), .a, .a => isTrue rfl
  | (), .b, .b => isTrue rfl
  | (), .f, .a => isFalse (fun h => by cases h)
  | (), .f, .b => isFalse (fun h => by cases h)
  | (), .a, .f => isFalse (fun h => by cases h)
  | (), .a, .b => isFalse (fun h => by cases h)
  | (), .b, .f => isFalse (fun h => by cases h)
  | (), .b, .a => isFalse (fun h => by cases h)

abbrev Sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun {_} _ => []

abbrev fTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.f .nil
abbrev aTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.a .nil
abbrev bTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.b .nil

abbrev oneMeta : List (MetaArity Sig) := [([], ())]

abbrev extraRhsRule : HORule Sig where
  metas := oneMeta
  sort := ()
  lhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.f) .nil
  rhs := Term.op (S := withMetas Sig oneMeta) (Sum.inr (MetaOp.mk (M := oneMeta) (0 : Fin 1))) .nil

abbrev extraRhsRules : List (HORule Sig) := [extraRhsRule]

theorem extraRhs_other_conditions :
    (∀ k : Fin extraRhsRules.length, IsRigidRoot (extraRhsRules.get k).lhs) ∧
    (∀ k : Fin extraRhsRules.length, IsFullyExtendedMiller (extraRhsRules.get k).lhs) ∧
    (∀ k : Fin extraRhsRules.length, IsLeftLinear (extraRhsRules.get k)) ∧
    NonOverlapping extraRhsRules ∧
    ¬ RhsVarsInLhs extraRhsRule := by
  refine ⟨?_, ?_, ?_, nonOverlapping_of_syntacticallyNonOverlapping (by decide), ?_⟩
  · intro k; match k with | ⟨0, _⟩ => trivial | ⟨_ + 1, h⟩ => simp at h
  · intro k; match k with | ⟨0, _⟩ => trivial | ⟨_ + 1, h⟩ => simp at h
  · intro k; match k with
    | ⟨0, _⟩ => exact fun i => match i with
        | ⟨0, _⟩ => Nat.zero_le 1
        | ⟨_ + 1, h⟩ => by simp at h
    | ⟨_ + 1, h⟩ => simp at h
  · intro h
    have h0 := h (0 : Fin 1) Nat.zero_lt_one
    simp [metaCount, metaCountArgs] at h0

theorem aTerm_normal : IsNormal (Step extraRhsRules) (aTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 1, h⟩ => simp at h
  · cases hEq; exact stepArgs_nil_false hArgs

theorem bTerm_normal : IsNormal (Step extraRhsRules) (bTerm (Γ := [])) := by
  intro u hStep
  rcases step_inv hStep with ⟨k, hs, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 1, h⟩ => simp at h
  · cases hEq; exact stepArgs_nil_false hArgs

theorem extraRhs_non_confluent :
    EqvGen (Step extraRhsRules) (aTerm (Γ := [])) (bTerm (Γ := [])) ∧
    ¬ Relation.Join (ReflTransGen (Step extraRhsRules)) (aTerm (Γ := [])) (bTerm (Γ := [])) ∧
    ¬ PairJoinable (Step extraRhsRules) (aTerm (Γ := [])) (bTerm (Γ := [])) := by
  let bodyA : ContextualAssignment Sig oneMeta [] := fun i => match i with | ⟨0, _⟩ => aTerm
  let bodyB : ContextualAssignment Sig oneMeta [] := fun i => match i with | ⟨0, _⟩ => bTerm
  have ha : Step extraRhsRules (fTerm (Γ := [])) aTerm :=
    Step.root' (R := extraRhsRules) (Γ := []) (0 : Fin 1) bodyA
  have hb : Step extraRhsRules (fTerm (Γ := [])) bTerm :=
    Step.root' (R := extraRhsRules) (Γ := []) (0 : Fin 1) bodyB
  have hEqv : EqvGen (Step extraRhsRules) (aTerm (Γ := [])) bTerm :=
    .trans _ fTerm _ (.symm _ _ (.rel _ _ ha)) (.rel _ _ hb)
  have hNe : (aTerm (Γ := [])) ≠ bTerm := fun h => by cases h
  exact ⟨hEqv,
    not_join_of_normal_ne aTerm_normal bTerm_normal hNe,
    not_pairJoinable_of_normal_ne aTerm_normal bTerm_normal hNe⟩

end NegExtraRhs

/-! ### Negative Control 5: Ambient Carrier Equations Dropped

Adding an unoriented symmetric law `comm : add(X, Y) = add(Y, X)` alongside an
orthogonal rewrite system makes `add(a, b)` and `add(b, a)` convertible under the
combined relation while forward-only reduction cannot join them. -/
namespace NegAmbientLaw

inductive Op : Unit → Type where
  | add : Op ()
  | a : Op ()
  | b : Op ()

abbrev Sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun {_} o => match o with
    | .add => [([], ()), ([], ())]
    | .a => []
    | .b => []

abbrev addTerm {Γ : Ctx Sig} (x y : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.add (.cons x (.cons y .nil))
abbrev aTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.a .nil
abbrev bTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.b .nil

abbrev twoMetas : List (MetaArity Sig) := [([], ()), ([], ())]

abbrev commAxiom : EqAxiom Sig twoMetas where
  ctx := []
  sort := ()
  lhs := Term.op (S := withMetas Sig twoMetas) (Sum.inl Op.add)
    (.cons (bs := []) (Term.op (S := withMetas Sig twoMetas) (Sum.inr (MetaOp.mk (M := twoMetas) (0 : Fin 2))) .nil)
      (.cons (bs := []) (Term.op (S := withMetas Sig twoMetas) (Sum.inr (MetaOp.mk (M := twoMetas) (1 : Fin 2))) .nil) .nil))
  rhs := Term.op (S := withMetas Sig twoMetas) (Sum.inl Op.add)
    (.cons (bs := []) (Term.op (S := withMetas Sig twoMetas) (Sum.inr (MetaOp.mk (M := twoMetas) (1 : Fin 2))) .nil)
      (.cons (bs := []) (Term.op (S := withMetas Sig twoMetas) (Sum.inr (MetaOp.mk (M := twoMetas) (0 : Fin 2))) .nil) .nil))

abbrev commE : List (EqAxiom Sig twoMetas) := [commAxiom]

abbrev emptyRules : List (HORule Sig) := []

theorem orthogonal_emptyRules : Orthogonal emptyRules where
  rigidRoot := fun k => Fin.elim0 k
  fullyExtendedMiller := fun k => Fin.elim0 k
  leftLinear := fun k => Fin.elim0 k
  rhsVarsInLhs := fun k => Fin.elim0 k
  nonOverlapping := ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩

/-- Combined relation adjoining ambient commutativity to forward rewriting. -/
def CombinedStep {Γ : Ctx Sig} (x y : Term Sig Γ ()) : Prop :=
  Step emptyRules x y ∨ EqClosure commE x y

mutual
theorem emptyStep_false :
    ∀ {Γ : Ctx Sig} {s : Unit} {x y : Term Sig Γ s}, Step emptyRules x y → False
  | _, _, _, _, .root k _ _ => Fin.elim0 k
  | _, _, _, _, .op _ hArgs => emptyStepArgs_false hArgs

theorem emptyStepArgs_false :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx Sig} {a b : Args Sig as Γ},
      StepArgs emptyRules a b → False
  | _, _, _, _, .head _ hHd => emptyStep_false hHd
  | _, _, _, _, .tail _ hTl => emptyStepArgs_false hTl
end

theorem emptyStep_normal {Γ : Ctx Sig} (t : Term Sig Γ ()) : IsNormal (Step emptyRules) t :=
  fun _ hStep => emptyStep_false hStep

/-- Negative control 5: `add(a, b)` and `add(b, a)` are convertible with ambient
commutativity, yet not forward-joinable under the orthogonal forward step alone. -/
theorem ambient_law_breaks_forward_join :
    EqClosure commE (addTerm (Γ := []) aTerm bTerm) (addTerm bTerm aTerm) ∧
    EqvGen CombinedStep (addTerm (Γ := []) aTerm bTerm) (addTerm bTerm aTerm) ∧
    ¬ Relation.Join (ReflTransGen (Step emptyRules)) (addTerm (Γ := []) aTerm bTerm) (addTerm bTerm aTerm) ∧
    ¬ PairJoinable (Step emptyRules) (addTerm (Γ := []) aTerm bTerm) (addTerm bTerm aTerm) := by
  let body : ContextualAssignment Sig twoMetas [] := fun i =>
    match i with
    | ⟨0, _⟩ => aTerm
    | ⟨1, _⟩ => bTerm
  have hComm : EqClosure commE (addTerm (Γ := []) aTerm bTerm) (addTerm bTerm aTerm) :=
    EqClosure.ax (E := commE) (0 : Fin 1) body idSub emptySub
  have hNe : (addTerm (Γ := []) aTerm bTerm) ≠ addTerm bTerm aTerm := fun h => by cases h
  exact ⟨hComm,
    .rel _ _ (Or.inr hComm),
    not_join_of_normal_ne (emptyStep_normal _) (emptyStep_normal _) hNe,
    not_pairJoinable_of_normal_ne (emptyStep_normal _) (emptyStep_normal _) hNe⟩

end NegAmbientLaw

/-! ### Negative Control 6: Unconditionality Dropped (Guarded Conditional Rule)

Rules: `c → b` (unconditional) and `f(X) → a` conditioned on `X ≠ b`.
The underlying unconditional rules satisfy full `Orthogonal` (distinct rigid heads
`c ≠ f`, left-linear, fully-extended Miller, no extra RHS vars, `NonOverlapping`),
and `CondStep` is even strongly normalizing (terminating!), yet
`a ← f(c) → f(b)` with normal forms `a ≠ f(b)`. -/
namespace NegConditional

/-- A conditional higher-order rewrite rule attaching a side guard to a `HORule`. -/
structure CondHORule (S : Signature) extends HORule S where
  guard : ∀ {Γ : Ctx S}, ContextualAssignment S metas Γ → Prop

mutual
/-- Contextual one-step reduction for conditional higher-order rewrite rules. -/
inductive CondStep {S : Signature} (R : List (CondHORule S)) :
    {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Prop where
  | root {Γ : Ctx S} {s : S.Srt} (k : Fin R.length) (hs : (R.get k).sort = s)
      (body : ContextualAssignment S (R.get k).metas Γ)
      (hGuard : (R.get k).guard body) :
      CondStep R (hs ▸ instClosed body (R.get k).lhs) (hs ▸ instClosed body (R.get k).rhs)
  | op {Γ : Ctx S} {s : S.Srt} (o : S.Op s) {as as' : Args S (S.arity o) Γ} :
      CondStepArgs R as as' → CondStep R (.op o as) (.op o as')

inductive CondStepArgs {S : Signature} (R : List (CondHORule S)) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args S as Γ → Args S as Γ → Prop where
  | head {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {h h' : Term S (bs ++ Γ) s} (t : Args S as Γ) :
      CondStep R h h' → CondStepArgs R (.cons h t) (.cons h' t)
  | tail {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      (h : Term S (bs ++ Γ) s) {t t' : Args S as Γ} :
      CondStepArgs R t t' → CondStepArgs R (.cons h t) (.cons h t')
end

theorem condStep_inv {S : Signature} {R : List (CondHORule S)} {Γ : Ctx S} {s : S.Srt}
    {t u : Term S Γ s} (h : CondStep R t u) :
    (∃ (k : Fin R.length) (hs : (R.get k).sort = s)
      (body : ContextualAssignment S (R.get k).metas Γ),
      (R.get k).guard body ∧
      t = hs ▸ instClosed body (R.get k).lhs ∧ u = hs ▸ instClosed body (R.get k).rhs) ∨
    (∃ (o : S.Op s) (as as' : Args S (S.arity o) Γ),
      t = .op o as ∧ u = .op o as' ∧ CondStepArgs R as as') := by
  cases h with
  | root k hs body hG => exact Or.inl ⟨k, hs, body, hG, rfl, rfl⟩
  | op o hArgs => exact Or.inr ⟨o, _, _, rfl, rfl, hArgs⟩

theorem condStepArgs_nil_false {S : Signature} {R : List (CondHORule S)} {Γ : Ctx S}
    {b : Args S [] Γ} (h : CondStepArgs R .nil b) : False := nomatch h

inductive Op : Unit → Type where
  | f : Op ()
  | a : Op ()
  | b : Op ()
  | c : Op ()

instance (s : Unit) : DecidableEq (Op s) := fun x y =>
  match s, x, y with
  | (), .f, .f => isTrue rfl
  | (), .a, .a => isTrue rfl
  | (), .b, .b => isTrue rfl
  | (), .c, .c => isTrue rfl
  | (), .f, .a => isFalse (fun h => by cases h)
  | (), .f, .b => isFalse (fun h => by cases h)
  | (), .f, .c => isFalse (fun h => by cases h)
  | (), .a, .f => isFalse (fun h => by cases h)
  | (), .a, .b => isFalse (fun h => by cases h)
  | (), .a, .c => isFalse (fun h => by cases h)
  | (), .b, .f => isFalse (fun h => by cases h)
  | (), .b, .a => isFalse (fun h => by cases h)
  | (), .b, .c => isFalse (fun h => by cases h)
  | (), .c, .f => isFalse (fun h => by cases h)
  | (), .c, .a => isFalse (fun h => by cases h)
  | (), .c, .b => isFalse (fun h => by cases h)

abbrev Sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun {_} o => match o with
    | .f => [([], ())]
    | .a => []
    | .b => []
    | .c => []

abbrev fTerm {Γ : Ctx Sig} (x : Term Sig Γ ()) : Term Sig Γ () :=
  Term.op (S := Sig) Op.f (.cons x .nil)
abbrev aTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.a .nil
abbrev bTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.b .nil
abbrev cTerm {Γ : Ctx Sig} : Term Sig Γ () := Term.op (S := Sig) Op.c .nil

abbrev oneMeta : List (MetaArity Sig) := [([], ())]

/-- Unconditional rule `c → b`. -/
abbrev cr1 : CondHORule Sig where
  metas := []
  sort := ()
  lhs := Term.op (S := withMetas Sig []) (Sum.inl Op.c) .nil
  rhs := Term.op (S := withMetas Sig []) (Sum.inl Op.b) .nil
  guard := fun _ => True

/-- Guarded conditional rule `f(X) → a` provided `X ≠ b`. -/
abbrev cr2 : CondHORule Sig where
  metas := oneMeta
  sort := ()
  lhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.f)
    (.cons (bs := [])
      (Term.op (S := withMetas Sig oneMeta) (Sum.inr (MetaOp.mk (M := oneMeta) (0 : Fin 1))) .nil) .nil)
  rhs := Term.op (S := withMetas Sig oneMeta) (Sum.inl Op.a) .nil
  guard := fun body => body (0 : Fin 1) ≠ bTerm

abbrev condRules : List (CondHORule Sig) := [cr1, cr2]

/-- The underlying unconditional rules satisfy full `Orthogonal`. -/
theorem underlying_orthogonal : Orthogonal (condRules.map CondHORule.toHORule) where
  rigidRoot := fun k => match k with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
    | ⟨_ + 2, h⟩ => by simp at h; omega
  fullyExtendedMiller := fun k => match k with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => ⟨⟨RenEquiv.refl [], fun _ v => nomatch v⟩, trivial⟩
    | ⟨_ + 2, h⟩ => by simp at h; omega
  leftLinear := fun k => match k with
    | ⟨0, _⟩ => fun i => Fin.elim0 i
    | ⟨1, _⟩ => fun i => match i with
        | ⟨0, _⟩ => Nat.le_refl 1
        | ⟨_ + 1, h⟩ => by simp at h
    | ⟨_ + 2, h⟩ => by simp at h; omega
  rhsVarsInLhs := fun k => match k with
    | ⟨0, _⟩ => fun i => Fin.elim0 i
    | ⟨1, _⟩ => fun i hi => match i with
        | ⟨0, _⟩ => Nat.zero_lt_one
        | ⟨_ + 1, h⟩ => by simp at h
    | ⟨_ + 2, h⟩ => by simp at h; omega
  nonOverlapping := nonOverlapping_of_syntacticallyNonOverlapping (by decide)

theorem cr2_instClosed_eq {Γ : Ctx Sig} (body : ContextualAssignment Sig oneMeta Γ) :
    instClosed body cr2.lhs = fTerm (body (0 : Fin 1)) :=
  congrArg fTerm (bind_weakenSub_nil_id (S := Sig) (body (0 : Fin 1)))

mutual
/-- Strict measure for proving termination of `CondStep condRules`: counts `f` and `c`. -/
def redexWeight : {Γ : Ctx Sig} → {s : Unit} → Term Sig Γ s → Nat
  | _, _, .var _ => 0
  | _, _, .op .f args => redexWeightArgs args + 1
  | _, _, .op .c args => redexWeightArgs args + 1
  | _, _, .op .a args => redexWeightArgs args
  | _, _, .op .b args => redexWeightArgs args

def redexWeightArgs : {as : List (List Unit × Unit)} → {Γ : Ctx Sig} → Args Sig as Γ → Nat
  | _, _, .nil => 0
  | _, _, .cons hd tl => redexWeight hd + redexWeightArgs tl
end

mutual
theorem condStep_decreases_weight :
    ∀ {Γ : Ctx Sig} {s : Unit} {t u : Term Sig Γ s},
      CondStep condRules t u → redexWeight u < redexWeight t
  | _, _, _, _, .root k hs body _ => by
      cases hs
      match k with
      | ⟨0, _⟩ =>
          simp [instClosed, ContextualAssignment.instantiate,
            ContextualAssignment.instantiateArgs, redexWeight, redexWeightArgs]
      | ⟨1, _⟩ =>
          simp [instClosed, ContextualAssignment.instantiate,
            ContextualAssignment.instantiateArgs, redexWeight, redexWeightArgs]
      | ⟨_ + 2, h⟩ => simp at h; omega
  | _, _, _, _, .op o hArgs => by
      have hDec := condStepArgs_decreases_weight hArgs
      cases o <;> simp only [redexWeight] <;> omega

theorem condStepArgs_decreases_weight :
    ∀ {as : List (List Unit × Unit)} {Γ : Ctx Sig} {a b : Args Sig as Γ},
      CondStepArgs condRules a b → redexWeightArgs b < redexWeightArgs a
  | _, _, _, _, .head _ hHd => by
      have := condStep_decreases_weight hHd
      simp only [redexWeightArgs]; omega
  | _, _, _, _, .tail _ hTl => by
      have := condStepArgs_decreases_weight hTl
      simp only [redexWeightArgs]; omega
end

/-- `CondStep condRules` is even terminating (strongly normalizing). -/
theorem condStep_terminating {Γ : Ctx Sig} (t : Term Sig Γ ()) :
    Acc (fun target source => CondStep condRules source target) t := by
  have hAux : ∀ (n : Nat) (x : Term Sig Γ ()), redexWeight x ≤ n →
      Acc (fun target source => CondStep condRules source target) x := by
    intro n
    induction n with
    | zero =>
        intro x hx
        refine Acc.intro x ?_
        intro y hy
        have hLt := condStep_decreases_weight hy
        omega
    | succ n ih =>
        intro x hx
        refine Acc.intro x ?_
        intro y hy
        have hLt := condStep_decreases_weight hy
        exact ih y (by omega)
  exact hAux (redexWeight t) t (Nat.le_refl _)

theorem aTerm_normal : IsNormal (CondStep condRules) (aTerm (Γ := [])) := by
  intro u hStep
  rcases condStep_inv hStep with ⟨k, hs, _, _, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨_ + 2, h⟩ => simp at h; omega
  · cases hEq; exact condStepArgs_nil_false hArgs

theorem fbTerm_normal : IsNormal (CondStep condRules) (fTerm (bTerm (Γ := []))) := by
  intro u hStep
  rcases condStep_inv hStep with ⟨k, hs, body, hGuard, hEq, _⟩ | ⟨o, as, as', hEq, _, hArgs⟩
  · cases hs
    match k with
    | ⟨0, _⟩ =>
        simp [instClosed, ContextualAssignment.instantiate] at hEq
    | ⟨1, _⟩ =>
        change fTerm (bTerm (Γ := [])) = instClosed body cr2.lhs at hEq
        rw [cr2_instClosed_eq] at hEq
        injection hEq with _ _ _ h1
        injection h1 with _ _ _ _ h2 _
        exact hGuard h2.symm
    | ⟨_ + 2, h⟩ => simp at h; omega
  · cases hEq
    cases hArgs with
    | head _ hB =>
        rcases condStep_inv hB with ⟨k, hs, _, _, hEqB, _⟩ | ⟨o', as₁, as₂, hEqB, _, hSub⟩
        · cases hs
          match k with
          | ⟨0, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEqB
          | ⟨1, _⟩ => simp [instClosed, ContextualAssignment.instantiate] at hEqB
          | ⟨_ + 2, h⟩ => simp at h; omega
        · cases hEqB; exact condStepArgs_nil_false hSub
    | tail _ hTail => exact condStepArgs_nil_false hTail

/-- Negative control 6: dropping unconditionality breaks confluence even when the
underlying rules satisfy full `Orthogonal` AND the conditional system is terminating. -/
theorem cond_non_confluent :
    EqvGen (CondStep condRules) (aTerm (Γ := [])) (fTerm bTerm) ∧
    ¬ Relation.Join (ReflTransGen (CondStep condRules)) (aTerm (Γ := [])) (fTerm bTerm) ∧
    ¬ PairJoinable (CondStep condRules) (aTerm (Γ := [])) (fTerm bTerm) := by
  let bodyC : ContextualAssignment Sig oneMeta [] := fun i => match i with | ⟨0, _⟩ => cTerm
  have hGuardC : cr2.guard bodyC := fun h => by cases h
  have hToA : CondStep condRules (fTerm (cTerm (Γ := []))) aTerm := by
    have h := CondStep.root (R := condRules) (Γ := []) (1 : Fin 2) rfl bodyC hGuardC
    change CondStep condRules (instClosed bodyC cr2.lhs) (aTerm (Γ := [])) at h
    rw [cr2_instClosed_eq] at h
    exact h
  have hCtoB : CondStep condRules (cTerm (Γ := [])) bTerm :=
    CondStep.root (R := condRules) (Γ := []) (0 : Fin 2) rfl (fun i => Fin.elim0 i) trivial
  have hToFB : CondStep condRules (fTerm (cTerm (Γ := []))) (fTerm bTerm) :=
    CondStep.op (S := Sig) Op.f (.head .nil hCtoB)
  have hEqv : EqvGen (CondStep condRules) (aTerm (Γ := [])) (fTerm bTerm) :=
    .trans _ (fTerm cTerm) _ (.symm _ _ (.rel _ _ hToA)) (.rel _ _ hToFB)
  have hNe : (aTerm (Γ := [])) ≠ fTerm bTerm := fun h => by cases h
  exact ⟨hEqv,
    not_join_of_normal_ne aTerm_normal fbTerm_normal hNe,
    not_pairJoinable_of_normal_ne aTerm_normal fbTerm_normal hNe⟩

end NegConditional

end NegativeControls

end Mettapedia.OSLF.Syntax.OrthogonalHOConfluence
