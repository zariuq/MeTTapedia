module

public import Mettapedia.CategoryTheory.IndLaxRelComparisons
public import Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence
public import Mettapedia.GSLT.Compilation.Correctness.CollectionPacking
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Receiving evidence across filtered presentations

Instances of the action of an ind-morphism on related evidence. The action on
compiled firings of shared stages is in `ReceivingFirings`. That file also
declares `compiled_act_iff` into this namespace, `ReceivingEvidence.Ind`, so the
namespace spans two files.

* Proof words of a bag move along value maps by every label-preserving
  bijection of positions. Every presentation is cocartesian, by `Image.factor`,
  and the action composes exactly when the legs of the first ind-morphism
  permute the labels (`bag_act_comp_iff`). Two legs that agree only after
  collapsing both members represent one ind-morphism. At the first stage their
  receiving words are disjoint, while their eventual images coincide. The
  ind-morphism relates the selection of one member to both selections of the
  collapsed bag, and the components forget which one was made
  (`components_forget_on_bags`).
* Packing the two arguments of `P(B, A)` into a bag gives four words that prove
  the same endpoint. The receiving word that retains the argument partition is
  unique.
* The conflicting premise choices of `CollectionMatchDescent` give a composite
  of ind-morphisms between single stages that relates a pair no intermediate
  class connects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (LaxRelFunctor IndDiagram)
open Mettapedia.CategoryTheory.LaxRelFunctor (graph graphPresentation)
open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Act)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

/-! ## Proof words of a bag -/

section Bags

open CollectionSelections CollectionSelections.Placement CollectionSelections.Placement.Bag

/-- Values for the positions of a fixed bag. -/
structure Labels (p : Pool) where
  Value : Type
  label : ℕ → Value

instance (p : Pool) : Category (Labels p) where
  Hom S T := S.Value → T.Value
  id _ := fun v => v
  comp f g := fun v => g (f v)

/-- A proof word with the fields and closure it is read against. -/
structure Readable (p : Pool) where
  closed : Bool
  fields : List Field
  word : Word
  reads : ∃ as, (align .hashBag closed fields p).finish word = some as

/-- **Possible images of proof words.** A word is related to the words obtained from it along a
label-preserving bijection of positions. -/
def bagWords (p : Pool) : LaxRelFunctor.{0} (Labels p) where
  obj _ := Readable p
  rel {S T} f x y := x.closed = y.closed ∧ x.fields = y.fields ∧
    Image p p S.label T.label f x.closed x.fields x.word y.word
  rel_id S x := by
    obtain ⟨as, h⟩ := x.reads
    exact ⟨rfl, rfl, id, ⟨Set.bijOn_id _, fun _ _ => rfl⟩, translate_identity h⟩
  rel_comp := by
    intro S T U f g x y z l r
    obtain ⟨c₁, f₁, i₁⟩ := l
    obtain ⟨c₂, f₂, i₂⟩ := r
    rw [← c₁, ← f₁] at i₂
    exact ⟨c₁.trans c₂, f₁.trans f₂, i₁.comp i₂⟩

/-- A first leg with a label-preserving bijection composes exactly. -/
theorem bagWords_exact_of_lift {p : Pool} {S T U : Labels p} (f : S ⟶ T) (g : T ⟶ U)
    (lift : ∃ i, Lift p p S.label T.label f i) : (bagWords p).Exact f g := by
  obtain ⟨i, l⟩ := lift
  rintro x z ⟨c, fs, h⟩
  obtain ⟨es, first, second⟩ := (compose_iff l).mp h
  obtain ⟨-, ⟨bs, hb⟩⟩ := first.read
  exact ⟨⟨x.closed, x.fields, es, ⟨bs, hb⟩⟩, ⟨rfl, rfl, first⟩, ⟨c, fs, second⟩⟩

/-- **Every presentation of bag words is cocartesian.** Each transition moves a word along some
label-preserving bijection of positions, and every image along a later composite is an image of
the moved word. This is `Image.factor`. -/
theorem bagWords_cocartesian {p : Pool} {X : IndDiagram (Labels p)}
    (P : (bagWords p).Presentation X) : P.Cocartesian := by
  intro i j u x e b z h
  obtain ⟨hc, hf, m, l, ht⟩ := P.rel_step u x
  obtain ⟨c, fs, img⟩ := h
  obtain ⟨es, moved, rest⟩ := Image.factor (f := X.F.map u) (g := b) img l
  rw [ht] at moved
  obtain rfl := Option.some.inj moved
  refine ⟨hc.symm.trans c, hf.symm.trans fs, ?_⟩
  rw [← hc, ← hf]
  exact rest

/-- **Composition of the action on bag words from label-preserving lifts.** If every leg of the
first ind-morphism permutes the labels of the bag, as `lift_iff` decides, the action composes
exactly. The hypothesis is on the legs alone, not on the composite. -/
theorem bag_act_comp_iff {p : Pool} {X Y Z : IndDiagram (Labels p)}
    (P : (bagWords p).Presentation X) (Q : (bagWords p).Presentation Y)
    (S : (bagWords p).Presentation Z) {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    (lifts : ∀ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j),
      Mettapedia.CategoryTheory.IndDiagram.Represents f i j a →
        ((positions p).map (a ∘ (X.F.obj i).label)).Perm ((positions p).map (Y.F.obj j).label))
    (x : P.Evidence) (r : S.Evidence) :
    Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act P S (f ≫ g) x r ↔
      ∃ q, Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act P Q f x q ∧
        Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act Q S g q r :=
  P.act_comp_iff Q S (bagWords_cocartesian P) (bagWords_cocartesian Q)
    (fun i j _ a b ha _ => bagWords_exact_of_lift a b (lift_iff.mpr (lifts i j a ha))) x r

/-- **Several uses of one bag need one common lift.** For the three uses of `three_uses`, each
pair has a common label-preserving bijection of positions under which both uses replay, while the
three together have none. The relation on several uses of one carrier is therefore not the
conjunction of the relations on pairs of uses, let alone on single uses. -/
theorem joint_not_pairwise :
    let same := fun _ : ℕ => (0 : ℕ)
    let common := fun uses : List Use => ∃ i, Lift (Finset.range 4) (Finset.range 4) same same id i ∧
      ∀ u ∈ uses, u.follows (Finset.range 4) i
    let a : Use := ⟨false, [.group], [0, 0, 1, 1], [0, 0, 1, 1]⟩
    let b : Use := ⟨false, [.group], [0, 1, 0, 1], [0, 1, 0, 1]⟩
    let c : Use := ⟨false, [.group], [0, 1, 1, 0], [1, 0, 0, 1]⟩
    common [a, b] ∧ common [b, c] ∧ common [a, c] ∧ ¬ common [a, b, c] := by
  intro same common a b c
  obtain ⟨h₁, h₂, h₃, h₄⟩ := three_uses
  exact ⟨(joint_iff _).mp h₁, (joint_iff _).mp h₂, (joint_iff _).mp h₃,
    fun h => h₄ ((joint_iff _).mpr h)⟩

/-- **A set identifies two choices.** Placing two distinct members of a set at one position sends
the two different assignments of the members to the two fields to one receiving word, which
then reads both fields at the common member. Through this placement the receiving relation on
words is not injective. This is `Packing.shared_image` on the actual `.hashSet` placement. -/
theorem set_join_identifies :
    let fs := [Field.group, .group]
    let p : Pool := {0, 1}
    let join : Placement := ⟨fun _ => 0, ∅⟩
    ([1, 0, 1] : Word) ≠ [0, 1, 1] ∧
      join.translate .hashSet true fs p [1, 0, 1] = join.translate .hashSet true fs p [0, 1, 1] ∧
      Packing.receives .hashSet fs {0} [2, 1] = some [{0}, {0}] := by
  intro fs p join
  obtain ⟨-, -, -, first, second, read⟩ := Packing.shared_image
  exact ⟨by decide, first.trans second.symm, read⟩

namespace BagExamples

/-- The two positions. -/
abbrev two : Pool := {0, 1}

theorem positions_two : positions two = [0, 1] := by simp [positions, Finset.sort_insert]

/-- Distinct members: position `0` holds `A`, position `1` holds `B`. -/
abbrev named : Labels two := ⟨Bool, fun k => decide (k = 1)⟩

/-- Two equal members. -/
abbrev equal : Labels two := ⟨Unit, fun _ => ()⟩

/-- Keep the labels. -/
def keep : named ⟶ named := fun v => v

/-- Exchange the labels `A` and `B`. -/
def exchange : named ⟶ named := Bool.not

/-- Send both members to one value. -/
def collapse : named ⟶ equal := fun _ => ()

/-- Select the member at position `0`. -/
def selectFirst : Readable two := ⟨false, [.member], [0], ⟨_, pair_reads.1⟩⟩

/-- Select the member at position `1`. -/
def selectSecond : Readable two := ⟨false, [.member], [1], ⟨_, pair_reads.2⟩⟩

theorem keep_first : (bagWords two).rel keep selectFirst selectFirst :=
  ⟨rfl, rfl, (image_iff pair_reads.1 pair_reads.1).mpr (.refl _)⟩

theorem exchange_second : (bagWords two).rel exchange selectFirst selectSecond := by
  refine ⟨rfl, rfl, (image_iff pair_reads.1 pair_reads.2).mpr ?_⟩
  simp [observations, positions_two, column, exchange]
  decide +kernel

theorem collapse_first : (bagWords two).rel collapse selectFirst selectFirst := by
  refine ⟨rfl, rfl, (image_iff pair_reads.1 pair_reads.1).mpr ?_⟩
  simp [observations, positions_two, column, collapse]

theorem collapse_second : (bagWords two).rel collapse selectFirst selectSecond := by
  refine ⟨rfl, rfl, (image_iff pair_reads.1 pair_reads.2).mpr ?_⟩
  simp [observations, positions_two, column, collapse]
  decide +kernel

/-- **Disjoint images at the first stage.** No word is an image of the first selection along
both `keep` and `exchange`. -/
theorem keep_exchange_disjoint (z : Readable two) :
    ¬ ((bagWords two).rel keep selectFirst z ∧ (bagWords two).rel exchange selectFirst z) := by
  rintro ⟨⟨c, fs, hk⟩, ⟨-, -, he⟩⟩
  obtain ⟨bs, hbs⟩ := z.reads
  rw [← c, ← fs] at hbs
  change (align .hashBag false [.member] two).finish z.word = some bs at hbs
  change Image two two named.label named.label keep false [.member] [0] z.word at hk
  change Image two two named.label named.label exchange false [.member] [0] z.word at he
  rw [image_iff pair_reads.1 hbs] at hk he
  have mk := hk.mem_iff (a := (false, column bs 0))
  have me := he.mem_iff (a := (false, column bs 0))
  simp [observations, positions_two, keep, exchange] at mk me
  rw [mk] at me
  simp [column] at me

theorem selectFirst_ne_selectSecond : selectFirst ≠ selectSecond := by
  intro h
  have := congrArg Readable.word h
  simp [selectFirst, selectSecond] at this

/-- **The identity value map exchanges equal copies.** For two equal members, the identity
relates the selection of either copy to the selection of the other. -/
theorem identity_exchanges_copies :
    (bagWords two).rel (𝟙 equal) selectFirst selectSecond ∧ selectFirst ≠ selectSecond := by
  refine ⟨⟨rfl, rfl, (image_iff pair_reads.1 pair_reads.2).mpr ?_⟩, selectFirst_ne_selectSecond⟩
  simp [observations, positions_two, column]
  decide +kernel

/-! ### Two legs equalized only by a later stage -/

/-- One stage with two distinct members. -/
abbrev source : IndDiagram (Labels two) where
  I := Fin 1
  F := ComposableArrows.mk₀ named

/-- Two stages: the distinct members, then their collapse. -/
abbrev target : IndDiagram (Labels two) where
  I := Fin 2
  F := ComposableArrows.mk₁ collapse

theorem target_labels {i j : Fin 2} (u : i ⟶ j) (a : ℕ) :
    (target.F.obj j).label a = (target.F.map u) ((target.F.obj i).label a) := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd (leOfHom u) (by decide)
  · rfl

/-- Words stay unchanged along the transitions of the source. -/
def sourceWords : (bagWords two).Presentation source where
  step _ x := x
  step_id _ _ := rfl
  step_comp _ _ _ := rfl
  rel_step _ x := (bagWords two).rel_id named x

/-- Words stay unchanged along the transitions of the target: the identity of positions preserves
labels. -/
def targetWords : (bagWords two).Presentation target where
  step _ x := x
  step_id _ _ := rfl
  step_comp _ _ _ := rfl
  rel_step u x := by
    obtain ⟨as, h⟩ := x.reads
    exact ⟨rfl, rfl, id, ⟨Set.bijOn_id _, fun a _ => target_labels u a⟩, translate_identity h⟩

theorem sourceWords_cocartesian : sourceWords.Cocartesian := by
  intro i j u x e b z h
  exact h

theorem targetWords_cocartesian : targetWords.Cocartesian :=
  bagWords_cocartesian targetWords

/-- The ind-morphism represented by `keep`. -/
def viaKeep : IndDiagram.Family source target where
  stage _ := 0
  leg _ := keep
  commutes _ := ⟨0, 𝟙 _, 𝟙 _, rfl⟩

/-- The ind-morphism represented by `exchange`. -/
def viaExchange : IndDiagram.Family source target where
  stage _ := 0
  leg _ := exchange
  commutes _ := ⟨0, 𝟙 _, 𝟙 _, rfl⟩

/-- **Parallel legs equalized only at a later stage.** `keep` and `exchange` differ at the
first target stage and agree after the collapse, so they represent one ind-morphism. -/
theorem viaKeep_eq_viaExchange : viaKeep.hom = viaExchange.hom :=
  (IndDiagram.Family.hom_eq _ _).mpr fun _ =>
    ⟨1, homOfLE (show (0 : Fin 2) ≤ 1 by decide), homOfLE (show (0 : Fin 2) ≤ 1 by decide), rfl⟩

/-- The step from the first to the second target stage. -/
def collapseStep : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- **The relation is independent of the leg; a chosen image is not.** Along `keep` the first
selection is received as itself, along `exchange` as the second selection, and no word is
received along both. The two classes stay distinct after the collapse. The ind-morphism relates
the first selection to both classes. -/
theorem triangle :
    (bagWords two).rel keep selectFirst selectFirst ∧
    (bagWords two).rel exchange selectFirst selectSecond ∧
    (∀ z, ¬ ((bagWords two).rel keep selectFirst z ∧ (bagWords two).rel exchange selectFirst z)) ∧
    targetWords.ι 1 selectFirst ≠ targetWords.ι 1 selectSecond ∧
    Act sourceWords targetWords viaKeep.hom (sourceWords.ι 0 selectFirst)
      (targetWords.ι 1 selectFirst) ∧
    Act sourceWords targetWords viaKeep.hom (sourceWords.ι 0 selectFirst)
      (targetWords.ι 1 selectSecond) := by
  refine ⟨keep_first, exchange_second, keep_exchange_disjoint, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨_, _, _, e⟩ := (targetWords.ι_eq_iff selectFirst selectSecond).mp h
    exact selectFirst_ne_selectSecond e
  · exact ⟨0, 1, keep ≫ target.F.map collapseStep, selectFirst, selectFirst,
      LaxRelFunctor.represents_transition (viaKeep.rep 0) collapseStep, rfl, rfl, collapse_first⟩
  · exact ⟨0, 1, keep ≫ target.F.map collapseStep, selectFirst, selectSecond,
      LaxRelFunctor.represents_transition (viaKeep.rep 0) collapseStep, rfl, rfl, collapse_second⟩

/-- The eventual images of the first selection along `keep` and along `exchange` coincide. -/
theorem triangle_along (q : targetWords.Evidence) :
    targetWords.Along (X := source) (i := 0) (j := 0) keep selectFirst q ↔
      targetWords.Along (X := source) (i := 0) (j := 0) exchange selectFirst q := by
  have ha : Represents viaKeep.hom 0 0 keep := viaKeep.rep 0
  have hb : Represents viaKeep.hom 0 0 exchange := by
    rw [viaKeep_eq_viaExchange]
    exact viaExchange.rep 0
  exact LaxRelFunctor.Presentation.along_iff_of_represents ha hb selectFirst q

/-- **No function on classes.** The ind-morphism relates the first selection to two distinct
classes, so its action is not the graph of a function. -/
theorem triangle_not_functional :
    ¬ ∀ p, ∃! q, Act sourceWords targetWords viaKeep.hom p q := by
  intro h
  obtain ⟨-, -, -, ne, first, second⟩ := triangle
  obtain ⟨q, -, uniq⟩ := h (sourceWords.ι 0 selectFirst)
  exact ne ((uniq _ first).trans (uniq _ second).symm)

/-- **The components forget which copy was selected.** In the collapsed bag, the presentation
keeps the two selections apart while the presentation-free components identify them. -/
theorem components_forget_on_bags :
    targetWords.ι 1 selectFirst ≠ targetWords.ι 1 selectSecond ∧
      targetWords.toComponents (targetWords.ι 1 selectFirst) =
        targetWords.toComponents (targetWords.ι 1 selectSecond) :=
  targetWords.components_forget 1 identity_exchanges_copies.1 triangle.2.2.2.1

end BagExamples

end Bags

/-! ## Bare proofs against receiving evidence -/

section Packing

open CollectionSelections

/-- The receiving word of a closed application is determined by the partition it reads. -/
theorem receives_word_unique {k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType} {fs : List Field}
    {p : Pool} {ds es : Word} {parts : List Pool}
    (h : Packing.receives k fs p ds = some parts) (g : Packing.receives k fs p es = some parts) :
    ds = es := by
  obtain ⟨as, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨bs, hb, same⟩ := Option.map_eq_some_iff.mp g
  obtain ⟨va, pa⟩ := positions_iff.mp ha
  obtain ⟨vb, pb⟩ := positions_iff.mp hb
  obtain ⟨rfl, -⟩ := Packing.closed_unique va vb same.symm
  rw [pa, pb]

/-- **Bare proofs mislead; receiving evidence does not.** Packing the two arguments of `P(B, A)`
into a bag admits four words, each a proof of the same packed endpoint reading a different
partition of the two members. Retaining the source assignment, one member for each argument in
order, admits exactly one word. -/
theorem bare_versus_carried :
    let read := Packing.receives .hashBag [Field.group, .group] {0, 1}
    read [1, 0, 1] = some [{0}, {1}] ∧ read [0, 1, 1] = some [{1}, {0}] ∧
    read [0, 0, 1, 1] = some [∅, {0, 1}] ∧ read [1, 1] = some [{0, 1}, ∅] ∧
    ∀ ds, read ds = some [{0}, {1}] → ds = [1, 0, 1] := by
  obtain ⟨-, first, second, third, fourth, -⟩ := Packing.two_copies
  exact ⟨first, second, third, fourth, fun ds h => receives_word_unique h first⟩

end Packing

/-! ## Conflicting premise choices between single stages -/

section Conflict

open CollectionSelections.Descent Examples

namespace ConflictExamples

/-- A single stage. -/
abbrev single (S : MatchShape) : IndDiagram MatchShape where
  I := Fin 1
  F := ComposableArrows.mk₀ S

theorem single_map {S : MatchShape} {i j : Fin 1} (u : i ⟶ j) : (single S).F.map u = 𝟙 S := rfl

def still (S : MatchShape) : matchRel.Presentation (single S) where
  step _ x := x
  step_id _ _ := rfl
  step_comp _ _ _ := rfl
  rel_step _ x := matchRel.rel_id S x

theorem rel_of_id_comp {S e : MatchShape} (b : S ⟶ e) (x : matchRel.obj S) (z : matchRel.obj e)
    (h : matchRel.rel (𝟙 S ≫ b) x z) : matchRel.rel b x z := by
  rwa [Category.id_comp] at h

theorem still_cocartesian (S : MatchShape) : (still S).Cocartesian := by
  intro i j u x e b z h
  exact rel_of_id_comp (S := S) b x z h

theorem still_ι_injective (S : MatchShape) {x y : matchRel.obj S}
    (h : (still S).ι 0 x = (still S).ι 0 y) : x = y := by
  obtain ⟨_, _, _, e⟩ := ((still S).ι_eq_iff x y).mp h
  exact e

/-- The ind-morphism between single stages given by one interpretation. -/
def constant {S T : MatchShape} (a : S ⟶ T) : IndDiagram.Family (single S) (single T) where
  stage _ := 0
  leg _ := a
  commutes u := ⟨0, 𝟙 _, 𝟙 _, by
    change (𝟙 S ≫ a) ≫ 𝟙 T = a ≫ 𝟙 T
    rw [Category.id_comp]⟩

/-- Three positions with letter premises. -/
abbrev threeShape : MatchShape := ⟨Fin 3, Fin 3, Fin 3⟩

/-- One position with a word premise. -/
abbrev wordShape : MatchShape := ⟨Fin 1, Fin 1, CollectionSelections.Word⟩

/-- **A strictly lax composite of ind-morphisms.** The composite relates the source match to the
target match, while no intermediate class passes the three conflicting premises. -/
theorem conflict_strictly_lax :
    Act (still threeShape) (still wordShape)
      ((constant identifyThree).hom ≫ (constant acceptLetter).hom)
      ((still threeShape).ι 0 Intermediate.source) ((still wordShape).ι 0 Intermediate.target) ∧
    ¬ ∃ q, Act (still threeShape) (still wordShape) (constant identifyThree).hom
        ((still threeShape).ι 0 Intermediate.source) q ∧
      Act (still wordShape) (still wordShape) (constant acceptLetter).hom q
        ((still wordShape).ι 0 Intermediate.target) := by
  refine ⟨⟨0, 0, identifyThree ≫ acceptLetter, Intermediate.source, Intermediate.target,
    ((constant identifyThree).rep 0).comp ((constant acceptLetter).rep 0), rfl, rfl,
    conflicting_choices.1⟩, ?_⟩
  rintro ⟨q, hf, hg⟩
  obtain ⟨l, u, y, hy, rfl⟩ := (LaxRelFunctor.Presentation.act_iff (still threeShape)
    (still wordShape) (still_cocartesian _) ((constant identifyThree).rep 0) _ q).mp hf
  have l0 : l = 0 := Subsingleton.elim _ _
  subst l0
  obtain ⟨l', u', z, hz, hq⟩ := (LaxRelFunctor.Presentation.act_iff (still wordShape)
    (still wordShape) (still_cocartesian _) ((constant acceptLetter).rep 0) y _).mp hg
  have l0' : l' = 0 := Subsingleton.elim _ _
  subst l0'
  obtain rfl := still_ι_injective _ hq
  change matchRel.rel (identifyThree ≫ 𝟙 wordShape) Intermediate.source y at hy
  change matchRel.rel (acceptLetter ≫ 𝟙 wordShape) y Intermediate.target at hz
  rw [Category.comp_id] at hy hz
  exact conflicting_choices.2 ⟨y, hy, hz⟩

end ConflictExamples

end Conflict

end Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind
