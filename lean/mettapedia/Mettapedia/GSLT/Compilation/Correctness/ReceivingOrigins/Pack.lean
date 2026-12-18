module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Stages

/-!
# The packing step

A source application binds the fields of its rule's collection pattern to source arguments
(`Occurrence`). Packing receives it in a bag: the members are the contributions of the arguments,
the pool is sorted by key, and the receiving word is `Occurrence.word`.

* `pack_carries`: **the emitted word carries the source application**, for every bag reception
  and every list of fields in which each member field contributes one position. The members each
  field receives are the contributions of its argument (`fieldMembers`).
* `fromSource`: **the route of `Renamed` from its source stage.** Stage `0` holds source
  applications, stage `1` (`BagEntry`) their packed derivations, stages `2, 3, …` (`Renamed`)
  the derivations moved along the renaming. The packing step is an arrow of the functor, and the
  graph presents the route's ind-object (`from_source_act_comp_iff`, `from_source_finite_support`).
  `Observe` on `Expose(Pair(B,A))` receives `[0,1,1]` at `BagEntry` and `[1,0,1]` at `Renamed`
  (`observe_from_source`).
* `pack_then_identify`: **the obstruction beyond renamings.** Packing `Pair(B,A)` and then
  identifying `A` and `B` gives the word `[0,1,1]`; packing the identified application
  `Pair(K,K)` gives `[1,0,1]`. Both derivations carry the same members, and they differ
  (`emitted_not_functorial`, an inequality of the two derivations). A functor of emitted choices
  through `pack`, the identification and their composite would have to send the composite to
  both. Along identifications the action is the relation of all carrying words (`Routes`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Pack

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing (partition)
open Mettapedia.GSLT.Compilation.Correctness.ReceivingWords (CarriesWord)

/-! ## The packed step carries the source application -/

/-- The values at the receiving ranks of a set of occurrences are their values. -/
theorem values_at_ranks {α : Type} (key : ℕ → List ℕ) (n : ℕ) (g : ℕ → α) (s : Pool)
    (sub : s ⊆ Finset.range n) :
    (s.image (bagOrder key n).idxOf).val.map (fun r => g ((bagOrder key n).getD r 0)) =
      s.val.map g := by
  have mem (k : ℕ) (hk : k ∈ s) : k ∈ bagOrder key n := by
    rw [(bagOrder_perm key n).mem_iff, List.mem_range]
    exact Finset.mem_range.mp (sub hk)
  rw [Finset.image_val_of_injOn (fun a ha b hb e => ranks_injOn _ (mem a ha) (mem b hb) e),
    Multiset.map_map]
  exact Multiset.map_congr rfl fun k hk => congrArg g (at_rank (mem k hk))

variable (T : Table) (o : Occurrence)

/-- The contributions of field `i`, as source-order occurrences. -/
def fieldPart (i : ℕ) : Pool :=
  (Finset.range (o.sizes T).sum).filter fun k => fieldOf (o.sizes T) k = i

/-- **The members each field receives**: the contributions of its argument. -/
def fieldMembers : List (Multiset Pattern) :=
  (List.range (o.sizes T).length).map fun i =>
    (fieldPart T o i).val.map fun k => (o.members T).getD k absent

/-- The groups of the receiving pool read by the fields. -/
def groups : List Pool :=
  partition (placement .hashBag (o.key T) (o.sizes T).sum) (Finset.range (o.sizes T).sum)
    (fieldOf (o.sizes T)) (List.range (o.sizes T).length)

/-- Every member field of the occurrence receives one position. -/
def MemberFits : Prop :=
  List.Forall₂ (fun f (g : Pool) => f = .member → g.card = 1) o.fields (groups T o)

/-- Without member fields only the number of fields matters. -/
theorem memberFits_of_groups (none : ∀ f ∈ o.fields, f ≠ .member)
    (len : o.fields.length = (o.sizes T).length) : MemberFits T o := by
  refine List.forall₂_iff_zip.mpr ⟨?_, fun {f g} hz h => absurd h (none f (List.of_mem_zip hz).1)⟩
  rw [groups, partition, List.length_map, List.length_range, len]

/-- **The packed derivation step** of a source application: its fields, the members each field
receives, and the emitted word. -/
def packTree : Derivations.Tree Pattern := .step o.fields (fieldMembers T o) (o.word T) [] []

/-- **The emitted word reads the groups of the fields** on the receiving pool. -/
theorem pack_reads (bag : o.reception.kind = .hashBag) (fits : MemberFits T o) :
    Packing.receives .hashBag o.fields (Finset.range (o.sizes T).sum) (o.word T) =
      some (groups T o) := by
  have wordEq : o.word T = word .hashBag (o.key T) (o.sizes T) o.fields := by
    unfold Occurrence.word
    rw [bag]
  have read := (carries_iff_word .hashBag (o.key T) (o.sizes T) o.fields (o.word T)).mpr
    ⟨fits, wordEq⟩
  unfold CarriesWord at read
  rw [over_range] at read
  have pool : (placement .hashBag (o.key T) (o.sizes T).sum).pool
      (Finset.range (o.sizes T).sum) = Finset.range (o.sizes T).sum := by
    change (Finset.range _).image (bagOrder (o.key T) _).idxOf ∪ ∅ = _
    rw [Finset.union_empty, ranks_image]
  rw [pool] at read
  exact read

/-- **The emitted word carries the source application.** -/
theorem pack_carries (bag : o.reception.kind = .hashBag) (fits : MemberFits T o) :
    Derivations.carries .hashBag (Stages.atPosition T o) (Finset.range (o.sizes T).sum)
      (packTree T o) = true := by
  have read := pack_reads T o bag fits
  unfold groups at read
  have members : (partition (placement .hashBag (o.key T) (o.sizes T).sum)
      (Finset.range (o.sizes T).sum) (fieldOf (o.sizes T))
      (List.range (o.sizes T).length)).map (fun g => g.val.map (Stages.atPosition T o)) =
        fieldMembers T o := by
    unfold partition fieldMembers
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    exact values_at_ranks (o.key T) (o.sizes T).sum (fun k => (o.members T).getD k absent)
      (fieldPart T o i) (Finset.filter_subset _ _)
  simp only [packTree, Derivations.carries, read, members, decide_true, Bool.true_and]
  rfl

/-! ## The route of `Renamed` from its source stage -/

/-- **A source application at the bag stage of `T`**: a rule application binding its fields to
source arguments, each member field receiving one position. -/
structure Source (T : Table) where
  occurrence : Occurrence
  bag : occurrence.reception.kind = .hashBag
  fits : MemberFits T occurrence

/-- **The packing step**: the packed derivation of a source application, which carries it. -/
def pack {T : Table} (s : Source T) : Stages.Evidence where
  depth := s.occurrence.depth
  size := (s.occurrence.sizes T).sum
  val := Stages.atPosition T s.occurrence
  tree := packTree T s.occurrence
  carried := pack_carries T s.occurrence s.bag s.fits

/-- The evidence at each stage: source applications at stage `0`, carrying derivations from
`BagEntry` (stage `1`) on. -/
def StageEvidence : ℕ → Type
  | 0 => Source Stages.bagEntry
  | _ + 1 => Stages.Evidence

/-- Between bag stages `i + 1 ≤ j + 1`: the stage map `σ` from `BagEntry` to the later stages,
the identity otherwise. -/
def later (σ : Pattern → Pattern) (i j : ℕ) (x : Stages.Evidence) : Stages.Evidence :=
  if i = 0 ∧ 0 < j then Stages.afterStage σ x else x

theorem later_comp (σ : Pattern → Pattern) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : Stages.Evidence) : later σ j k (later σ i j x) = later σ i k x := by
  unfold later
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst hi
      subst hj
      simp
    · have pos : 0 < j := Nat.pos_of_ne_zero hj
      simp [hi, hj, pos, show 0 < k by omega]
  · simp [hi, show j ≠ 0 by omega]

theorem later_id (σ : Pattern → Pattern) (i : ℕ) (x : Stages.Evidence) : later σ i i x = x := by
  unfold later
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

/-- The map from stage `i` to stage `j ≥ i`. -/
def forward (σ : Pattern → Pattern) : (i j : ℕ) → i ≤ j → StageEvidence i → StageEvidence j
  | 0, 0, _ => id
  | 0, j + 1, _ => fun s => later σ 0 j (pack s)
  | i + 1, j + 1, _ => later σ i j
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)

/-- **The route of `Renamed` from its source stage**, as a functor on the chain of its stages. -/
def fromSource (σ : Pattern → Pattern) : ℕ ⥤ Type where
  obj := StageEvidence
  map {i j} f := TypeCat.ofHom (forward σ i j (leOfHom f))
  map_id i := by
    ext x
    cases i with
    | zero => rfl
    | succ i => exact later_id σ i x
  map_comp {i j k} f g := by
    have hij := leOfHom f
    have hjk := leOfHom g
    ext x
    change forward σ i k (hij.trans hjk) x = forward σ j k hjk (forward σ i j hij x)
    cases i with
    | zero =>
      cases j with
      | zero =>
        cases k with
        | zero => rfl
        | succ k => rfl
      | succ j =>
        cases k with
        | zero => omega
        | succ k => exact (later_comp σ (Nat.zero_le j) (by omega) (pack x)).symm
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k => exact (later_comp σ (by omega) (by omega) x).symm

/-- The source applications and derivations of the route's ind-object. -/
abbrev fromSourcePresentation (σ : Pattern → Pattern) :=
  Mettapedia.CategoryTheory.LaxRelFunctor.graphPresentation (fromSource σ) Stages.routeDiagram

/-- **The action of ind-morphisms on the route from the source composes exactly.** -/
theorem from_source_act_comp_iff (σ : Pattern → Pattern)
    {f g : Stages.routeDiagram.value ⟶ Stages.routeDiagram.value}
    (p r : (fromSourcePresentation σ).Evidence) :
    Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act (fromSourcePresentation σ)
        (fromSourcePresentation σ) (f ≫ g) p r ↔
      ∃ q, Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act (fromSourcePresentation σ)
          (fromSourcePresentation σ) f p q ∧
        Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act (fromSourcePresentation σ)
          (fromSourcePresentation σ) g q r :=
  Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.act_comp_iff _ _ _
    (Mettapedia.CategoryTheory.LaxRelFunctor.graphPresentation_cocartesian _ _)
    (Mettapedia.CategoryTheory.LaxRelFunctor.graphPresentation_cocartesian _ _)
    (fun _ _ _ a b _ _ x z h => ⟨(fromSource σ).map a x, rfl, by
      change (fromSource σ).map (a ≫ b) x = z at h
      rw [Functor.map_comp] at h
      exact h⟩) p r

/-- **One common refinement for finite evidence**, from the source stage on. -/
theorem from_source_finite_support (σ : Pattern → Pattern)
    (f : Stages.routeDiagram.value ⟶ Stages.routeDiagram.value)
    (pairs : List ((fromSourcePresentation σ).Evidence × (fromSourcePresentation σ).Evidence))
    (h : ∀ pq ∈ pairs, Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act
      (fromSourcePresentation σ) (fromSourcePresentation σ) f pq.1 pq.2) :
    ∃ (i j : ℕ) (a : Stages.routeDiagram.F.obj i ⟶ Stages.routeDiagram.F.obj j),
      Mettapedia.CategoryTheory.IndDiagram.Represents f i j a ∧
        ∀ pq ∈ pairs, ∃ (x : (fromSource σ).obj i) (z : (fromSource σ).obj j),
          (fromSourcePresentation σ).ι i x = pq.1 ∧ (fromSourcePresentation σ).ι j z = pq.2 ∧
            (fromSource σ).map a x = z :=
  Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.finite_support _ _
    (Mettapedia.CategoryTheory.LaxRelFunctor.graphPresentation_cocartesian _ _) f pairs h

/-! ## `Observe` from the source -/

/-- `Observe` on `Expose(Pair(B,A))` at the source: `x` is bound to `B`, `y` to `A`. -/
def observeSource : Source Stages.bagEntry where
  occurrence := Stages.flipOccurrence
  bag := rfl
  fits := memberFits_of_groups _ _ (by decide) (by decide +kernel)

/-- **`Observe` from the source**: packing receives `[0,1,1]`, giving `B` to `x` and `A` to `y`;
the renaming then moves it to `[1,0,1]`, giving `First` to `x` and `Last` to `y`. -/
theorem observe_from_source :
    ((fromSource Stages.reorder).map (homOfLE (show 0 ≤ 1 by decide)) observeSource).tree =
        Stages.observeTree [0, 1, 1] ∧
      ((fromSource Stages.reorder).map (homOfLE (show 0 ≤ 2 by decide)) observeSource).tree =
        Stages.renamedTree [1, 0, 1] := by
  constructor
  · change (packTree Stages.bagEntry Stages.flipOccurrence) = _
    simp only [packTree, Stages.observeTree, Derivations.Tree.step.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  · change (Stages.afterStage Stages.reorder (pack observeSource)).tree = _
    have v0 : (Stages.afterStage Stages.reorder (pack observeSource)).val 0 = Cases.c "First" := by
      decide +kernel
    have v1 : (Stages.afterStage Stages.reorder (pack observeSource)).val 1 = Cases.c "Last" := by
      decide +kernel
    have size : (Stages.afterStage Stages.reorder (pack observeSource)).size = 2 := by
      decide +kernel
    have vals : Set.EqOn (Stages.afterStage Stages.reorder (pack observeSource)).val
        Stages.renamedVal ↑(Finset.range 2) := by
      intro k hk
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact v0
      · exact v1
    have relabelled : Derivations.carries .hashBag Stages.renamedVal (Finset.range 2)
        (Stages.afterStage Stages.reorder (pack observeSource)).tree = true := by
      rw [← Derivations.carries_congr .hashBag _ _ _ _ vals, ← size]
      exact (Stages.afterStage Stages.reorder (pack observeSource)).carried
    have erased : (Stages.renamedTree [1, 0, 1]).erase =
        (Stages.afterStage Stages.reorder (pack observeSource)).tree.erase := by
      simp only [Stages.afterStage, pack, packTree, Stages.renamedTree, Derivations.move,
        Derivations.moveAll, Derivations.Tree.erase_step, List.map_nil,
        Derivations.Tree.step.injEq, and_true]
      refine ⟨?_, ?_⟩ <;> decide +kernel
    exact (Derivations.carries_unique .hashBag Stages.renamedVal _ _ _ Stages.renamed_distinct
      Stages.renamed_carries relabelled erased).symm

/-! ## The obstruction beyond renamings -/

/-- The remainders of the groups a word reads lie in its pool. -/
theorem aligns_rest_subset {kind : CollType} {closed : Bool} :
    ∀ {fs : List Field} {p : Pool} {as : List Split}, Aligns kind closed fs p as →
      ∀ a ∈ as, a.rest ⊆ p
  | [], _, as, h, a, ha => by
    obtain ⟨rfl, -⟩ := h
    exact absurd ha List.not_mem_nil
  | _ :: _, _, [], h, _, _ => h.elim
  | _ :: _, _, b :: bs, h, a, ha => by
    obtain ⟨⟨one, -⟩, rest⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Placement.rest_subset one
    · exact (aligns_rest_subset rest a ha).trans (Placement.rest_subset one)

/-- A translation depends on the placement only on the pool. -/
theorem translate_congr {m n : Placement} {kind : CollType} {closed : Bool} {fs : List Field}
    {p : Pool} (ds : Word) (same : Set.EqOn m.position n.position ↑p) (extra : m.extra = n.extra) :
    m.translate kind closed fs p ds = n.translate kind closed fs p ds := by
  unfold Placement.translate
  cases h : (align kind closed fs p).finish ds with
  | none => rfl
  | some steps =>
    have valid := (positions_iff.mp h).1
    have image (q : Pool) (sub : q ⊆ p) : q.image m.position = q.image n.position :=
      Finset.image_congr (same.mono (Finset.coe_subset.mpr sub))
    have pools (q : Pool) (sub : q ⊆ p) : m.pool q = n.pool q := by
      unfold Placement.pool
      rw [image q sub, extra]
    have moves : steps.map m.move = steps.map n.move := by
      refine List.map_congr_left fun a ha => ?_
      unfold Placement.move
      rw [image a.picked (Derivations.aligns_subset kind valid a ha),
        pools a.rest (aligns_rest_subset valid a ha)]
    simp only [Option.map_some, pools p (Finset.Subset.refl p), moves]

/-- After identifying `A` and `B`, the packed members tie and keep their packed order. -/
theorem identified_order :
    bagOrder (Stages.stageKey Stages.identifyAB (pack observeSource)) (pack observeSource).size =
      [0, 1] := by
  decide +kernel

/-- `Observe` on `Expose(Pair(K,K))`: the source application with `A` and `B` identified. -/
def identifiedSource : Source Stages.bagEntry where
  occurrence := ofVariables Cases.itemsReception 0 [Cases.c "K", Cases.c "K"]
  bag := rfl
  fits := memberFits_of_groups _ _ (by decide) (by decide +kernel)

/-- The identified source application is the source application with `A` and `B` identified. -/
theorem identified_args :
    identifiedSource.occurrence.args = observeSource.occurrence.args.map Stages.identifyAB := by
  change [Cases.c "K", Cases.c "K"] = [Cases.c "B", Cases.c "A"].map Stages.identifyAB
  decide +kernel

/-- **Packing and identifying do not commute.** Packing `Pair(B,A)` and then identifying `A` and
`B` keeps the packed order and gives `[0,1,1]`; packing `Pair(K,K)` follows source order among
the tied members and gives `[1,0,1]`. Both derivations give `K` to each field. -/
theorem pack_then_identify :
    (Stages.afterStage Stages.identifyAB (pack observeSource)).tree =
        .step ReceivingWords.binary [{Cases.c "K"}, {Cases.c "K"}] [0, 1, 1] [] [] ∧
      (pack identifiedSource).tree =
        .step ReceivingWords.binary [{Cases.c "K"}, {Cases.c "K"}] [1, 0, 1] [] [] := by
  constructor
  · have size : (pack observeSource).size = 2 := by decide +kernel
    have kept : Set.EqOn (placement .hashBag (Stages.stageKey Stages.identifyAB
        (pack observeSource)) (pack observeSource).size).position Placement.identity.position
        ↑(Finset.range (pack observeSource).size) := by
      intro i hi
      rw [size, Finset.coe_range, Set.mem_Iio] at hi
      change (bagOrder _ _).idxOf i = i
      rw [identified_order]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    obtain ⟨steps, read, -⟩ := Option.map_eq_some_iff.mp
      (pack_reads Stages.bagEntry Stages.flipOccurrence rfl observeSource.fits)
    have moved : (placement .hashBag (Stages.stageKey Stages.identifyAB (pack observeSource))
        (pack observeSource).size).translate .hashBag true Stages.flipOccurrence.fields
        (Finset.range (pack observeSource).size) (Stages.flipOccurrence.word Stages.bagEntry) =
          some (Stages.flipOccurrence.word Stages.bagEntry) :=
      (translate_congr _ kept rfl).trans (Placement.translate_identity read)
    have tree : (pack observeSource).tree = packTree Stages.bagEntry Stages.flipOccurrence := rfl
    simp only [Stages.afterStage]
    rw [tree]
    simp only [packTree, Derivations.move, Derivations.moveAll, Derivations.Tree.step.injEq,
      and_true]
    rw [moved, Option.getD_some]
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  · simp only [pack, packTree, Derivations.Tree.step.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **Packing then identifying differs from packing the identified application**, at `Observe`.
An assignment of emitted choices sending `pack` to `pack`, the identification to `afterStage` and
their composite to the packing of the identified application therefore cannot respect
composition. -/
theorem emitted_not_functorial :
    (Stages.afterStage Stages.identifyAB (pack observeSource)).tree ≠
      (pack identifiedSource).tree := by
  rw [pack_then_identify.1, pack_then_identify.2]
  intro h
  rw [Derivations.Tree.step.injEq] at h
  exact absurd h.2.2.1 (by decide)

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Pack
