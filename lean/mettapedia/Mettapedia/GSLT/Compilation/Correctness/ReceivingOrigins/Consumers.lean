module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Routes
public import Mettapedia.GSLT.Compilation.Correctness.CollectionProofTransport
public import Mettapedia.GSLT.Compilation.Correctness.DependentProofMatches

/-!
# Receiving positions for checked records and dependent logs

The transport of checked records (`CollectionProofTransport`, over the readings of
`FamilyMapReplayInd`) and of dependent logs (`DependentProofMatches`, over
`DependentProofActions`) takes an alignment of contributions and a matching of child proofs as
input. This file computes that input from the stage map.

* `after_reads`: **the moved derivation reads the placement of what the original read.** At every
  bag stage map, the moved last step reads, field by field, the image under the receiving
  placement of the groups the original step read.
* `moveAlignment`: a step whose fields each read one member, at positions `pos`, contributes one
  child per field; at the receiving stage the same field reads `place (pos k)`. The alignment
  always fits (`move_fits`), and a receiving matching sends a child exactly when its positions are
  `pos` followed by `place` (`move_sends_iff`).
* `records_carried`: for every supported map of declaration families, the checked records of the
  children reach the receiving matching whose positions the moved word reads.
  `logs_carried`: the same for the dependent log action of an ind-morphism.
* `records_route_iff`: along two stage maps the intermediate matching exists exactly when the
  composite sends the records; the alignments always join (`move_joins`). `logs_route_iff` is
  the same for dependent logs.
* `member_positions`: if each field of the last step reads one position `pos k`, the moved step's
  field `k` reads `place (pos k)`, the receiving placement as a permutation (`placeEquiv`).
* `TwoTags`: `TwoTags` on `Use(P(Tag(B),Tag(A)))` of `BagACURich`, word `[1]` from the
  declarations, reads `Tag(B)` for `x` at position `1` and `Tag(A)` for `y` at position `0`
  (`reads`, by the packing theorem). Along the renaming of `Renamed` it reads positions `0` and `1`
  (`moved_positions`), and `twoTags_records` carries checked records to exactly those positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Consumers

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Descent
open Mettapedia.CategoryTheory (IndDiagram)

/-! ## The moved word reads the placement of the original groups -/

/-- A translated word reads the images of the groups the original word read. -/
theorem translate_reads {kind : CollType} {m : Placement} {p : Pool} (fit : m.Fits kind true p)
    {fields : List Field} {word : Word} {groups : List Pool}
    (h : Packing.receives kind fields p word = some groups) :
    Packing.receives kind fields (m.pool p) ((m.translate kind true fields p word).getD []) =
      some (groups.map fun g => g.image m.position) := by
  obtain ⟨as, read, rfl⟩ := Option.map_eq_some_iff.mp h
  have moved : m.translate kind true fields p word =
      some ((align kind true fields (m.pool p)).path (as.map m.move)) := by
    simp only [Placement.translate, read, Option.map_some]
  rw [moved, Option.getD_some]
  unfold Packing.receives
  rw [fit.recode read, Option.map_some, List.map_map, List.map_map]
  rfl

variable {α : Type}

/-- The fields of a derivation's last step. -/
def rootFields : Derivations.Tree α → List Field
  | .step fields _ _ _ _ => fields

/-- The word of a derivation's last step. -/
def rootWord : Derivations.Tree α → Word
  | .step _ _ word _ _ => word

/-- **The moved derivation reads the placement of what the original read.** -/
theorem after_reads (σ : Pattern → Pattern) (x : Stages.Evidence) {groups : List Pool}
    (h : Packing.receives .hashBag (rootFields x.tree) (Finset.range x.size) (rootWord x.tree) =
      some groups) :
    rootFields (Stages.afterStage σ x).tree = rootFields x.tree ∧
      Packing.receives .hashBag (rootFields x.tree) (Finset.range x.size)
          (rootWord (Stages.afterStage σ x).tree) =
        some (groups.map fun g =>
          g.image (placement .hashBag (Stages.stageKey σ x) x.size).position) := by
  have read := translate_reads (Stages.stage_fits σ x) h
  rw [Stages.stage_pool] at read
  cases tree : x.tree with
  | step fields members word places premises =>
    rw [tree] at read
    simp only [Stages.afterStage, tree, Derivations.move, rootFields, rootWord] at read ⊢
    exact ⟨trivial, read⟩

/-! ## Contributions of a step whose fields each read one member -/

variable {n : ℕ}

/-- **The contributions of a member step along a stage map**: field `k` reads position `pos k`
and, at the receiving stage, the same field reads `place (pos k)`. -/
def moveAlignment (pos place : Fin n ≃ Fin n) : Alignment (Fin n) (Fin n) (Fin n) (Fin n) where
  Use := Fin n
  pat k := k
  subj k := pos k
  left k := k
  right k := place (pos k)
  patterns := Function.surjective_id
  subjects := (pos.trans place).surjective

/-- **The alignment always fits**: no two contributions meet. -/
theorem move_fits {A C : Type} (pos place : Fin n ≃ Fin n) (see : A → C)
    (d : Matching (Fin n) (Fin n) A) (hd : ∀ k, d.position k = pos k) :
    (moveAlignment pos place).Fits see d := by
  refine ⟨fun k => hd k, fun x y => ⟨fun e => ?_, fun e => ?_⟩, fun x y e => ?_⟩
  · change x = y at e
    subst e
    rfl
  · exact (pos.trans place).injective e
  · change x = y at e
    subst e
    rfl

/-- **A receiving matching sends the children exactly when its positions are those of the moved
word.** -/
theorem move_sends_iff {A B : Type} (pos place : Fin n ≃ Fin n) (R : A → B → Prop)
    (d : Matching (Fin n) (Fin n) A) (v : Matching (Fin n) (Fin n) B)
    (hd : ∀ k, d.position k = pos k) :
    (moveAlignment pos place).Sends R d v ↔
      (∀ k, v.position k = place (pos k)) ∧ ∀ k, R (d.child k) (v.child k) :=
  ⟨fun h => ⟨fun k => (h k).2.1, fun k => (h k).2.2⟩,
    fun h k => ⟨hd k, h.1 k, h.2 k⟩⟩

/-- Consecutive stage maps join. -/
theorem move_joins (pos first second : Fin n ≃ Fin n) :
    (moveAlignment pos first).Joins (moveAlignment (pos.trans first) second) := by
  intro x y e
  change x = y at e
  subst e
  rfl

/-! ## Checked records and dependent logs -/

section Records

open AuthoredCompilation.Family (Stage)
open AuthoredCompilation.Family.MapReplay.Checked (Reading Related push)
open AuthoredCompilation.Family.Conversion (supported)

/-- **Checked records reach the receiving positions.** For every supported map of declaration
families, the checked records of the fields' children are sent to a receiving matching, and its
positions are the placement of the source positions. -/
theorem records_carried {X Y : Stage} {f : X ⟶ Y} (safe : supported f) (pos place : Fin n ≃ Fin n)
    (d : Matching (Fin n) (Fin n) (Reading X)) (hd : ∀ k, d.position k = pos k) :
    ∃ v, (moveAlignment pos place).Sends (Related f) d v ∧ ∀ k, v.position k = place (pos k) := by
  obtain ⟨v, h⟩ := (Alignment.stage safe).mpr (move_fits pos place _ d hd)
  exact ⟨v, h, ((move_sends_iff pos place _ d v hd).mp h).1⟩

/-- **Along two stage maps the records pass the intermediate stage exactly when the composite
sends them.** -/
theorem records_route_iff {X Y Z : Stage} {f : X ⟶ Y} {g : Y ⟶ Z} (safe : supported f)
    (pos first second : Fin n ≃ Fin n) (d : Matching (Fin n) (Fin n) (Reading X))
    (w : Matching (Fin n) (Fin n) (Reading Z)) (hd : ∀ k, d.position k = pos k) :
    (∃ v, (moveAlignment pos first).Sends (Related f) d v ∧
        (moveAlignment (pos.trans first) second).Sends (Related g) v w) ↔
      ((moveAlignment pos first).comp (moveAlignment (pos.trans first) second)).Sends
        (Related (f ≫ g)) d w := by
  rw [Alignment.stage_factor safe]
  exact ⟨fun h => h.2.2, fun h => ⟨move_fits pos first _ d hd, move_joins pos first second, h⟩⟩

end Records

section Logs

open DependentJudgments.Graft (Evidence transport)

/-- **Dependent logs reach the receiving positions**: along every ind-morphism the dependent log
of each field's child is sent to a receiving matching, and its positions are the placement of the
source positions. -/
theorem logs_carried {D E : IndDiagram DependentJudgments.Graft.Stage} (f : D.value ⟶ E.value)
    (pos place : Fin n ≃ Fin n) (d : Matching (Fin n) (Fin n) (Evidence D))
    (hd : ∀ k, d.position k = pos k) :
    ∃ v, (moveAlignment pos place).Sends (fun p y => transport f p = y) d v ∧
      ∀ k, v.position k = place (pos k) := by
  obtain ⟨v, h⟩ := (DependentJudgments.Graft.Matches.exact_at (moveAlignment pos place) f).mpr
    (move_fits pos place _ d hd)
  exact ⟨v, h, ((move_sends_iff pos place _ d v hd).mp h).1⟩

/-- Along two ind-morphisms the logs pass the intermediate stage exactly when the composite sends
them. -/
theorem logs_route_iff {D E F : IndDiagram DependentJudgments.Graft.Stage}
    (f : D.value ⟶ E.value) (g : E.value ⟶ F.value) (pos first second : Fin n ≃ Fin n)
    (d : Matching (Fin n) (Fin n) (Evidence D)) (w : Matching (Fin n) (Fin n) (Evidence F))
    (hd : ∀ k, d.position k = pos k) :
    (∃ v, (moveAlignment pos first).Sends (fun p y => transport f p = y) d v ∧
        (moveAlignment (pos.trans first) second).Sends (fun p y => transport g p = y) v w) ↔
      ((moveAlignment pos first).comp (moveAlignment (pos.trans first) second)).Sends
        (fun p y => transport (f ≫ g) p = y) d w := by
  rw [DependentJudgments.Graft.Matches.factor]
  exact ⟨fun h => h.2.2, fun h => ⟨move_fits pos first _ d hd, move_joins pos first second, h⟩⟩

end Logs

/-! ## The receiving positions of a member step -/

/-- The receiving placement of a bag stage, as a permutation of its positions. -/
noncomputable def placeEquiv (key : ℕ → List ℕ) (n : ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective
    (fun k => ⟨(bagOrder key n).idxOf k.val, by
      have mem : k.val ∈ bagOrder key n := by
        rw [(bagOrder_perm key n).mem_iff, List.mem_range]
        exact k.isLt
      have := rank_lt mem
      rwa [(bagOrder_perm key n).length_eq, List.length_range] at this⟩)
    (Finite.injective_iff_bijective.mp fun a b e => by
      have ma : a.val ∈ bagOrder key n := by
        rw [(bagOrder_perm key n).mem_iff, List.mem_range]
        exact a.isLt
      have mb : b.val ∈ bagOrder key n := by
        rw [(bagOrder_perm key n).mem_iff, List.mem_range]
        exact b.isLt
      exact Fin.ext (ranks_injOn _ ma mb (Fin.mk.inj_iff.mp e)))

/-- **The moved member step reads the placed positions.** If every field of the last step reads
one position, `pos k`, the moved step's field `k` reads `place (pos k)`. -/
theorem member_positions (σ : Pattern → Pattern) (x : Stages.Evidence) (pos : Fin x.size ≃ Fin x.size)
    (h : Packing.receives .hashBag (rootFields x.tree) (Finset.range x.size) (rootWord x.tree) =
      some (List.ofFn fun k => {(pos k).val})) :
    Packing.receives .hashBag (rootFields x.tree) (Finset.range x.size)
        (rootWord (Stages.afterStage σ x).tree) =
      some (List.ofFn fun k => {(placeEquiv (Stages.stageKey σ x) x.size (pos k)).val}) := by
  rw [(after_reads σ x h).2, List.map_ofFn]
  congr 2

/-! ## An instance: `TwoTags` along the renaming of `Renamed` -/

namespace TwoTags

/-- The receiving pool of `Use(P(Tag(B), Tag(A)))`, in receiving order: `Tag(A), Tag(B)`. -/
def val (k : ℕ) : Pattern := [Cases.tag (Cases.c "A"), Cases.tag (Cases.c "B")].getD k absent

/-- `TwoTags` binds `x` to `B` and `y` to `A`: its member fields `Tag(x)`, `Tag(y)` receive
`Tag(B)` and `Tag(A)`. -/
def tree (word : Word) : Derivations.Tree Pattern :=
  .step [.member, .member] [{Cases.tag (Cases.c "B")}, {Cases.tag (Cases.c "A")}] word [] []

/-- The word, computed from the declarations of `BagACURich`. -/
theorem word_from_declarations :
    ruleWordAt Cases.bag (Cases.bagRule "TwoTags")
      (Cases.use (Cases.p (Cases.tag (Cases.c "B")) (Cases.tag (Cases.c "A")))) [] = some [1] := by
  decide +kernel

/-- The site of `TwoTags`: the bag of `BagACURich`, fields `Tag(x)` and `Tag(y)`, both members. -/
def site : Occurrence :=
  ⟨bagReception, 0, [Cases.tag (Cases.c "B"), Cases.tag (Cases.c "A")], [.member, .member]⟩

theorem site_data :
    site.word Cases.bag = [1] ∧ (site.sizes Cases.bag).sum = 2 ∧
      Pack.groups Cases.bag site = [{1}, {0}] := by
  decide +kernel

/-- **The word reads `Tag(B)` for `x` and `Tag(A)` for `y`**, by the packing theorem. -/
theorem reads :
    Packing.receives .hashBag [.member, .member] (Finset.range 2) [1] = some [{1}, {0}] := by
  have fits : Pack.MemberFits Cases.bag site := by
    unfold Pack.MemberFits
    rw [site_data.2.2]
    exact .cons (fun _ => by decide) (.cons (fun _ => by decide) .nil)
  have h := Pack.pack_reads Cases.bag site rfl fits
  rw [site_data.1, site_data.2.1, site_data.2.2] at h
  exact h

/-- The derivation of `TwoTags`, carrying. -/
def evidence : Stages.Evidence where
  depth := 0
  size := 2
  val := val
  tree := tree [1]
  carried := by
    simp only [tree, Derivations.carries, reads]
    decide +kernel

/-- Field `0` reads position `1`, field `1` position `0`. -/
def pos : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

theorem source_positions :
    Packing.receives .hashBag (rootFields evidence.tree) (Finset.range evidence.size)
        (rootWord evidence.tree) =
      some (List.ofFn fun k => {(pos k).val}) := by
  change Packing.receives .hashBag [.member, .member] (Finset.range 2) [1] = _
  rw [reads]
  decide +kernel

/-- **The moved `TwoTags` reads the placed positions**: after renaming, `Tag(First)` (from `B`)
comes first, so field `0` reads position `0` and field `1` position `1`. -/
theorem moved_positions :
    Packing.receives .hashBag [.member, .member] (Finset.range evidence.size)
        (rootWord (Stages.afterStage Stages.reorder evidence).tree) = some [{0}, {1}] ∧
      (placeEquiv (Stages.stageKey Stages.reorder evidence) evidence.size (pos 0)).val = 0 ∧
      (placeEquiv (Stages.stageKey Stages.reorder evidence) evidence.size (pos 1)).val = 1 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  change Packing.receives .hashBag (rootFields evidence.tree) (Finset.range evidence.size)
    (rootWord (Stages.afterStage Stages.reorder evidence).tree) = _
  rw [member_positions Stages.reorder evidence pos source_positions]
  decide +kernel

end TwoTags

section Instance

open AuthoredCompilation.Family (Stage)
open AuthoredCompilation.Family.MapReplay.Checked (Reading Related)
open AuthoredCompilation.Family.Conversion (supported)

/-- **Checked records of `TwoTags` along the renaming.** For every supported map of declaration
families and any checked records at the two fields, a receiving matching carries them, and it reads
exactly the positions the moved word reads. -/
theorem twoTags_records {X Y : Stage} {f : X ⟶ Y} (safe : supported f)
    (d : Matching (Fin 2) (Fin 2) (Reading X)) (hd : ∀ k, d.position k = TwoTags.pos k) :
    ∃ v, (moveAlignment TwoTags.pos (placeEquiv (Stages.stageKey Stages.reorder TwoTags.evidence)
        TwoTags.evidence.size)).Sends (Related f) d v ∧
      (v.position 0).val = 0 ∧ (v.position 1).val = 1 := by
  obtain ⟨v, h, placed⟩ := records_carried safe TwoTags.pos _ d hd
  refine ⟨v, h, ?_, ?_⟩
  · rw [placed 0]
    exact TwoTags.moved_positions.2.1
  · rw [placed 1]
    exact TwoTags.moved_positions.2.2

end Instance

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Consumers
