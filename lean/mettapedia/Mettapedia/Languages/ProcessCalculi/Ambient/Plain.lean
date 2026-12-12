module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Labels
public import Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

/-!
# Plain located patterns

A located pattern is **plain** when it holds no opened marker and no replication anywhere. Renaming, lifting and
closing keep a pattern plain, instantiating a plain pattern with a plain one is plain, and the components of a plain
pattern's block are plain.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars closeFVar instantiateBVarAt)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Block Prenex decompose decomposeList rename labels labelsList
  labels_rename labels_liftBVars labels_closeFVar mem_labels_instantiateBVarAt labels_decompose labels_decomposeList
  mem_labelsList)

/-- **A plain located pattern**: no opened marker and no replication anywhere in it. -/
def Plain (pattern : Pattern) : Prop := "LOpened" ∉ labels pattern ∧ "LRep" ∉ labels pattern

namespace Plain

theorem of_labels {first second : Pattern} (same : labels first = labels second) (plain : Plain second) :
    Plain first := by
  unfold Plain
  rw [same]
  exact plain

theorem rename {pattern : Pattern} (plain : Plain pattern) (relabel : Nat → Nat) : Plain (rename relabel pattern) :=
  of_labels (labels_rename pattern relabel) plain

theorem liftBVars {pattern : Pattern} (plain : Plain pattern) (cutoff shift : Nat) :
    Plain (liftBVars cutoff shift pattern) :=
  of_labels (labels_liftBVars cutoff shift pattern) plain

theorem closeFVar {pattern : Pattern} (plain : Plain pattern) (level : Nat) (name : String) :
    Plain (closeFVar level name pattern) :=
  of_labels (labels_closeFVar name pattern level) plain

theorem instantiate {body replacement : Pattern} (plainBody : Plain body) (plainReplacement : Plain replacement)
    (depth : Nat) : Plain (instantiateBVarAt depth replacement body) := by
  refine ⟨fun inside => ?_, fun inside => ?_⟩
  · rcases mem_labels_instantiateBVarAt replacement body depth inside with inside | inside
    · exact plainBody.1 inside
    · exact plainReplacement.1 inside
  · rcases mem_labels_instantiateBVarAt replacement body depth inside with inside | inside
    · exact plainBody.2 inside
    · exact plainReplacement.2 inside

/-- **The components of a plain pattern's block are plain.** -/
theorem decompose {pattern : Pattern} (plain : Plain pattern) (block : Block) :
    ∀ component ∈ (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.decompose block pattern).components,
      Plain component :=
  fun component member =>
    ⟨fun inside => plain.1 (labels_decompose block pattern component member _ inside),
      fun inside => plain.2 (labels_decompose block pattern component member _ inside)⟩

/-- **The components of the blocks of plain patterns are plain.** -/
theorem decomposeList {patterns : List Pattern} (plain : ∀ pattern ∈ patterns, Plain pattern) (block : Block) :
    ∀ component ∈ (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.decomposeList block patterns).components,
      Plain component := by
  intro component member
  refine ⟨fun inside => ?_, fun inside => ?_⟩
  · obtain ⟨pattern, inPatterns, inPattern⟩ :=
      mem_labelsList.mp (labels_decomposeList block patterns component member _ inside)
    exact (plain pattern inPatterns).1 inPattern
  · obtain ⟨pattern, inPatterns, inPattern⟩ :=
      mem_labelsList.mp (labels_decomposeList block patterns component member _ inside)
    exact (plain pattern inPatterns).2 inPattern

/-- A constructor applied to plain arguments, neither an opened marker nor a replication, is plain. -/
theorem apply {label : String} {arguments : List Pattern} (notOpened : label ≠ "LOpened") (notRep : label ≠ "LRep")
    (plain : ∀ argument ∈ arguments, Plain argument) : Plain (.apply label arguments) := by
  refine ⟨fun inside => ?_, fun inside => ?_⟩
  · rw [labels, List.mem_cons, mem_labelsList] at inside
    rcases inside with same | ⟨argument, member, inArgument⟩
    · exact notOpened same.symm
    · exact (plain argument member).1 inArgument
  · rw [labels, List.mem_cons, mem_labelsList] at inside
    rcases inside with same | ⟨argument, member, inArgument⟩
    · exact notRep same.symm
    · exact (plain argument member).2 inArgument

/-- The arguments of a plain application are plain. -/
theorem argument {label : String} {arguments : List Pattern} (plain : Plain (.apply label arguments)) :
    ∀ argument ∈ arguments, Plain argument := fun argument member =>
  ⟨fun inside => plain.1 (by rw [labels, List.mem_cons, mem_labelsList]; exact .inr ⟨argument, member, inside⟩),
    fun inside => plain.2 (by rw [labels, List.mem_cons, mem_labelsList]; exact .inr ⟨argument, member, inside⟩)⟩

/-- The body of a plain abstraction is plain. -/
theorem body {binder : Option String} {body : Pattern} (plain : Plain (.lambda binder body)) : Plain body :=
  ⟨fun inside => plain.1 (by rw [labels]; exact inside), fun inside => plain.2 (by rw [labels]; exact inside)⟩

/-- The members of a plain collection are plain. -/
theorem element {kind : CollType} {elements : List Pattern} {rest : Option String}
    (plain : Plain (.collection kind elements rest)) : ∀ element ∈ elements, Plain element := fun element member =>
  ⟨fun inside => plain.1 (by rw [labels, mem_labelsList]; exact ⟨element, member, inside⟩),
    fun inside => plain.2 (by rw [labels, mem_labelsList]; exact ⟨element, member, inside⟩)⟩

end Plain

/-- **An opened marker is not plain.** -/
theorem not_plain_opened (arguments : List Pattern) : ¬ Plain (.apply "LOpened" arguments) :=
  fun plain => plain.1 (by rw [labels]; exact List.mem_cons_self)

/-- **A replication is not plain.** -/
theorem not_plain_rep (arguments : List Pattern) : ¬ Plain (.apply "LRep" arguments) :=
  fun plain => plain.2 (by rw [labels]; exact List.mem_cons_self)

end Mettapedia.Languages.ProcessCalculi.Ambient.Decoding
