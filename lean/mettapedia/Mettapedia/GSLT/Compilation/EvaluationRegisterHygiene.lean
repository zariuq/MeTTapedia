module

public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Evaluator register hygiene in the full constructor namespace

The selected spellings exclude every constructor of the original language,
including non-nullary labels protected by schema validation. Generated
constructors use a namespace disjoint from original variables and binders.
A chosen operand, continuation, or halt register also has a different initial
character from every new control constructor.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
open Mettapedia.OSLF.MeTTaIL.Syntax

theorem neutral_registers {l : LanguageDef.Source}
    (disjoint : ∀ x ∈ preferredRegisters l, x ∉ l.terms.map GrammarRule.label) :
    (layout l).forbidden = [] := by
  change forbiddenRegisters l = []
  unfold forbiddenRegisters
  dsimp only
  split
  · rename_i collision
    obtain ⟨x,reg,hit⟩ := List.any_eq_true.mp collision
    exact (disjoint x reg (List.contains_iff_mem.mp hit)).elim
  · rfl

/-- The former constructor namespace and every former register spelling
are retained when the two source namespaces are already disjoint. -/
theorem legacy_layout {l : LanguageDef.Source}
    (registers : ∀ x ∈ preferredRegisters l, x ∉ l.terms.map GrammarRule.label)
    (namespaceFree : ∀ x ∈ schemaNames l, x.startsWith (freshStem (presentationNames l)) = false) :
    layout l = {stem := freshStem (presentationNames l)} := by
  have clear : (schemaNames l).any (fun x => x.startsWith (freshStem (presentationNames l))) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨x,mem,hit⟩ := List.any_eq_true.mp yes
    rw [namespaceFree x mem] at hit
    contradiction
  have allowed := neutral_registers registers
  change forbiddenRegisters l = [] at allowed
  simp [layout,clear,allowed]

theorem choose_avoids_labels (l : LanguageDef.Source) (localNames : List String) {x : String} (used : x ∈ preferredRegisters l) :
    GeneratedVariableNames.choose (layout l).forbidden localNames x ∉ l.terms.map GrammarRule.label := by
  change GeneratedVariableNames.choose (forbiddenRegisters l) localNames x ∉ _
  unfold forbiddenRegisters
  dsimp only
  split
  · exact GeneratedVariableNames.fresh _ _ _
  · rename_i clear
    intro member
    have old : x ∈ l.terms.map GrammarRule.label := by simpa [GeneratedVariableNames.choose] using member
    exact clear (List.any_eq_true.mpr ⟨x,used,List.contains_iff_mem.mpr old⟩)

theorem operand_avoids_labels {l : LanguageDef.Source} {g : GrammarRule} (member : g ∈ l.terms) (i : Fin g.params.length) :
    register (layout l).forbidden g.params.length (argName i) ∉ l.terms.map GrammarRule.label := by
  apply choose_avoids_labels
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨g,member,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩⟩

theorem continuation_avoids_labels (l : LanguageDef.Source) (arity : Nat) :
    register (layout l).forbidden arity "continuation" ∉ l.terms.map GrammarRule.label :=
  choose_avoids_labels l _ (by simp [preferredRegisters])

theorem halt_avoids_labels (l : LanguageDef.Source) : (layout l).haltVariable ∉ l.terms.map GrammarRule.label :=
  choose_avoids_labels l _ (by simp [preferredRegisters])

theorem wrapper_avoids_labels {l : LanguageDef.Source} {r : RewriteRule} (member : r ∈ l.rewrites) :
    (layout l).wrapperName r ∉ l.terms.map GrammarRule.label :=
  choose_avoids_labels l _ (List.mem_append_right _ (List.mem_map_of_mem member))

theorem guest_identifier_avoids_control {l : LanguageDef.Source} {r : RewriteRule} (member : r ∈ l.rewrites)
    {x : String} (used : x ∈ schemaIdentifiers r) (suffix : String) : x ≠ (layout l).stem ++ suffix := by
  apply layout_stem_fresh
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,member,used⟩))

private theorem first_char (labels locals : List String) {x : String} {c : Char} (h : x.toList.head? = some c) :
    (GeneratedVariableNames.choose labels locals x).toList.head? = some c := by
  unfold GeneratedVariableNames.choose
  split
  · simp [String.toList_append,List.head?_append,h]
  · exact h

private theorem controls_start (l : LanguageDef.Source) (suffix : String) : ((layout l).stem ++ suffix).toList.head? = some 'C' := by
  have start (names : List String) : (freshStem names ++ suffix).toList.head? = some 'C' := by
    unfold freshStem
    split <;> simp [String.toList_append]
  unfold layout
  dsimp only
  split <;> apply start


theorem chosen_avoids_control (l : LanguageDef.Source) (names : List String) (suffix : String) {x : String} {c : Char}
    (first : x.toList.head? = some c) (different : c ≠ 'C') :
    GeneratedVariableNames.choose (layout l).forbidden names x ≠ (layout l).stem ++ suffix := by
  intro eq
  have head := congrArg (fun s : String => s.toList.head?) eq
  rw [first_char _ _ first,controls_start] at head
  exact different (Option.some.inj head)

theorem old_spelling_when_free (l : LanguageDef.Source) (locals : List String) {x : String}
    (unused : x ∉ l.terms.map GrammarRule.label) :
    GeneratedVariableNames.choose (layout l).forbidden locals x = x := by
  change GeneratedVariableNames.choose (forbiddenRegisters l) locals x = x
  unfold forbiddenRegisters
  dsimp only
  split <;> simp [GeneratedVariableNames.choose,unused]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
