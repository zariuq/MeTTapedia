module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSiteCoverage

/-! # A named visit determines its physical frame rule

Push, pop and guarded visits encode their action, constructor and field
in the input row. At an admitted site these identify the unique grammar
row and slot, even when the program contains many other frame rules.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Sites
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open PortRules (Action Operates Licensed)
open Control.LocalStrategy (namedSlot)
open Control.AuthoredEvaluation.Named (parameters)

private def key : Atom → Option (Action × Atom × Atom)
  | .expression [.symbol "w-run",_,.expression [.symbol "ap",head,_],
      .expression [.symbol "cell",.expression [.symbol "visit",_,field],_],_,_,_] => some (.push,head,field)
  | .expression [.symbol "w-run",_,.expression [.symbol "ap",head,_],
      .expression [.symbol "cell",.expression [.symbol "w-guard",_,field,_,_],_],_,_,_] => some (.guardField,head,field)
  | .expression [.symbol "w-ret",_,.expression [.symbol "w-frame",_,field,.expression [.symbol "ap",head,_],_,_],_,_] =>
      some (.pop,head,field)
  | _ => none

private theorem key_of {g i a x y} (step : Operates g i a x y) :
    key x = some (a,PortRules.str g.label,PortRules.str (g.params.get i).bodyName) := by
  cases step <;> rfl

private theorem grammar_unique {p : Program} (s : Site p) {g : GrammarRule} (member : g ∈ p.presentation.terms)
    (same : g.label = s.grammar.label) : g = s.grammar := by
  have named := s.parametersAt
  unfold parameters at named
  generalize table : p.presentation.terms.filter (fun row => row.label == s.grammar.label) = rows at named
  have seen : g ∈ rows := table ▸ List.mem_filter.mpr ⟨member,beq_iff_eq.mpr same⟩
  have seenSite : s.grammar ∈ rows := table ▸ List.mem_filter.mpr ⟨List.mem_of_getElem? s.registered,by simp⟩
  cases rows with
  | nil => cases seen
  | cons hd tail =>
    cases tail with
    | nil => exact (List.mem_singleton.mp seen).trans (List.mem_singleton.mp seenSite).symm
    | cons => contradiction

private theorem slot_unique {ps name i} (chosen : namedSlot ps name = some i) (j : Fin ps.length)
    (same : (ps.get j).bodyName = name) : j = i := by
  unfold namedSlot at chosen
  generalize table : (List.finRange ps.length).filter (fun k => (ps.get k).bodyName == name) = hits at chosen
  have seen : j ∈ hits := table ▸ List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr same⟩
  cases hits with
  | nil => cases seen
  | cons k ks =>
    cases ks with
    | nil => obtain rfl := Option.some.inj chosen; exact List.mem_singleton.mp seen
    | cons => contradiction

/-- All registered frame rules enabled on this input agree in both action
and output, without assuming that the two rule names match. -/
theorem Site.unique_operation {p : Program} (s : Site p) {x y a} (one : Operates s.grammar s.slot a x y)
    {g i b z} (listed : g ∈ p.presentation.terms) (other : Operates g i b x z) : b = a ∧ z = y := by
  have eq := Option.some.inj ((key_of other).symm.trans (key_of one))
  obtain ⟨act,head,field⟩ := (by simpa [PortRules.str,Site.key] using eq :
    b = a ∧ g.label = s.grammar.label ∧ (g.params.get i).bodyName = s.key)
  obtain rfl := grammar_unique s listed head
  obtain rfl := slot_unique s.byName i field
  subst b
  exact ⟨rfl,other.deterministic one⟩

theorem Site.unique_firing {p n text} (image : Frames.Inspected p n text) (s : Site p)
    {a x y} (one : Operates s.grammar s.slot a x y) {g : GrammarRule} {j : Fin g.params.length} {ordinal b z}
    (registered : p.presentation.terms[ordinal]? = some g) (other : Licensed image.rows (Action.label b ordinal j.val) x z) :
    b = a ∧ z = y := by
  exact s.unique_operation one (List.mem_of_getElem? registered) (((PortRules.installed_iff image b registered j x z).mp other).1)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Sites
