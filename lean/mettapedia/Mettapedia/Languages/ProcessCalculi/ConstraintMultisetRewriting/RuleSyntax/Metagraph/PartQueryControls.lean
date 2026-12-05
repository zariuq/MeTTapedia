import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomainControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartQueries
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CaptureBinding

/-! # Controls for queries and rule-bound captures
Raw text is supplied by the host. A path is selected in the presented
syntax, not inside a hypothetical future value of an unknown. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Controls
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Computability.RegularLanguages
open Interface RulePositions Publication RegularParts

private def wordRE : List Char → Regex Char
  | [] => 1
  | x::xs => literal x * wordRE xs

private def digit : Regex Char := "0123456789".toList.foldr (fun c rest => literal c + rest) 0
private def groupId : Group := ⟨wordRE "sensor-".toList,digit * digit.star,1⟩

theorem decimal_group_controls :
    (7,2) ∈ groupId.spans "sensor-04".toList ∧
      groupId.spans "sensor-".toList = ∅ ∧ groupId.spans "sensor-1x".toList = ∅ := by decide +kernel

theorem ambiguity_keeps_both_spans :
    let g : Group := ⟨any.star,literal 'a',any.star⟩
    g.spans "aa".toList = {(0,1),(1,1)} := by decide +kernel

private def symbolState (c : SymbolCodec) : State T Nat :=
  ⟨(),[],{0},fun _ => .node [] [.leaf (c.literal "sensor-17".toList)]⟩

private def idClause (c : SymbolCodec) : Clause Unit where
  core := ⟨(),⟨[],[.leaf (c.literal "sensor-17".toList)],[],[],[]⟩,[]⟩
  outputs := []
  routes := [(.read 0,literal ([],0))]
  captures := [⟨.read 0,groupId,.leaf (c.literal "17".toList)⟩]

private def wordHit (c : SymbolCodec) : Captured := ⟨7,2,.leaf (c.literal "17".toList)⟩
private def selected : Selection (Slot Nat) := ⟨[],[.site (0,[0])],[]⟩

theorem sensor_capture (c : SymbolCodec) :
    (idClause c).Checked anywhere (some c) (symbolState c) selected [wordHit c] ∧
    ((idClause c).specialize [wordHit c]).body.tell =
      [(.leaf (c.literal "17".toList),.leaf (c.literal "17".toList))] := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro pr mem; change pr ∈ [(_,_)] at mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨0,[0],rfl,by simp [symbolState],(find_exact ..).mpr ⟨_,(trace_exact ..).mpr ⟨[([],0)],rfl,?_⟩⟩⟩
    exact Set.mem_singleton _
  · refine .cons ⟨c,0,[0],c.literal "sensor-17".toList,"sensor-17".toList,rfl,rfl,by simp [symbolState],
      rfl,c.roundtrip _,?_,rfl⟩ .nil
    change (7,2) ∈ groupId.spans "sensor-17".toList
    decide +kernel

theorem codec_required (c : SymbolCodec) :
    ¬ (idClause c).Checked anywhere none (symbolState c) selected [wordHit c] := by
  rintro ⟨_,h⟩; cases h with | cons a _ => obtain ⟨_,_,_,_,_,bad,_⟩ := a; cases bad

/-- Two possible readings of an open leaf: the same concrete port, but one
solution makes it equal to the needle and the other does not. -/
private abbrev Endo := fun (_ _ : Unit) => Tree → Tree
private def maps : Frames T Endo where
  E := Eq
  equivalence _ := ⟨Eq.refl,@Eq.symm _,@Eq.trans _⟩
  id _ := id
  act f := f
  comp := Function.comp
  act_id _ := rfl
  act_comp _ _ _ := rfl
  preserves := by intro a b f s t eq; exact congrArg f eq

private def openAtom : State T Nat := ⟨(),[],{0},fun _ => .node [] [seed]⟩
private abbrev openView := expose anywhere openAtom

/-- In the specialization the formal need not already equal the extracted
literal. The unconstrained reading is ruled out; an assignment satisfying
the extraction exists and preserves the actual ground symbol. -/
theorem open_capture_solves (c : SymbolCodec) :
    let hole : Tree := .node [] []
    let clause := {idClause c with captures := [⟨.read 0,groupId,hole⟩]}
    let v := wordHit c
    clause.Checked anywhere (some c) (symbolState c) selected [v] ∧
      ¬ maps.Models (a := ()) (b := ()) id (clause.specialize [v]).body.tell ∧
      ∃ (assign : Tree → Tree), (∀ bs, assign (.leaf bs) = .leaf bs) ∧
        maps.Models (a := ()) (b := ()) assign (clause.specialize [v]).body.tell ∧
        assign hole = v.value := by
  let v := wordHit c
  let assign : Tree → Tree := fun | .node [] [] => v.value | t => t
  refine ⟨⟨(sensor_capture c).1.1,?_⟩,?_,assign,fun _ => rfl,?_,rfl⟩
  · have checked := (sensor_capture c).1.2
    cases checked with | cons h _ => exact .cons h .nil
  · intro models
    have eq := models (.node [] [],v.value) (.head _)
    cases eq
  · intro eq mem
    change eq ∈ [(.node [] [],v.value)] at mem
    obtain rfl := List.mem_singleton.mp mem
    rfl

theorem unresolved_collect :
    ¬ ∃ seen, maps.Entails (a := ()) [] (fun b (σ : Endo () b) =>
      matchesAt (b := b) maps σ openView.label openView.present blue = seen) := by
  rintro ⟨seen,all⟩
  have asIs := all () id (by intro eq mem; cases mem)
  have both := all () (fun _ => blue) (by intro eq mem; cases mem)
  have test (f : Tree → Tree) : Slot.site (0,[0]) ∈ matchesAt (b := ()) maps f openView.label openView.present blue ↔
      f blue = f seed := by
    apply (match_iff (b := ()) maps anywhere openAtom f blue 0 [0]).trans
    simp [openAtom,anywhere,probe,maps]
  have no : Slot.site (0,[0]) ∉ seen := by rw [← asIs,test]; intro bad; cases bad
  exact no (by rw [← both,test])

theorem absence_not_monotone :
    checkHolds (a := ()) (b := ()) ground () (expose top start).label (visible top start) (.predicate .none seed) ∧
    ¬ checkHolds (a := ()) (b := ()) ground () (expose anywhere start).label (visible anywhere start) (.predicate .none seed) := by
  rw [none_iff_count_zero,none_iff_count_zero]
  change ((matchesAt (b := ()) ground () _ _ seed).card = 0 ∧ ¬ (matchesAt (b := ()) ground () _ _ seed).card = 0)
  simp only [Finset.card_eq_zero]
  exact top_miss_deep_hit

theorem ancestor_read_invalidated :
    let s : Store Nat := ⟨{0}, fun _ => pair seed seed⟩
    let u : Store Nat := ⟨s.live,Function.update s.label 0 (pair blue seed)⟩
    apply? s (.put (0,[0]) blue) = some u ∧ s.read (0,[]) ≠ u.read (0,[]) ∧
      separated (0,[]) (0,[0]) = false := by
  refine ⟨rfl,?_,rfl⟩
  intro eq; cases eq

theorem search_does_not_narrow :
    let later : Tree → Tree := fun _ => pair blue red
    probe anywhere seed [0] = none ∧ probe anywhere (later seed) [0] = some blue := ⟨rfl,rfl⟩

/-- Structural permission can depend on a sibling. A disjoint write is not
by itself a certificate for replaying this selection. -/
theorem sibling_changes_permission :
    let policy : Policy := fun _ (xs : List Tree) i => i == 0 || (match xs[0]? with
      | some (Mettapedia.Algorithms.Compression.FramedTree.Tree.leaf (true::_)) => true | _ => false)
    probe policy (pair blue seed) [1] = some seed ∧
      probe policy (pair red seed) [1] = none ∧
      part? (pair blue seed) [1] = part? (pair red seed) [1] := ⟨rfl,rfl,rfl⟩

theorem identical_write_is_not_interference :
    let s : Store Nat := ⟨{0}, fun _ => pair seed seed⟩
    let e : Write Nat := .put (0,[0]) seed
    separated e.address e.address = false ∧
      ((apply? s e).bind (apply? · e)).map (Store.read · (0,[])) = some (s.read (0,[])) := ⟨rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Controls
