module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralTransitions
public import Mettapedia.GSLT.Compilation.EvaluationNonlinearPatternCoverage
public import Mettapedia.GSLT.Compilation.EvaluationSourceEntries
import all Mettapedia.GSLT.Compilation.EvaluationAdministration
import all Init.Data.Repr

/-! # Emitting the native CEK frame transitions

Each transfer uses the original operand vector and one outer continuation.
The saved frame omits the focal operand. At return, the reconstructed vector
contains the child's result at that position, regardless of the next visit's
index in the signature.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EvaluationMachineLowering
open Administration (Registers OperandView ControlShape whole readsTransfer transfer possibleHead)
open ConstructorEquality (numbered numbered_distinct)
open SourceInventory (ret_ne_eval frame_injective)
open private correctList from Mettapedia.GSLT.Compilation.EvaluationAdministration

def frameRegisters (arity : Nat) : Registers arity :=
  ⟨fun i => "cekA" ++ toString i.val,"cekK"⟩

private theorem frame_names (n : Nat) : List.ofFn (frameRegisters n).args = numbered "cekA" n := by
  apply List.ext_getElem <;> simp [frameRegisters,numbered]

private theorem frame_separate (n : Nat) : (frameRegisters n).separate := by
  rw [Registers.separate,frame_names]
  apply List.nodup_cons.mpr
  refine ⟨?_,numbered_distinct _ _⟩
  intro mem
  obtain ⟨i,_,same⟩ := List.mem_map.mp (show "cekK" ∈ numbered "cekA" n from mem)
  have : ("cekA" ++ toString i).toList.take 4 = "cekK".toList.take 4 :=
    congrArg (fun s : String => s.toList.take 4) same
  simp [String.toList_append] at this

private theorem register_pattern_correct {n : Nat} {avoid : List String} (r : Registers n)
    (view : OperandView n avoid) : isMatchCorrectAux (r.pattern view) = true := by
  have good (x) (h : x ∈ List.ofFn (fun i => Pattern.fvar (r.args i))) : isMatchCorrectAux x = true := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rfl
  cases view with
  | whole ctrl head =>
    simp [Registers.pattern,OperandView.render,isMatchCorrectAux,isMatchCorrectListAux,
      correctList.mpr good]
  | focused ctrl frame pos =>
    have inside : ∀ x ∈ (List.ofFn (fun i => Pattern.fvar (r.args i))).eraseIdx pos ++ [.fvar r.outer],
        isMatchCorrectAux x = true := by
      intro x member
      rcases List.mem_append.mp member with h | h
      · exact good x (List.mem_of_mem_eraseIdx h)
      · obtain rfl := List.mem_singleton.mp h; rfl
    simp [Registers.pattern,OperandView.render,isMatchCorrectAux,isMatchCorrectListAux,
      correctList.mpr inside]

def emitTransfer (n : Layout) (g : GrammarRule) (name : String) (s t : View n g) : RewriteRule :=
  let r := frameRegisters g.params.length
  let ctx := (List.ofFn r.args).zip (g.params.map TermParam.typeExpr) ++ [(r.outer,.base (n.kont g.category))]
  controlRule name ctx (r.pattern s) (r.pattern t)

theorem emitTransfer_reads (n : Layout) (g : GrammarRule) (name : String) (s t : View n g) :
    readsTransfer s t (emitTransfer n g name s t) = true := by
  simp [readsTransfer,emitTransfer,controlRule,Registers.read_pattern,frame_separate,register_pattern_correct]

theorem emitTransfer_select {n : Layout} {g : GrammarRule} (name : String) {s t : View n g}
    {l : LanguageDef.Source} (only : l.rewrites.filter (fun row => s.shape.admits row.left) =
      [emitTransfer n g name s t]) : transfer l s t = true := by
  have empty : (emitTransfer n g name s t).premises.isEmpty = true := rfl
  simp [transfer,ControlShape.select?,only,empty,emitTransfer_reads]

def emitEntry (n : Layout) (g : GrammarRule) (ports : List (Port g)) : RewriteRule :=
  emitTransfer n g (g.label ++ "/cekFocus") (whole (n.eval g.category) g n.forbidden) (focus n g 0 ports)

def emitResume (n : Layout) (g : GrammarRule) (j : Nat) (port : Port g) (rest : List (Port g)) : RewriteRule :=
  let name := g.label ++ (if rest.isEmpty then "/cekFinish" else "/cekStep") ++ toString j
  emitTransfer n g name (child n g j port n.ret) (focus n g (j+1) rest)

def emitResumes (n : Layout) (g : GrammarRule) (j : Nat) (ports : List (Port g)) : List RewriteRule :=
  (ports.tails.zipIdx j).filterMap fun (suffix,i) =>
    match suffix with
    | [] => none
    | p :: rest => some (emitResume n g i p rest)

protected theorem emitResumes_cons (n : Layout) (g : GrammarRule) (j : Nat) (p : Port g) (rest : List (Port g)) :
    emitResumes n g j (p :: rest) = emitResume n g j p rest :: emitResumes n g (j+1) rest := by
  simp only [emitResumes,List.tails_cons,List.zipIdx_cons,List.filterMap_cons]
open Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical (emitResumes_cons)

def emitFrameRows (n : Layout) (g : GrammarRule) : List (Port g) → List RewriteRule
  | [] => []
  | p :: rest => emitEntry n g (p :: rest) :: emitResumes n g 0 (p :: rest)

private theorem entry_match (n : Layout) (g : GrammarRule) (ports : List (Port g)) (sort head : String) :
    (ControlShape.first (n.eval sort) head).admits (emitEntry n g ports).left =
      (g.category == sort && g.label == head) := by
  have category : (n.eval g.category == n.eval sort) = (g.category == sort) := by
    apply Bool.eq_iff_iff.mpr
    simp [Layout.eval]
  simp [emitEntry,emitTransfer,controlRule,whole,Registers.pattern,OperandView.render,ControlShape.admits,
    possibleHead,category]

private theorem entry_not_resume (n : Layout) (g : GrammarRule) (ports : List (Port g)) (sort frame : String) :
    (ControlShape.second (n.ret sort) frame).admits (emitEntry n g ports).left = false := by
  simp [emitEntry,emitTransfer,controlRule,whole,Registers.pattern,OperandView.render,ControlShape.admits,
    Ne.symm (ret_ne_eval n sort g.category)]

private theorem resume_not_entry (n : Layout) (g : GrammarRule) (j : Nat) (port : Port g)
    (rest : List (Port g)) (sort head : String) :
    (ControlShape.first (n.eval sort) head).admits (emitResume n g j port rest).left = false := by
  simp [emitResume,emitTransfer,controlRule,child,Registers.pattern,OperandView.render,ControlShape.admits,
    ret_ne_eval]

private theorem resume_match (n : Layout) (g : GrammarRule) (j : Nat) (port : Port g)
    (rest : List (Port g)) (sort frame : String) :
    (ControlShape.second (n.ret sort) frame).admits (emitResume n g j port rest).left =
      (port.sort == sort && n.frame g.label j == frame) := by
  have category : (n.ret port.sort == n.ret sort) = (port.sort == sort) := by
    apply Bool.eq_iff_iff.mpr
    simp [Layout.ret]
  simp [emitResume,emitTransfer,controlRule,child,Registers.pattern,OperandView.render,ControlShape.admits,
    possibleHead,category]

private theorem no_entry_in_resumes (n : Layout) (g : GrammarRule) (j : Nat) (ports : List (Port g))
    (sort head : String) : (emitResumes n g j ports).filter (fun row =>
      (ControlShape.first (n.eval sort) head).admits row.left) = [] := by
  induction ports generalizing j with
  | nil => rfl
  | cons port rest ih => simp [emitResumes_cons,resume_not_entry,ih]

private theorem no_resume (n : Layout) (g : GrammarRule) (start : Nat) (ports : List (Port g))
    (sort head : String) (j : Nat) (apart : g.label ≠ head ∨ j < start) :
    (emitResumes n g start ports).filter (fun row =>
      (ControlShape.second (n.ret sort) (n.frame head j)).admits row.left) = [] := by
  induction ports generalizing start with
  | nil => rfl
  | cons port rest ih =>
    have different : n.frame g.label start ≠ n.frame head j := by
      intro eq
      obtain ⟨h,i⟩ := frame_injective n eq
      exact apart.elim (fun h' => h' h) (fun lt => (Nat.ne_of_lt lt) i.symm)
    have later : g.label ≠ head ∨ j < start + 1 := apart.imp_right (fun step => by omega)
    simp [emitResumes_cons,resume_match,different,ih _ later]

private theorem resume_at (n : Layout) (g : GrammarRule) (start : Nat) (ports : List (Port g))
    {i : Nat} {port : Port g} (at_ : ports[i]? = some port) :
    (emitResumes n g start ports).filter (fun row =>
      (ControlShape.second (n.ret port.sort) (n.frame g.label (start+i))).admits row.left) =
      [emitResume n g (start+i) port (ports.drop (i+1))] := by
  induction i generalizing start ports with
  | zero =>
    cases ports with
    | nil => simp at at_
    | cons h t =>
      obtain rfl : h = port := Option.some.inj at_
      simp [emitResumes_cons,resume_match,no_resume n g (start+1) t h.sort g.label start (.inr (by omega))]
  | succ i ih =>
    cases ports with
    | nil => simp at at_
    | cons h t =>
      have apart : n.frame g.label start ≠ n.frame g.label (start+(i+1)) := by
        intro eq
        have := (frame_injective n eq).2
        omega
      have later := ih (start+1) t (show t[i]? = some port from at_)
      have stage : start + (i+1) = start+1+i := by omega
      simp only [emitResumes_cons,List.filter_cons,resume_match,beq_eq_false_iff_ne.mpr apart,Bool.and_false,
        Bool.false_eq_true,ite_false,List.drop_succ_cons]
      rw [stage]
      exact later

def frameInventory (n : Layout) (gs : List GrammarRule) (ports : (g : GrammarRule) → List (Port g)) :
    List RewriteRule := gs.flatMap fun g => emitFrameRows n g (ports g)

theorem frameInventory_entry (n : Layout) {gs : List GrammarRule} (ports : (g : GrammarRule) → List (Port g))
    (unique : (gs.map GrammarRule.label).Nodup) {g : GrammarRule} (member : g ∈ gs)
    (active : ports g ≠ []) : (frameInventory n gs ports).filter (fun row =>
      (ControlShape.first (n.eval g.category) g.label).admits row.left) = [emitEntry n g (ports g)] := by
  rw [frameInventory,List.filter_flatMap]
  refine (List.flatMap_congr (fun h inside => ?_)).trans (SourceInventory.flat_at g
    (fun h => [emitEntry n h (ports h)]) gs unique.of_map member)
  by_cases same : h = g
  · subst h
    cases ps : ports g with
    | nil => exact False.elim (active ps)
    | cons port rest => simp [emitFrameRows,entry_match,no_entry_in_resumes]
  · have label : h.label ≠ g.label := fun eq => same (List.inj_on_of_nodup_map unique inside member eq)
    cases ps : ports h with
    | nil => simp [emitFrameRows,same]
    | cons port rest => simp [emitFrameRows,entry_match,label,no_entry_in_resumes,same]

theorem frameInventory_resume (n : Layout) {gs : List GrammarRule} (ports : (g : GrammarRule) → List (Port g))
    (unique : (gs.map GrammarRule.label).Nodup) {g : GrammarRule} (member : g ∈ gs)
    {j : Nat} {port : Port g} (at_ : (ports g)[j]? = some port) :
    (frameInventory n gs ports).filter (fun row =>
      (ControlShape.second (n.ret port.sort) (n.frame g.label j)).admits row.left) =
      [emitResume n g j port ((ports g).drop (j+1))] := by
  rw [frameInventory,List.filter_flatMap]
  let result := [emitResume n g j port ((ports g).drop (j+1))]
  refine (List.flatMap_congr (fun h inside => ?_)).trans (SourceInventory.flat_at g
    (fun _ => result) gs unique.of_map member)
  by_cases same : h = g
  · subst h
    cases ps : ports g with
    | nil => rw [ps] at at_; simp at at_
    | cons first rest =>
      have one := resume_at n g 0 (ports g) at_
      rw [ps] at one
      simpa [emitFrameRows,entry_not_resume,result,ps] using one
  · have label : h.label ≠ g.label := fun eq => same (List.inj_on_of_nodup_map unique inside member eq)
    cases ps : ports h with
    | nil => simp [emitFrameRows,same]
    | cons first rest => simp [emitFrameRows,entry_not_resume,no_resume n h 0 (first::rest) port.sort g.label j (.inl label),same]

/-- Rule groups outside the frame inventory must leave its entry and
resume keys available. Selection includes any wildcard that could match. -/
structure FrameDisjoint (n : Layout) (g : GrammarRule) (ports : List (Port g)) (rows : List RewriteRule) : Prop where
  entry : ports ≠ [] → rows.filter (fun row => (ControlShape.first (n.eval g.category) g.label).admits row.left) = []
  resume : ∀ {i port}, ports[i]? = some port → rows.filter (fun row =>
    (ControlShape.second (n.ret port.sort) (n.frame g.label i)).admits row.left) = []

theorem resumes_iff (n : Layout) (l : LanguageDef.Source) (g : GrammarRule) (start : Nat) (ports : List (Port g)) :
    resumes n l g start ports = true ↔ ∀ i port, ports[i]? = some port →
      transfer l (child n g (start+i) port n.ret) (focus n g (start+i+1) (ports.drop (i+1))) = true := by
  induction ports generalizing start with
  | nil => simp [resumes]
  | cons p rest ih =>
    rw [resumes,Bool.and_eq_true,ih]
    have stage (i : Nat) : start + 1 + i = start + (i+1) := by omega
    constructor
    · rintro ⟨first,later⟩ (i | i) port where_
      · obtain rfl : p = port := Option.some.inj where_
        exact first
      · simpa only [Nat.succ_eq_add_one,stage,List.drop_succ_cons] using
          later i port (show rest[i]? = some port from where_)
    · intro checked
      refine ⟨checked 0 p rfl,fun i port where_ => ?_⟩
      simpa only [stage,List.drop_succ_cons] using checked (i+1) port where_

/-- Source-declared visits generate the complete selected entry and resume
rows, under the explicit disjointness condition for adjacent rule groups. -/
theorem frameInventory_checks {n : Layout} {gs : List GrammarRule} (ports : (g : GrammarRule) → List (Port g))
    (unique : (gs.map GrammarRule.label).Nodup) {g : GrammarRule} (member : g ∈ gs)
    {l : LanguageDef.Source} {before after_ : List RewriteRule} (rows : l.rewrites = before ++ frameInventory n gs ports ++ after_)
    (left : FrameDisjoint n g (ports g) before) (right : FrameDisjoint n g (ports g) after_) :
    ((ports g ≠ [] → entry n l g (ports g) = true) ∧ resumes n l g 0 (ports g) = true) := by
  constructor
  · intro active
    apply emitTransfer_select (g := g) (g.label ++ "/cekFocus")
    rw [rows,List.filter_append,List.filter_append]
    rw [show (whole (n.eval g.category) g n.forbidden).shape = ControlShape.first (n.eval g.category) g.label from rfl]
    simp [frameInventory_entry n ports unique member active,left.entry active,right.entry active,emitEntry]
  · apply (resumes_iff n l g 0 (ports g)).mpr
    intro j port seen
    let rest := (ports g).drop (j+1)
    let name := g.label ++ (if rest.isEmpty then "/cekFinish" else "/cekStep") ++ toString j
    simp only [Nat.zero_add]
    apply emitTransfer_select (g := g) name
    rw [rows,List.filter_append,List.filter_append]
    let keeps : RewriteRule → Bool := fun row => (ControlShape.second (n.ret port.sort) (n.frame g.label j)).admits row.left
    change (before.filter keeps ++ (frameInventory n gs ports).filter keeps) ++ after_.filter keeps =
      [emitResume n g j port rest]
    rw [show before.filter keeps = [] from left.resume seen,show after_.filter keeps = [] from right.resume seen]
    simpa [keeps,rest] using frameInventory_resume n ports unique member seen

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
