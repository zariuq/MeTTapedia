module

public import Mettapedia.GSLT.LanguageDef.EquationSubstitution
public import Mettapedia.GSLT.LanguageDef.InferenceExtraction
public import Mettapedia.GSLT.LanguageDef.WellSortedFillInversion
public import Mettapedia.GSLT.Compilation.EvaluationSortedProfile
public import Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel

/-! # The sort of a suspended hole and its checked replacement

A frame's original typed constructor witnesses its sibling spine. The active
parameter is recovered from the authored grammar at the number of preceding
operands. Replacing just that operand reuses the two sibling derivations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Mettapedia.Machines.Refocusing (State Context)
open LanguageDef.WellSorted
open LanguageDef.InferenceExtraction (findConstructor?)
open BindingExecution (Object)
open StrictExecution (Node Frames Sig stack)

theorem constructor_found {m : Machine} {g : GrammarRule} (inLang : g ∈ m.language.terms) :
    findConstructor? m.language g.label = some g := by
  unfold findConstructor?
  cases h : m.language.terms.find? (fun row => row.label == g.label) with
  | none => exact ((List.find?_eq_none.mp h) g inLang (by simp)).elim
  | some other =>
    have test : (other.label == g.label) = true := List.find?_some (p := fun row : GrammarRule => row.label == g.label) h
    have label := eq_of_beq test
    rw [List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil m.language m.admitted.valid)
      (List.mem_of_find?_eq_some h) inLang label]

/-- At the root only the declared root sort is available. With a frame its
selected operand is read at the declared inner sort. A failed constructor or
slot lookup is excluded by the checked frame invariant below. -/
def holeSort (m : Machine) (root : String) : {i : (Sig m).Kind} → Frames m i → String
  | _, .nil => root
  | _, .cons _ f => ((findConstructor? m.language f.1.con).map (fun g => argumentSort g f.1.before.length)).getD root

theorem hole_cons {m : Machine} (root : String) {i j : (Sig m).Kind} (tail : Frames m i)
    (f : (Sig m).Frame i j) {g : GrammarRule} (inLang : g ∈ m.language.terms) (head : f.1.con = g.label) :
    holeSort m root (tail.cons f) = argumentSort g f.1.before.length := by
  simp [holeSort,head,constructor_found inLang]

def wire (m : Machine) (n : Layout) (root : String) : Node m → Pattern
  | .scanning (.eval t ctx) => .apply (n.eval (holeSort m root ctx)) [t,stack m n root ctx]
  | .scanning (.ret v ctx) => .apply (n.ret (holeSort m root ctx)) [v.1,stack m n root ctx]
  | .ready ctx r => .apply (n.reduce (holeSort m root ctx)) [r.1,stack m n root ctx]
  | .done v => value n root v.1

def rendering (m : Machine) (n : Layout) (root : String) : StrictExecution.Rendering m n root where
  wire := wire m n root
  loaded := fun _ => rfl
  finished := fun _ => rfl
  terminal := by
    intro q t eq
    cases q with
    | scanning s =>
      cases s <;>
        have impossible := congrArg (fun p : Pattern => match p with | .apply _ xs => xs.length | _ => 0) eq <;>
        (change (1 : Nat) = 2 at impossible; omega)
    | ready ctx r =>
      have impossible := congrArg (fun p : Pattern => match p with | .apply _ xs => xs.length | _ => 0) eq
      change (1 : Nat) = 2 at impossible
      omega
    | done v => exact ⟨v,rfl,by simpa [value,wire] using eq⟩

private theorem slot_param {g : GrammarRule} {inner : String} {i : Nat} (h : StrictExecution.slotCheck g inner i = true) :
    ∃ name, g.params[i]? = some (.simple name (.base inner)) := by
  unfold StrictExecution.slotCheck at h
  split at h
  · rename_i name sort found
    obtain rfl := eq_of_beq h
    exact ⟨_,found⟩
  · contradiction

/-- Split the actual guest typing derivation at a strict operand. The
sort of the result can differ from the sort selected for the hole. -/
theorem split_at_language {l : LanguageDef.Source} (valid : l.validate = []) {g : GrammarRule} (inLang : g ∈ l.terms)
    {f : Declaration.Slot TermView.ofPattern} (head : f.con = g.label) (inner : String)
    (slot : StrictExecution.slotCheck g inner f.before.length = true) {x : Pattern}
    (whole : Object l g.category (f.plug x)) :
    Object l inner x ∧ ∀ v, Object l inner v → Object l g.category (f.plug v) := by
  obtain ⟨name,found⟩ := slot_param slot
  obtain ⟨typed,canonical,obj,scopeOK⟩ := whole
  change HasType l _ [] (.apply f.con (f.before ++ x :: f.after)) (.base g.category) at typed
  have children : ∀ t ∈ f.before ++ x :: f.after, BindingExecution.objectForm t :=
    BindingExecution.forms.mp ⟨canonical,obj,scopeOK⟩
  rw [head] at typed
  generalize eqName : g.label = label at typed
  generalize eqSort : g.category = resultSort at typed
  cases typed with
  | @constructor _ choice _ member ordinary args =>
    have same := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid)
      inLang member eqName
    subst choice
    obtain ⟨pre,param,post,expected,parts,len,left,_,result,child,right⟩ := args.append_cons_split
    have atPos : g.params[f.before.length]? = some param := by
      rw [parts,←len,List.getElem?_append_right (by omega)]
      simp
    cases Option.some.inj (atPos.symm.trans found)
    cases Option.some.inj result
    refine ⟨⟨child,children _ (List.mem_append_right _ List.mem_cons_self)⟩,?_⟩
    intro v well
    have represented : ArgumentsHaveTypes l FreeTypeContext.empty [] (f.before ++ v :: f.after) g.params := by
      rw [parts]
      exact left.append (.cons trivial rfl well.1 right)
    have forms := (BindingExecution.forms (xs := f.before ++ v :: f.after)).mpr (fun t mem => by
      rcases List.mem_append.mp mem with first | second
      · exact children t (List.mem_append_left _ first)
      · rcases List.mem_cons.mp second with rfl | later
        · exact well.2
        · exact children t (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
    change Object l g.category (.apply f.con (f.before ++ v :: f.after))
    rw [head]
    exact ⟨.constructor inLang ordinary represented,forms⟩

theorem split_at {m : Machine} {g : GrammarRule} (inLang : g ∈ m.language.terms)
    {f : Declaration.Slot TermView.ofPattern} (head : f.con = g.label) (inner : String)
    (slot : StrictExecution.slotCheck g inner f.before.length = true) {x : Pattern}
    (whole : Object m.language g.category (f.plug x)) :
    Object m.language inner x ∧ ∀ v, Object m.language inner v → Object m.language g.category (f.plug v) :=
  split_at_language m.admitted.valid inLang head inner slot whole

/-- Evidence kept for the actual suspended frame. A typed original
application records the sibling typings before the focus was changed. -/
def FrameTyped (m : Machine) (outer : String) (f : Declaration.Slot TermView.ofPattern) : Prop :=
  ∃ g ∈ m.language.terms, g.category = outer ∧ f.con = g.label ∧ ordinaryParams g = true ∧
    ∃ x, Object m.language outer (f.plug x)

def StackTyped (m : Machine) (root : String) : {i : (Sig m).Kind} → Frames m i → Prop
  | _, .nil => True
  | _, .cons tail f => StackTyped m root tail ∧ FrameTyped m (holeSort m root tail) f.1

def Typed (m : Machine) (root : String) : Node m → Prop
  | .scanning (.eval t ctx) => StackTyped m root ctx ∧ Object m.language (holeSort m root ctx) t
  | .scanning (.ret v ctx) => StackTyped m root ctx ∧ Object m.language (holeSort m root ctx) v.1
  | .ready ctx r => StackTyped m root ctx ∧ Object m.language (holeSort m root ctx) r.1
  | .done v => Object m.language root v.1

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
