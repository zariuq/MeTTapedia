module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSetStore
import all Mettapedia.GSLT.Compilation.EvaluationLocalWordSetStore
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
/-! # Exact frame transitions on native Transform atoms

The independent field operation selects an operand of the input vector,
saves a hole there, and refills it on return. A returning child supplies
the current budget and history. The saved frame supplies its parent mode,
field, remaining instructions, siblings and parent stack.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.PortRules
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Frames (substitute substitute_form)
open Publication (form)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)

def frame (m f parent rest k : Atom) := form "w-frame" [m,f,parent,rest,k]
def cons (hd tl : Atom) := form "cell" [hd,tl]
def wordField (g : GrammarRule) (i : Fin g.params.length) := str (g.params.get i).bodyName

inductive Operates (g : GrammarRule) (i : Fin g.params.length) : Action → Atom → Atom → Prop where
  | push (xs : List Atom) (m rest k fuel history sub child : Atom) (arity : xs.length = g.params.length)
      (port : xs[i.val]? = some (wrap (g.params.get i) child)) :
      Operates g i .push
        (state m (object g.label xs) (cons (form "visit" [sub,wordField g i]) rest) k fuel history)
        (form "w-eval" [sub,child,frame m (wordField g i) (object g.label (xs.set i.val (.symbol "hole"))) rest k,fuel,history])
  | pop (xs : List Atom) (m rest k fuel history value : Atom) (arity : xs.length = g.params.length)
      (hole : xs[i.val]? = some (.symbol "hole")) :
      Operates g i .pop
        (form "w-ret" [value,frame m (wordField g i) (object g.label xs) rest k,fuel,history])
        (state m (object g.label (xs.set i.val (wrap (g.params.get i) value))) rest k fuel history)
  | guardField (xs : List Atom) (m rest k fuel history child pol expected visit : Atom)
      (arity : xs.length = g.params.length) (port : xs[i.val]? = some (wrap (g.params.get i) child)) :
      Operates g i .guardField
        (state m (object g.label xs) (cons (form "w-guard" [pol,wordField g i,expected,visit]) rest) k fuel history)
        (form "w-test" [child,expected,pol,
          state m (object g.label xs) (cons visit rest) k fuel history,state m (object g.label xs) rest k fuel history])

private theorem substitute_str (σ : String → Atom) (x : String) : substitute σ (str x) = str x := by
  simp [substitute,str]

private theorem substitute_cells (σ : String → Atom) (xs : List Atom) :
    substitute σ (cells xs) = cells (xs.map (substitute σ)) := by
  induction xs with
  | nil => exact Frames.substitute_symbol ..
  | cons x xs ih =>
    change substitute σ (form "cell" [x,cells xs]) = form "cell" [substitute σ x,cells (xs.map (substitute σ))]
    simp [ih]

private theorem substitute_filled (σ : String → Atom) (g : GrammarRule) (i : Fin g.params.length)
    (siblings : Nat → Atom) (v : Atom) :
    substitute σ (filled g i siblings v) = filled g i (fun j => substitute σ (siblings j)) (substitute σ v) := by
  simp only [filled,object,substitute_form,List.map_cons,List.map_nil,substitute_str,substitute_cells,List.map_map]
  apply congrArg (fun ys => form "ap" [str g.label,cells ys])
  apply List.map_congr_left
  intro j _
  by_cases eq : j = i <;> simp [eq]

private theorem substitute_wrap (σ : String → Atom) (p : TermParam) (v : Atom) :
    substitute σ (wrap p v) = wrap p (substitute σ v) := by cases p <;> simp [wrap]

theorem ground_schema (a : Action) (g : GrammarRule) (ordinal : Nat) (i : Fin g.params.length) (σ : String → Atom) :
    substitute σ (schema a g ordinal i) = transfer (a.label ordinal i.val) (inputsOutputs a g i (registers σ)) := by
  cases a <;> simp [schema,inputsOutputs,transfer,registers,state,substitute_filled,substitute_wrap,substitute_str]

private def assign (d : Data) (k : String) : Atom := match k.toNat? with
  | some i => d.sibling i
  | none => match k with
    | "mode" => d.mode | "stack" => d.stack | "remaining" => d.rest | "fuel" => d.fuel | "history" => d.history
    | "child" => d.child | "value" => d.value | "subsidiary" => d.subsidiary
    | "expected" => d.expected | "polarity" => d.polarity | _ => d.visit

private theorem assign_num (d : Data) (k : Nat) : assign d (toString k) = d.sibling k := by
  change assign d k.repr = _
  simp [assign,Nat.toNat?_repr]

private theorem registers_assign (d : Data) : registers (assign d) = d := by
  cases d
  simp only [registers,assign_num]
  have literal (k : String) (mem : k ∈ ["mode","remaining","stack","fuel","history","child","value","subsidiary","expected","polarity","visit"]) :
      k.toNat? = none := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide_cbv
  simp (disch := decide) [assign,literal]

private def vector (n : Nat) (f : Nat → Atom) := (List.finRange n).map (fun i => f i.val)

private theorem filled_set (g : GrammarRule) (i : Fin g.params.length) (f : Nat → Atom) (v : Atom) :
    filled g i f v = object g.label ((vector g.params.length f).set i.val v) := by
  apply congrArg (object g.label)
  apply List.ext_getElem (by simp [vector])
  intro j hj bound
  simp only [List.getElem_map,List.getElem_finRange,List.getElem_set,vector]
  by_cases eq : i.val = j
  · subst j; simp
  · simp [eq,Fin.ext_iff,Ne.symm eq]

private theorem vector_get (xs : List Atom) : vector xs.length (fun j => xs[j]?.getD (.symbol "nil")) = xs := by
  apply List.ext_getElem (by simp [vector])
  intro j _ hj
  simp [vector]

private theorem set_restore {xs : List Atom} {i v} (same : xs[i]? = some v) : xs.set i v = xs := by
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp same
  simp

private theorem cases_data (a : Action) (g : GrammarRule) (i : Fin g.params.length) (d : Data) :
    Operates g i a (inputsOutputs a g i d).1 (inputsOutputs a g i d).2 := by
  let xs := vector g.params.length d.sibling
  have arity : xs.length = g.params.length := by simp [xs,vector]
  have lt : i.val < xs.length := by rw [arity]; exact i.isLt
  cases a with
  | push =>
    simpa [inputsOutputs,filled_set,xs,cons,state,frame,wordField] using
      Operates.push (g := g) (i := i) (xs.set i.val (wrap (g.params.get i) d.child)) d.mode d.rest d.stack d.fuel
        d.history d.subsidiary d.child (by simpa using arity) (List.getElem?_set_self lt)
  | pop =>
    simpa [inputsOutputs,filled_set,xs,state,frame,wordField] using
      Operates.pop (g := g) (i := i) (xs.set i.val (.symbol "hole")) d.mode d.rest d.stack d.fuel d.history
        d.value (by simpa using arity) (List.getElem?_set_self lt)
  | guardField =>
    simpa [inputsOutputs,filled_set,xs,cons,state,wordField] using
      Operates.guardField (g := g) (i := i) (xs.set i.val (wrap (g.params.get i) d.child)) d.mode d.rest d.stack
        d.fuel d.history d.child d.polarity d.expected d.visit (by simpa using arity) (List.getElem?_set_self lt)

private theorem data_of_operation {g : GrammarRule} {i : Fin g.params.length} {a before after_}
    (h : Operates g i a before after_) : ∃ d, inputsOutputs a g i d = (before,after_) := by
  cases h with
  | push xs m rest k f w sub child arity at_ =>
    refine ⟨⟨m,rest,k,f,w,child,child,sub,child,child,child,fun j => xs[j]?.getD (.symbol "nil")⟩,?_⟩
    simp only [inputsOutputs,filled_set,←arity,vector_get,set_restore at_,cons,state,frame,wordField]
  | pop xs m rest k f w v arity at_ =>
    refine ⟨⟨m,rest,k,f,w,v,v,v,v,v,v,fun j => xs[j]?.getD (.symbol "nil")⟩,?_⟩
    simp [inputsOutputs,filled_set,←arity,vector_get,set_restore at_,state,frame,wordField]
  | guardField xs m rest k f w child pol target visit arity at_ =>
    refine ⟨⟨m,rest,k,f,w,child,child,child,target,pol,visit,fun j => xs[j]?.getD (.symbol "nil")⟩,?_⟩
    simp only [inputsOutputs,filled_set,←arity,vector_get,set_restore at_,cons,state,wordField]

/-- Joint input/output matching against the emitted rule is exactly one
selection or replacement in the corresponding argument vector. -/
theorem schema_iff (a : Action) (g : GrammarRule) (ordinal : Nat) (i : Fin g.params.length) (x y : Atom) :
    (∃ σ, substitute σ (schema a g ordinal i) = transfer (a.label ordinal i.val) (x,y)) ↔ Operates g i a x y := by
  constructor
  · rintro ⟨σ,hit⟩
    rw [ground_schema] at hit
    have parts : (inputsOutputs a g i (registers σ)).1 = x ∧ (inputsOutputs a g i (registers σ)).2 = y := by
      simpa [transfer,form] using hit
    rw [←parts.1,←parts.2]
    exact cases_data ..
  · intro step
    obtain ⟨d,hit⟩ := data_of_operation step
    exact ⟨assign d,by rw [ground_schema,registers_assign,hit]⟩

private def unCells : Atom → Option (List Atom)
  | .symbol "nil" => some []
  | .expression [.symbol "cell",a,more] => (unCells more).map (a :: ·)
  | _ => none
termination_by a => sizeOf a

private theorem cells_back (xs : List Atom) : unCells (cells xs) = some xs := by
  induction xs with
  | nil => change unCells (.symbol "nil") = some []; simp [unCells]
  | cons x xs ih =>
    change unCells (.expression [.symbol "cell",x,cells xs]) = _
    rw [unCells,ih]; rfl

theorem object_injective (head : String) : Function.Injective (object head) := by
  intro xs ys eq
  have packed : cells xs = cells ys := by simpa [object,form] using eq
  exact Option.some.inj (by simpa only [cells_back] using congrArg unCells packed)

private theorem unwrap_unique (p : TermParam) : Function.Injective (wrap p) := by
  cases p <;> intro x y eq <;> simpa [wrap,form] using eq

private theorem same_output {g i a x z y v} (one : Operates g i a x y) (two : Operates g i a z v) (eq : x = z) : y = v := by
  have objects {u v} : object g.label u = object g.label v ↔ u = v := (object_injective g.label).eq_iff
  have wraps : Function.Injective (wrap (g.params.get i)) := unwrap_unique _
  cases one <;> cases two <;>
    simp only [state,cons,frame,form,Atom.expression.injEq,List.cons.injEq,true_and,and_true,objects] at eq <;>
    grind [Function.Injective]

theorem Operates.deterministic {g i a x y v} (one : Operates g i a x y) (two : Operates g i a x v) : y = v :=
  same_output one two rfl

private theorem in_expected (p : Program) (a : Action) {g ordinal} (found : p.presentation.terms[ordinal]? = some g)
    (i : Fin g.params.length) : schema a g ordinal i ∈ Frames.expected p := by
  apply List.mem_flatMap.mpr
  refine ⟨(g,ordinal),List.mk_mem_zipIdx_iff_getElem?.mpr found,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,List.mem_map_of_mem ?_⟩
  cases a <;> simp

/-- This predicate carries an actual ground firing of the parsed program.
All three fields of the receipt refer to that one physical instruction. -/
def Licensed (code : List Atom) (label : String) (x y : Atom) :=
  ∃ f : SetExecution.Firing code, f.command = transfer label (x,y) ∧ f.reads = [x] ∧ f.made = y

theorem installed_iff {p n text} (image : Frames.Inspected p n text) (a : Action) {g ordinal}
    (found : p.presentation.terms[ordinal]? = some g) (i : Fin g.params.length) (x y : Atom) :
    Licensed image.rows (a.label ordinal i.val) x y ↔
      Operates g i a x y ∧ isGroundAtom x = true ∧ isGroundAtom y = true := by
  obtain ⟨generated,built,_⟩ := (Frames.checkComplete_iff ..).mp image.complete
  have available : schema a g ordinal i ∈ generated := by
    cases guest : Guest.Wire.rules n with
    | none => simp [Frames.completeProgram,guest,bind,Option.bind] at built
    | some extra =>
      obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,guest,bind,Option.bind,pure] using built)
      simp [in_expected p a found i]
  have matching := image.named_instance built available (fun σ => by rw [ground_schema]; rfl)
    (cmd := transfer (a.label ordinal i.val) (x,y)) (by rfl)
  have grounds : isGroundAtom (transfer (a.label ordinal i.val) (x,y)) = true ↔
      isGroundAtom x = true ∧ isGroundAtom y = true := by simp [transfer,form,isGroundAtom,isGroundAtom.isGroundList]
  constructor
  · rintro ⟨f,eq,_,_⟩
    exact ⟨(schema_iff ..).mp (matching.mp (eq ▸ f.present)),grounds.mp (eq ▸ f.ground)⟩
  · rintro ⟨edge,xGround,yGround⟩
    let f : SetExecution.Firing image.rows := {
      command := transfer (a.label ordinal i.val) (x,y)
      present := matching.mpr ((schema_iff ..).mpr edge)
      ground := grounds.mpr ⟨xGround,yGround⟩
      reads := [x]
      made := y
      instruction := .transfer (a.label ordinal i.val) [x] y }
    exact ⟨f,rfl,rfl,rfl⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.PortRules
