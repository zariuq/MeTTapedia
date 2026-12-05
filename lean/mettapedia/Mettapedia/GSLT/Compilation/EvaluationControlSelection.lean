import Mettapedia.GSLT.Compilation.EvaluationArrowValue

/-! # Inverting a generated control step by a checked constructor shape

Eval and Reduce expose the guest constructor in their first operand. Apply
exposes the continuation constructor in its second operand. Inspecting these
two labels can exclude competing rules without deciding a metavariable
match or invoking a relation provider. A wildcard remains a possible match.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

inductive ControlShape where
  | first (control guest : String)
  | second (control frame : String)

def ControlShape.input (shape : ControlShape) (fields : List Pattern) (other : Pattern) : Pattern :=
  match shape with
  | .first control guest => .apply control [.apply guest fields,other]
  | .second control frame => .apply control [other,.apply frame fields]

def possibleHead (head : String) : Pattern → Bool
  | .fvar _ => true
  | .apply l _ => l == head
  | _ => false

def ControlShape.admits (shape : ControlShape) : Pattern → Bool
  | .fvar _ => true
  | .apply l [a,b] =>
    match shape with
    | .first ctrl head => l == ctrl && possibleHead head a
    | .second ctrl head => l == ctrl && possibleHead head b
  | _ => false

private theorem outer_match {p : Pattern} {eqv : Pattern → Pattern → Bool} {read : OccurrenceReading}
    {path : List Nat} {depth : Nat} {head : String} {xs : List Pattern} {b : Bindings}
    (hit : b ∈ matchPatternReading eqv read path depth p (.apply head xs)) :
    (∃ x, p = .fvar x) ∨ ∃ ps, p = .apply head ps ∧ ps.length = xs.length ∧
      b ∈ matchArgsReading eqv read path depth 0 ps xs := by
  cases p with
  | fvar x => exact .inl ⟨x,rfl⟩
  | apply label ps =>
    simp only [matchPatternReading] at hit
    split at hit
    · obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp ‹(_ && _) = true›
      obtain rfl : label = head := eq_of_beq eq
      exact .inr ⟨_,rfl,eq_of_beq h,hit⟩
    · cases hit
  | _ => simp [matchPatternReading] at hit

private theorem possible_of_match {p : Pattern} {eqv : Pattern → Pattern → Bool} {read : OccurrenceReading}
    {path : List Nat} {depth : Nat} {head : String} {xs : List Pattern} {b : Bindings}
    (hit : b ∈ matchPatternReading eqv read path depth p (.apply head xs)) : possibleHead head p = true := by
  rcases outer_match hit with ⟨x,rfl⟩ | ⟨ps,rfl,_,_⟩ <;> simp [possibleHead]

theorem possibleHead_of_matchRule {r : RewriteRule} {head : String} {xs : List Pattern} {b : Bindings}
    (hit : b ∈ matchRule r (.apply head xs)) : possibleHead head r.left = true :=
  possible_of_match hit

private theorem splitArgs {a b x y : Pattern} {eqv : Pattern → Pattern → Bool} {read : OccurrenceReading}
    {path : List Nat} {depth i : Nat} {bs : Bindings}
    (hit : bs ∈ matchArgsReading eqv read path depth i [a,b] [x,y]) :
    (∃ bx, bx ∈ matchPatternReading eqv read (path ++ [i]) depth a x) ∧
    (∃ by_, by_ ∈ matchPatternReading eqv read (path ++ [i+1]) depth b y) := by
  simp only [matchArgsReading,List.mem_flatMap,List.mem_filterMap] at hit
  obtain ⟨bx,left,_,⟨by_,right,_⟩,_⟩ := hit
  exact ⟨⟨_,left⟩,⟨by_,right⟩⟩

theorem ControlShape.admits_of_match (shape : ControlShape) (rule : RewriteRule) (xs : List Pattern) (other : Pattern)
    {bs : Bindings} (hit : bs ∈ matchRule rule (shape.input xs other)) : shape.admits rule.left = true := by
  cases shape with
  | first ctrl head =>
    change bs ∈ matchPatternReading _ _ [] 0 rule.left (.apply ctrl [.apply head xs,other]) at hit
    rcases outer_match hit with ⟨v,h⟩ | ⟨ps,h,len,arguments⟩
    · simp [h,ControlShape.admits]
    · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
      obtain ⟨_,one⟩ := (splitArgs arguments).1
      simp [h,ControlShape.admits,possible_of_match one]
  | second ctrl head =>
    change bs ∈ matchPatternReading _ _ [] 0 rule.left (.apply ctrl [other,.apply head xs]) at hit
    rcases outer_match hit with ⟨v,h⟩ | ⟨ps,h,len,arguments⟩
    · simp [h,ControlShape.admits]
    · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
      obtain ⟨_,one⟩ := (splitArgs arguments).2
      simp [h,ControlShape.admits,possible_of_match one]

/-- Every wildcard and every compatible constructor prefix stays in the
candidate list. Only a singleton, premise-free result is certified. -/
def ControlShape.select? (shape : ControlShape) (l : LanguageDef) : Option RewriteRule :=
  match l.rewrites.filter (fun r => shape.admits r.left) with
  | [r] => if r.premises.isEmpty then some r else none
  | _ => none

private theorem ControlShape.sole {q : ControlShape} {l : LanguageDef} {r : RewriteRule}
    (sel : q.select? l = some r) :
    l.rewrites.filter (fun row => q.admits row.left) = [r] ∧ r.premises = [] := by
  unfold select? at sel
  split at sel
  · split at sel
    · cases sel; exact ⟨‹_ = [_]›,List.isEmpty_iff.mp ‹_›⟩
    · contradiction
  · contradiction

/-- This is inversion for the entire reference step of the actual language,
including competitors with declared binders and competitors with premises. -/
theorem ControlShape.step_iff {q : ControlShape} {l : LanguageDef} {r : RewriteRule}
    (sel : q.select? l = some r) (env : RelationEnv) (xs : List Pattern) (other out : Pattern) :
    Step env l (q.input xs other) out ↔ Fires r (q.input xs other) out := by
  obtain ⟨rows,emp⟩ := q.sole sel
  constructor
  · rintro ⟨_,valid⟩
    cases valid with
    | rule found matched passed reduced =>
      rename_i i row initial final ws
      have mem : row ∈ l.rewrites.filter (fun x => q.admits x.left) := List.mem_filter.mpr
        ⟨List.mem_iff_getElem?.mpr ⟨i,found⟩,q.admits_of_match _ _ _ matched⟩
      rw [rows,List.mem_singleton] at mem
      subst row
      rw [emp] at passed; cases passed
      exact ⟨emp,_,matched,reduced⟩
  · intro fired
    apply fired.step
    exact List.mem_of_mem_filter (by rw [rows]; exact List.mem_singleton_self _)

def OperandView.shape {arity : Nat} {avoid : List String} : OperandView arity avoid → ControlShape
  | .whole control head => .first control head
  | .focused control frame _ => .second control frame

/-- Certify the unique candidate in an actual read language against an
ordered operand layout and its proposed next layout. The rule's inferred
type context may differ from the raw control schema. -/
def selectsLayout {arity : Nat} {avoid : List String} (l : LanguageDef) (name : String) (s t : OperandView arity avoid) : Bool :=
  (s.shape.select? l).any (fun r => {r with typeContext := []} == controlRule name [] s.schema t.schema)

/-- The complete language step, for every input operand and continuation
and arbitrary proposed output. The certificate checks only constructor
shapes and rule syntax. -/
theorem step_layout_iff {arity : Nat} {avoid : List String} {l : LanguageDef} {name : String} {s t : OperandView arity avoid}
    (checked : selectsLayout l name s t = true) (env : RelationEnv) (args : Fin arity → Pattern)
    (k out : Pattern) :
    Step env l (s.render args k) out ↔ out = t.render args k := by
  cases h : s.shape.select? l with
  | none => simp [selectsLayout,h] at checked
  | some r =>
    have eq : {r with typeContext := []} = controlRule name [] s.schema t.schema := by
      simpa [selectsLayout,h] using checked
    have only : Step env l (s.render args k) out ↔ Fires r (s.render args k) out := by
      cases s with
      | whole control head => exact (ControlShape.first control head).step_iff h env (List.ofFn args) k out
      | focused control frame pos =>
        exact (ControlShape.second control frame).step_iff h env ((List.ofFn args).eraseIdx pos ++ [k]) (args pos) out
    rw [only,←fires_ignores_context r,eq]
    exact layout_fires_iff s t name [] args k out

/-- At a certified Eval input the independent semantic inspection gives
the unique whole-program successor. -/
theorem step_focus_iff (n : Layout) (spec : Mettapedia.GSLT.Control.AuthoredEvaluation.Spec)
    (g : GrammarRule) (p : OperandSlot) (rest : List Nat) (active : g.label ∉ spec.values)
    (order : spec.order g.label = p.index :: rest) (read : readSlot g p.index = .ok p)
    (fits : p.index < g.params.length) {l : LanguageDef}
    (checked : selectsLayout l (n.stem ++ "Focus_" ++ g.label) (whole (n.eval g.category) g n.forbidden)
      (atSlot n (n.eval p.sort) g 0 p fits) = true)
    (env : RelationEnv) (args : Fin g.params.length → Pattern) (k out : Pattern) :
    Step env l ((whole (n.eval g.category) g n.forbidden).render args k) out ↔
      renderDecision n spec g k (spec.declaration.inspect () (.apply g.label (List.ofFn args))) = some out := by
  rw [step_layout_iff checked,inspect_focus n spec g args k active p rest order read fits]
  exact ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩

private theorem hole_at (spec : Mettapedia.GSLT.Control.AuthoredEvaluation.Spec)
    (g : GrammarRule) (f : spec.declaration.signature.Frame () ()) (p : OperandSlot)
    (head : f.1.con = g.label) (here : (spec.order g.label)[f.1.index]? = some p.index) :
    p.index = f.1.before.length := by
  have pos := f.2.1
  change (spec.order f.1.con)[f.1.index]? = some f.1.before.length at pos
  rw [head,here] at pos
  exact Option.some.inj pos

/-- An arbitrary returning value fills its licensed frame. With the
certified physical layouts, the complete Step relation resumes precisely
as the source declaration does at the next position. -/
theorem step_advance_iff (n : Layout) (spec : Mettapedia.GSLT.Control.AuthoredEvaluation.Spec)
    (wf : spec.declaration.WellFormed) (g : GrammarRule) (f : spec.declaration.signature.Frame () ())
    (v : spec.declaration.signature.Value ()) (p q : OperandSlot) (head : f.1.con = g.label)
    (here : (spec.order g.label)[f.1.index]? = some p.index)
    (next : (spec.order g.label)[f.1.index+1]? = some q.index) (read : readSlot g q.index = .ok q)
    (hp : p.index < g.params.length) (hq : q.index < g.params.length) {l : LanguageDef}
    (checked : selectsLayout l (n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString f.1.index)
      (atSlot n (n.ret p.sort) g f.1.index p hp) (atSlot n (n.eval q.sort) g (f.1.index+1) q hq) = true)
    (env : RelationEnv) (args : Fin g.params.length → Pattern) (k out : Pattern)
    (full : List.ofFn args = f.1.before ++ v.1 :: f.1.after) :
    Step env l (.apply (n.ret p.sort) [v.1,packFrame n g.label f.1.index (f.1.before ++ f.1.after) k]) out ↔
      renderDecision n spec g k (spec.declaration.resume wf f v) = some out := by
  have inside : q.index < (f.1.before ++ v.1 :: f.1.after).length := by rw [←full,List.length_ofFn]; exact hq
  rw [←returning_layout n spec g f v k p hp args full (hole_at spec g f p head here),
    step_layout_iff checked,resume_next n spec wf g f v k head q next read inside,atSlot_render _ _ _ _ _ _ full]
  exact ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩

theorem step_finish_iff (n : Layout) (spec : Mettapedia.GSLT.Control.AuthoredEvaluation.Spec)
    (wf : spec.declaration.WellFormed) (g : GrammarRule) (f : spec.declaration.signature.Frame () ())
    (v : spec.declaration.signature.Value ()) (p : OperandSlot) (head : f.1.con = g.label)
    (here : (spec.order g.label)[f.1.index]? = some p.index) (last : (spec.order g.label)[f.1.index+1]? = none)
    (hp : p.index < g.params.length) {l : LanguageDef}
    (checked : selectsLayout l (n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString f.1.index)
      (atSlot n (n.ret p.sort) g f.1.index p hp) (whole (n.reduce g.category) g n.forbidden) = true)
    (env : RelationEnv) (args : Fin g.params.length → Pattern) (k out : Pattern)
    (full : List.ofFn args = f.1.before ++ v.1 :: f.1.after) :
    Step env l (.apply (n.ret p.sort) [v.1,packFrame n g.label f.1.index (f.1.before ++ f.1.after) k]) out ↔
      renderDecision n spec g k (spec.declaration.resume wf f v) = some out := by
  rw [←returning_layout n spec g f v k p hp args full (hole_at spec g f p head here),
    step_layout_iff checked,resume_last n spec wf g f v k head last]
  have rebuilt : (whole (n.reduce g.category) g n.forbidden).render args k = .apply (n.reduce g.category) [f.1.plug v.1,k] := by
    simp [whole,OperandView.render,Mettapedia.GSLT.Control.Declaration.Slot.plug,
      Mettapedia.GSLT.Control.TermView.ofPattern,head,full]
  rw [rebuilt]
  exact ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩

/-- The selected eta-expanded value rule covers every well-sorted input
of a validated unary abstraction constructor. The result characterizes all
steps of the whole module from this initialized control shape. -/
theorem step_arrow_iff {n : Layout} {sort head : String} {l : LanguageDef} {r : RewriteRule}
    (sel : (ControlShape.first (n.eval sort) head).select? l = some r)
    (read : readsArrowValue n sort head r = true) (valid : l.validate = [])
    {g : GrammarRule} (member : g ∈ l.terms) {binder : Option String} {name : String} {ty : TypeExpr}
    (params : g.params = [.abstractionNamed binder name ty]) (label : g.label = head)
    {free : Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext} {bound : List TypeExpr}
    {arg : Pattern} {result : TypeExpr}
    (typed : Mettapedia.GSLT.LanguageDef.WellSorted.HasType l free bound (.apply head [arg]) result)
    (env : RelationEnv) (k out : Pattern) :
    Step env l (.apply (n.eval sort) [.apply head [arg],k]) out ↔ out = .apply (n.ret sort) [.apply head [arg],k] := by
  obtain ⟨body,rfl⟩ := (LanguageDef.WellSorted.matchesParameterRepresentation_abstractionNamed_iff ..).mp
    (typed_arrow_argument valid member params label typed)
  exact ((ControlShape.first (n.eval sort) head).step_iff sel env [.lambda none body] k out).trans
    (read_arrow_fires_iff read body k out)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
