module

public import Mettapedia.GSLT.Compilation.EvaluationFrameReadback
public import Mettapedia.GSLT.Compilation.EvaluationRuleBindings
public import Mettapedia.OSLF.Framework.PredFiniteSufficient
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.InsertIdx
public import Std.Data.String.ToNat

/-! # Firings of the emitted evaluation and continuation schemas

A whole-constructor control stores all operands and the outer continuation.
A focused control stores one operand at the head and the others in the
frame. Both representations recover exactly the same substitution data.
The firing judgment below uses the reference matcher and rule reduct.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace Administration
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (matchPattern_applyBindings_complete)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec)

/-- The reference execution of one premise-free row in the forward direction. -/
def Fires (r : RewriteRule) (s t : Pattern) : Prop :=
  r.premises = [] ∧ ∃ b ∈ matchRule r s, ruleReduct? r b = some t

theorem Fires.step {r s t} (fired : Fires r s t) (env : RelationEnv) {language : LanguageDef.Source}
    (member : r ∈ language.rewrites) : Fixed.Step env language s t := by
  obtain ⟨index,atRule⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨emp,b,match_,red⟩ := fired
  exact ⟨_,.rule atRule match_ (by rw [emp]; exact .nil _) red⟩

/-- Two layouts of a generated administrative configuration. A slot identifies
its omitted operand by its position in the constructor, independently of
the order in which the strategy visits positions. -/
inductive OperandView (arity : Nat) (avoid : List String := []) where
  | whole (control constructor : String)
  | focused (control frame : String) (slot : Fin arity)

def OperandView.render {n : Nat} {avoid : List String} (view : OperandView n avoid) (args : Fin n → Pattern) (outer : Pattern) : Pattern :=
  match view with
  | .whole control head => .apply control [.apply head (List.ofFn args),outer]
  | .focused control frame pos =>
    .apply control [args pos,.apply frame ((List.ofFn args).eraseIdx pos ++ [outer])]

def operands {n : Nat} (avoid : List String) (i : Fin n) : Pattern := .fvar (register avoid n (argName i))
def kont (avoid : List String) (arity : Nat) : Pattern := .fvar (register avoid arity "continuation")
def OperandView.schema {n : Nat} {avoid : List String} (view : OperandView n avoid) :=
  view.render (operands avoid) (kont avoid n)

private theorem correctList {xs : List Pattern} :
    isMatchCorrectListAux xs = true ↔ ∀ p ∈ xs, isMatchCorrectAux p = true :=
  isMatchCorrectListAux_iff_forall xs

private theorem schema_correct {n : Nat} {avoid : List String} (view : OperandView n avoid) : isMatchCorrectAux view.schema = true := by
  have good (x) (h : x ∈ List.ofFn (@operands n avoid)) : isMatchCorrectAux x = true := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rfl
  cases view with
  | whole ctrl head => simp [OperandView.schema,OperandView.render,isMatchCorrectAux,isMatchCorrectListAux,
                             correctList.mpr good,kont]
  | focused ctrl frame pos =>
    have inside : ∀ x ∈ (List.ofFn (@operands n avoid)).eraseIdx pos ++ [kont avoid n], isMatchCorrectAux x = true := by
      intro x member
      rcases List.mem_append.mp member with h | h
      · exact good x (List.mem_of_mem_eraseIdx h)
      · obtain rfl := List.mem_singleton.mp h; rfl
    simp [OperandView.schema,OperandView.render,isMatchCorrectAux,isMatchCorrectListAux,correctList.mpr inside,operands]

private theorem render_injective {n : Nat} {avoid : List String} (v : OperandView n avoid) {args other : Fin n → Pattern} {k k'}
    (h : v.render args k = v.render other k') : args = other ∧ k = k' := by
  cases v with
  | whole control head =>
    simpa [OperandView.render,List.ofFn_inj] using h
  | focused control frame pos =>
    simp only [OperandView.render,Pattern.apply.injEq,List.cons.injEq,true_and,and_true] at h
    obtain ⟨picked, fields⟩ := h
    have parts := List.append_inj_left' fields (by simp)
    have outer := List.append_inj_right' fields (by simp)
    have restore (a : Fin n → Pattern) :
        ((List.ofFn a).eraseIdx pos).insertIdx pos (a pos) = List.ofFn a := by
      simpa using List.insertIdx_eraseIdx_getElem (l := List.ofFn a) (n := pos) (by simp)
    exact ⟨List.ofFn_injective (by rw [←restore args,parts,picked,restore other]), List.singleton_inj.mp outer⟩

theorem apply_render {n : Nat} {avoid : List String} (view : OperandView n avoid) (bs : Bindings) (args : Fin n → Pattern) (k : Pattern) :
    applyBindings bs (view.render args k) =
      view.render (fun i => applyBindings bs (args i)) (applyBindings bs k) := by
  cases view <;> simp [OperandView.render,applyBindings,List.map_ofFn, ← List.eraseIdx_map,Function.comp_def]

private theorem argName_injective : Function.Injective argName := by
  intro i j h
  exact Nat.repr_injective ((String.append_right_inj "operand").mp h)

private theorem separate (i : Nat) : "continuation" ≠ argName i := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp [argName,String.toList_append] at this

private def operandBindings {n : Nat} (avoid : List String) (args : Fin n → Pattern) (k : Pattern) : Bindings :=
  (register avoid n "continuation",k) :: List.ofFn (fun i => (register avoid n (argName i),args i))

private theorem inside_registers {n : Nat} (i : Fin n) : argName i ∈ registerNames n :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)

theorem register_separate {n : Nat} (avoid : List String) (i : Fin n) :
    register avoid n "continuation" ≠ register avoid n (argName i) :=
  fun eq => separate i ((GeneratedVariableNames.injective_on List.mem_cons_self (inside_registers i)).mp eq)

private theorem readOperand {n : Nat} (avoid : List String) (args : Fin n → Pattern) (k : Pattern) (i : Fin n) :
    applyBindings (operandBindings avoid args k) (operands avoid i) = args i := by
  let name := fun j : Fin n => register avoid n (argName j)
  have found : (List.ofFn (fun j => (name j,args j))).find? (fun row => row.1 == name i) = some (name i,args i) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simp,i,by simp,by simp,?_⟩
    intro j prior
    simp only [List.getElem_ofFn,Bool.not_eq_eq_eq_not,Bool.not_true,beq_eq_false_iff_ne]
    exact fun equal => (Nat.ne_of_lt prior)
      (argName_injective ((GeneratedVariableNames.injective_on (inside_registers ⟨j,by omega⟩) (inside_registers i)).mp equal))
  change (List.ofFn (fun j => (register avoid n (argName j),args j))).find?
    (fun row => row.1 == register avoid n (argName i)) = _ at found
  simp [applyBindings,operandBindings,operands,register_separate,found,name]

private theorem readKont {n : Nat} (avoid : List String) (args : Fin n → Pattern) (k : Pattern) :
    applyBindings (operandBindings avoid args k) (kont avoid n) = k := by simp [kont,applyBindings,operandBindings]

private theorem direct_match {name ctx l r} (left : isMatchCorrectAux l = true) (s : Pattern) :
    matchRule (controlRule name ctx l r) s = matchPattern l s :=
  matchRule_eq_matchPattern (leftByCapture_of_binderFree rfl (binderFree_of_isMatchCorrectAux _ left)) s

private theorem direct_result {name ctx l r} (left : isMatchCorrectAux l = true) (right : isMatchCorrectAux r = true)
    (b : Bindings) : ruleReduct? (controlRule name ctx l r) b = some (applyBindings b r) := by
  rw [ruleReduct?_of_undeclared (rule := controlRule name ctx l r) rfl
    (keepsCaptures_of_premiseFree rfl (binderFree_of_isMatchCorrectAux _ left))]
  exact congrArg some (applyBindingsScoped_zero_of_binderFree _ _ _ (binderFree_of_isMatchCorrectAux _ right))

/-- A rule transfers the same operand assignment and continuation across two
layouts. The left registers need only admit the supplied instantiation. -/
theorem layout_instance_iff {n : Nat} {avoid : List String} (source target : OperandView n avoid)
    (operands_ : Fin n → Pattern) (stack : Pattern) (name : String) (ctx : List (String × TypeExpr))
    (args : Fin n → Pattern) (k out : Pattern)
    (leftOK : isMatchCorrectAux (source.render operands_ stack) = true)
    (rightOK : isMatchCorrectAux (target.render operands_ stack) = true) (initial : Bindings)
    (instantiated : applyBindings initial (source.render operands_ stack) = source.render args k) :
    Fires (controlRule name ctx (source.render operands_ stack) (target.render operands_ stack)) (source.render args k) out ↔
      out = target.render args k := by
  let lhs := source.render operands_ stack
  let rhs := target.render operands_ stack
  change Fires (controlRule name ctx lhs rhs) _ _ ↔ _
  have result {bs : Bindings} (found : bs ∈ matchPattern lhs (source.render args k)) :
      applyBindings bs rhs = target.render args k := by
    have reconstructed :=  matchPattern_correct found leftOK
    change applyBindings bs (source.render operands_ stack) = _ at reconstructed
    rw [apply_render] at reconstructed
    obtain ⟨vals,outer⟩ := render_injective source reconstructed
    simp only [rhs,apply_render,vals,outer]
  unfold Fires
  simp only [show (controlRule name ctx lhs rhs).premises = [] from rfl, eq_self, true_and]
  change (∃ bs ∈ matchRule (controlRule name ctx lhs rhs) (source.render args k),
    ruleReduct? (controlRule name ctx lhs rhs) bs = some out) ↔ _
  rw [direct_match leftOK]
  constructor
  · rintro ⟨bs,found,reduced⟩
    rw [direct_result leftOK rightOK,Option.some.injEq] at reduced
    exact reduced.symm.trans (result found)
  · rintro rfl
    obtain ⟨bs,found,_⟩ := matchPattern_applyBindings_complete (bs := initial) leftOK
    rw [instantiated] at found
    exact ⟨bs,found,(direct_result leftOK rightOK bs).trans (congrArg some (result found))⟩

/-- The actual match/substitute relation on a rule between two operand
layouts is the graph of reusing the very same operands and continuation.
The operands may include binders, arbitrary open terms and equal siblings. -/
theorem layout_fires_iff {n : Nat} {avoid : List String} (source target : OperandView n avoid) (name : String) (ctx : List (String × TypeExpr))
    (args : Fin n → Pattern) (k out : Pattern) :
    Fires (controlRule name ctx source.schema target.schema) (source.render args k) out ↔
      out = target.render args k := by
  have instantiated : applyBindings (operandBindings avoid args k) source.schema = source.render args k := by
    simp [OperandView.schema,apply_render,readOperand,readKont]
  exact layout_instance_iff source target _ _ name ctx args k out (schema_correct source) (schema_correct target)
    (operandBindings avoid args k) instantiated

theorem vars_rows (arity : Nat) (avoid : List String) :
    List.ofFn (@operands arity avoid) = (List.range arity).map (fun i => Pattern.fvar (register avoid arity (argName i))) := by
  apply List.ext_getElem <;> simp [operands]

/-- A named row of this actual generated inventory realizes the displayed
state change, for every operand vector and every continuation. -/
def Implements {n : Nat} {avoid : List String} (rules : List RewriteRule) (name : String) (s t : OperandView n avoid) : Prop :=
  ∃ r ∈ rules, r.name = name ∧ ∀ args k out, Fires r (s.render args k) out ↔ out = t.render args k

private theorem implements {n : Nat} {avoid : List String} {rules : List RewriteRule} {name ctx} {a b : OperandView n avoid}
    (mem : controlRule name ctx a.schema b.schema ∈ rules) : Implements rules name a b :=
  ⟨_,mem,rfl,layout_fires_iff a b name ctx⟩

private def controlContext (n : Layout) (g : GrammarRule) := [(register n.forbidden g.params.length "continuation",TypeExpr.base (n.kont g.category))]

def whole (control : String) (g : GrammarRule) (avoid : List String := []) : OperandView g.params.length avoid := .whole control g.label

def atSlot (layout : Layout) (control : String) (g : GrammarRule) (stage : Nat)
    (slot : OperandSlot) (fits : slot.index < g.params.length) : OperandView g.params.length layout.forbidden :=
  .focused control (layout.frame g.label stage) ⟨slot.index,fits⟩

theorem value_row (n : Layout) (spec : Spec) (g : GrammarRule) (slots : List OperandSlot)
    (isValue : g.label ∈ spec.values) :
    Implements (controlRules n spec g slots) (n.stem ++ "Value_" ++ g.label)
      (whole (n.eval g.category) g n.forbidden) (whole (n.ret g.category) g n.forbidden) := by
  apply implements (ctx := controlContext n g)
  simp [controlRules,isValue,whole,OperandView.schema,OperandView.render,vars_rows,kont,controlContext]

theorem ready_row (n : Layout) (spec : Spec) (g : GrammarRule) (active : g.label ∉ spec.values) :
    Implements (controlRules n spec g []) (n.stem ++ "Ready_" ++ g.label)
      (whole (n.eval g.category) g n.forbidden) (whole (n.reduce g.category) g n.forbidden) := by
  apply implements (ctx := controlContext n g)
  simp [controlRules,active,whole,OperandView.schema,OperandView.render,vars_rows,kont,controlContext]

theorem focus_row (n : Layout) (spec : Spec) (g : GrammarRule) (p : OperandSlot) (tail : List OperandSlot)
    (active : g.label ∉ spec.values) (fits : p.index < g.params.length) :
    Implements (controlRules n spec g (p :: tail)) (n.stem ++ "Focus_" ++ g.label)
      (whole (n.eval g.category) g n.forbidden) (atSlot n (n.eval p.sort) g 0 p fits) := by
  apply implements (ctx := controlContext n g)
  simp [controlRules,active,whole,atSlot,OperandView.schema,OperandView.render,vars_rows,operands,kont,controlContext,packFrame]

private theorem resume_member (n : Layout) (spec : Spec) (g : GrammarRule) (first : OperandSlot)
    (rest : List OperandSlot) (active : g.label ∉ spec.values) (p : OperandSlot) (j : Nat)
    (here : (first :: rest)[j]? = some p) :
    let args := (List.range g.params.length).map fun i => Pattern.fvar (register n.forbidden g.params.length (argName i))
    let k := Pattern.fvar (register n.forbidden g.params.length "continuation")
    let focused := fun (q : OperandSlot) (stage : Nat) (control : String) =>
      Pattern.apply control [.fvar (register n.forbidden g.params.length (argName q.index)),packFrame n g.label stage (args.eraseIdx q.index) k]
    let finish := Pattern.apply (n.reduce g.category) [.apply g.label args,k]
    controlRule (n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString j) (controlContext n g)
      (focused p j (n.ret p.sort))
      ((first :: rest)[j+1]?.elim finish (fun q => focused q (j+1) (n.eval q.sort))) ∈
        controlRules n spec g (first :: rest) := by
  dsimp only
  unfold controlRules
  simp only [active,↓reduceIte,List.head?_cons,controlContext]
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨(p,j),List.mk_mem_zipIdx_iff_getElem?.mpr here,rfl⟩

/-- After return the constructor's next strategy position may lie on
either side of the current one. The argument vector is still in source order. -/
theorem advance_row (n : Layout) (spec : Spec) (g : GrammarRule) (first : OperandSlot)
    (rest : List OperandSlot) (active : g.label ∉ spec.values) (p q : OperandSlot) (j : Nat)
    (here : (first :: rest)[j]? = some p) (next : (first :: rest)[j+1]? = some q)
    (hp : p.index < g.params.length) (hq : q.index < g.params.length) :
    Implements (controlRules n spec g (first :: rest)) (n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString j)
      (atSlot n (n.ret p.sort) g j p hp) (atSlot n (n.eval q.sort) g (j+1) q hq) := by
  apply implements (ctx := controlContext n g)
  simpa only [atSlot,OperandView.schema,OperandView.render,vars_rows,operands,kont,packFrame,next,Option.elim_some]
    using resume_member n spec g first rest active p j here

theorem finish_row (n : Layout) (spec : Spec) (g : GrammarRule) (first : OperandSlot)
    (rest : List OperandSlot) (active : g.label ∉ spec.values) (p : OperandSlot) (j : Nat)
    (here : (first :: rest)[j]? = some p) (last : (first :: rest)[j+1]? = none)
    (hp : p.index < g.params.length) :
    Implements (controlRules n spec g (first :: rest)) (n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString j)
      (atSlot n (n.ret p.sort) g j p hp) (whole (n.reduce g.category) g n.forbidden) := by
  apply implements (ctx := controlContext n g)
  simpa only [atSlot,whole,OperandView.schema,OperandView.render,vars_rows,operands,kont,packFrame,last,Option.elim_none]
    using resume_member n spec g first rest active p j here

private theorem readSlot_spec {g : GrammarRule} {i : Nat} {s : OperandSlot} (read : readSlot g i = .ok s) :
    s.index = i ∧ ∃ x, g.params[i]? = some (.simple x (.base s.sort)) := by
  unfold readSlot at read
  split at read
  · cases read; exact ⟨rfl,_,‹_›⟩
  · contradiction

private theorem slot_list {g : GrammarRule} {order : List Nat} {slots : List OperandSlot}
    (read : order.mapM (readSlot g) = .ok slots) :
    slots.map OperandSlot.index = order ∧ ∀ s ∈ slots, ∃ x, g.params[s.index]? = some (.simple x (.base s.sort)) := by
  induction order generalizing slots with
  | nil => change Except.ok [] = _ at read; cases read; simp
  | cons i order ih =>
    cases one : readSlot g i with
    | error err => simp [List.mapM_cons,one,bind,Except.bind] at read
    | ok s =>
      cases rest : order.mapM (readSlot g) with
      | error err => simp [List.mapM_cons,one,rest,bind,Except.bind] at read
      | ok xs =>
        simp only [List.mapM_cons,one,rest,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at read
        subst slots
        obtain ⟨indexes,licensed⟩ := ih rest
        obtain ⟨same,x,valid⟩ := readSlot_spec one
        exact ⟨by simp [same,indexes],fun a h => (List.mem_cons.mp h).elim
          (fun eq => eq ▸ ⟨x,by simpa [same] using valid⟩) (licensed a)⟩

/-- Recover exactly the authored strict operand order and each selected
base-sort input from a successful constructor emission. -/
theorem constructor_slots (n : Layout) (spec : Spec) (g : GrammarRule) {ctors rules}
    (emitted : constructorCode n spec g = .ok (ctors,rules)) :
    ∃ slots, slots.map OperandSlot.index = spec.order g.label ∧
      (∀ s ∈ slots, ∃ x, g.params[s.index]? = some (.simple x (.base s.sort))) ∧
      rules = controlRules n spec g slots := by
  unfold constructorCode at emitted
  cases h : (spec.order g.label).mapM (readSlot g) with
  | error err => simp [h,bind,Except.bind] at emitted
  | ok slots =>
    obtain ⟨order,valid⟩ := slot_list h
    simp only [h,bind,Except.bind,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at emitted
    exact ⟨slots,order,valid,emitted.2.symm⟩

open Mettapedia.Machines.Refocusing (Decision)
open Mettapedia.GSLT.Control (Declaration TermView)

/-- Read a decision using the grammar's sort at its selected slot. The stage
selects a strict position. The object's argument list determines the frame payload. -/
def renderDecision (n : Layout) (spec : Spec) (g : GrammarRule) (outer : Pattern) :
    Decision spec.declaration.signature () → Option Pattern
  | .value v => some (.apply (n.ret g.category) [v.1,outer])
  | .redex r => some (.apply (n.reduce g.category) [r.1,outer])
  | .blocked _ => none
  | .descend child frame => do
    guard (frame.1.con = g.label)
    let pos ← (spec.order g.label)[frame.1.index]?
    let slot ← (readSlot g pos).toOption
    return .apply (n.eval slot.sort) [child,packFrame n g.label frame.1.index (frame.1.before ++ frame.1.after) outer]

theorem inspect_value (n : Layout) (spec : Spec) (g : GrammarRule) (args : Fin g.params.length → Pattern)
    (outer : Pattern) (h : g.label ∈ spec.values) :
    renderDecision n spec g outer (spec.declaration.inspect () (.apply g.label (List.ofFn args))) =
      some ((whole (n.ret g.category) g n.forbidden).render args outer) := by
  simp [Declaration.inspect,Declaration.inspectAt,Spec.declaration,TermView.ofPattern,h,renderDecision,whole,OperandView.render]

theorem inspect_ready (n : Layout) (spec : Spec) (g : GrammarRule) (args : Fin g.params.length → Pattern)
    (outer : Pattern) (h : g.label ∉ spec.values) (order : spec.order g.label = []) :
    renderDecision n spec g outer (spec.declaration.inspect () (.apply g.label (List.ofFn args))) =
      some ((whole (n.reduce g.category) g n.forbidden).render args outer) := by
  simp only [Declaration.inspect,Declaration.inspectAt,Spec.declaration,TermView.ofPattern,h,↓reduceDIte]
  split <;> simp_all [renderDecision,whole,OperandView.render]

theorem inspect_focus (n : Layout) (spec : Spec) (g : GrammarRule) (args : Fin g.params.length → Pattern)
    (outer : Pattern) (h : g.label ∉ spec.values) (p : OperandSlot) (rest : List Nat)
    (order : spec.order g.label = p.index :: rest) (read : readSlot g p.index = .ok p)
    (fits : p.index < g.params.length) :
    renderDecision n spec g outer (spec.declaration.inspect () (.apply g.label (List.ofFn args))) =
      some ((atSlot n (n.eval p.sort) g 0 p fits).render args outer) := by
  simp only [Declaration.inspect,Declaration.inspectAt,Spec.declaration,TermView.ofPattern,h,↓reduceDIte]
  split
  · simp_all
  · rename_i q qs hq
    have matchOrder := hq.symm.trans order
    cases matchOrder
    simp [renderDecision,atSlot,OperandView.render,packFrame,guard,order,read,List.eraseIdx_eq_take_drop_succ,fits]
    rfl

private theorem resume_choice (spec : Spec) (wf : spec.declaration.WellFormed)
    (f : spec.declaration.signature.Frame () ()) (v : spec.declaration.signature.Value ())
    (next : Option Nat) (h : (spec.order f.1.con)[f.1.index+1]? = next) :
    spec.declaration.resume wf f v = spec.declaration.resumeAt wf f v next h := by
  cases h
  rfl

/-- A semantic return may hold a newly computed value. Reinsert it before
reading the next operand and removing that operand to build the new frame. -/
theorem resume_next (n : Layout) (spec : Spec) (wf : spec.declaration.WellFormed) (g : GrammarRule)
    (f : spec.declaration.signature.Frame () ()) (v : spec.declaration.signature.Value ()) (k : Pattern)
    (head : f.1.con = g.label) (q : OperandSlot)
    (next : (spec.order g.label)[f.1.index+1]? = some q.index) (slot : readSlot g q.index = .ok q)
    (inside : q.index < (f.1.before ++ v.1 :: f.1.after).length) :
    let filled := f.1.before ++ v.1 :: f.1.after
    renderDecision n spec g k (spec.declaration.resume wf f v) =
      some (.apply (n.eval q.sort) [filled[q.index], packFrame n g.label (f.1.index+1) (filled.eraseIdx q.index) k]) := by
  dsimp only
  rw [resume_choice spec wf f v _ (by simpa only [head] using next)]
  simp only [Declaration.resumeAt, dite_eq_left inside]
  simp [renderDecision,head,next,guard,slot,Except.toOption,List.eraseIdx_eq_take_drop_succ]

theorem resume_last (n : Layout) (spec : Spec) (wf : spec.declaration.WellFormed) (g : GrammarRule)
    (f : spec.declaration.signature.Frame () ()) (v : spec.declaration.signature.Value ()) (k : Pattern)
    (head : f.1.con = g.label) (last : (spec.order g.label)[f.1.index+1]? = none) :
    renderDecision n spec g k (spec.declaration.resume wf f v) =
      some (.apply (n.reduce g.category) [f.1.plug v.1,k]) := by
  rw [resume_choice spec wf f v _ (by simpa only [head] using last)]
  rfl

/-- The selected generated focus row both fires and inverts to the
independently computed first descent of the frame machine. -/
theorem focus_inspection (n : Layout) (spec : Spec) (g : GrammarRule) (p : OperandSlot) (tail : List OperandSlot)
    (active : g.label ∉ spec.values) (order : spec.order g.label = p.index :: tail.map OperandSlot.index)
    (slot : readSlot g p.index = .ok p) (fits : p.index < g.params.length) :
    ∃ r ∈ controlRules n spec g (p :: tail), ∀ (args : Fin g.params.length → Pattern) (k out : Pattern),
      Fires r ((whole (n.eval g.category) g n.forbidden).render args k) out ↔
        renderDecision n spec g k (spec.declaration.inspect () (.apply g.label (List.ofFn args))) = some out := by
  obtain ⟨r,mem,_,firing⟩ := focus_row n spec g p tail active fits
  refine ⟨r,mem,?_⟩
  intro args k out
  rw [firing args k out,inspect_focus n spec g args k active p _ order slot fits]
  exact ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩

theorem atSlot_render {n : Layout} {g : GrammarRule} (control : String) (j : Nat)
    (p : OperandSlot) (fits : p.index < g.params.length) (args : Fin g.params.length → Pattern)
    (k : Pattern) {xs : List Pattern} (filled : List.ofFn args = xs) :
    (atSlot n control g j p fits).render args k =
      .apply control [xs[p.index]'(by rw [←filled,List.length_ofFn]; exact fits),
                      packFrame n g.label j (xs.eraseIdx p.index) k] := by
  subst xs
  simp [atSlot,OperandView.render,packFrame]

/-- At return the physical current operand is the newly returned value.
The stored siblings and continuation have stayed in the suspended frame. -/
theorem returning_layout (n : Layout) (spec : Spec) (g : GrammarRule) (f : spec.declaration.signature.Frame () ())
    (v : spec.declaration.signature.Value ()) (k : Pattern) (p : OperandSlot) (fits : p.index < g.params.length)
    (args : Fin g.params.length → Pattern) (full : List.ofFn args = f.1.before ++ v.1 :: f.1.after)
    (atHole : p.index = f.1.before.length) :
    (atSlot n (n.ret p.sort) g f.1.index p fits).render args k =
      .apply (n.ret p.sort) [v.1,packFrame n g.label f.1.index (f.1.before ++ f.1.after) k] := by
  rw [atSlot_render _ _ _ _ _ _ full]
  simp [atHole,List.getElem_append_right,List.eraseIdx_append_of_length_le]

/-- One licensed return step on the source frame is exactly the firing of
the corresponding generated resume row, in either strategy order. -/
theorem advance_resumption (n : Layout) (spec : Spec) (wf : spec.declaration.WellFormed) (g : GrammarRule)
    (first : OperandSlot) (rest : List OperandSlot) (active : g.label ∉ spec.values)
    (order : (first :: rest).map OperandSlot.index = spec.order g.label)
    (f : spec.declaration.signature.Frame () ()) (v : spec.declaration.signature.Value ())
    (head : f.1.con = g.label) (p q : OperandSlot)
    (here : (first :: rest)[f.1.index]? = some p)
    (next : (first :: rest)[f.1.index+1]? = some q)
    (hp : p.index < g.params.length) (hq : q.index < g.params.length) (read : readSlot g q.index = .ok q)
    (args : Fin g.params.length → Pattern) (full : List.ofFn args = f.1.before ++ v.1 :: f.1.after) :
    ∃ r ∈ controlRules n spec g (first :: rest), ∀ k out,
      Fires r (.apply (n.ret p.sort) [v.1,packFrame n g.label f.1.index (f.1.before ++ f.1.after) k]) out ↔
      renderDecision n spec g k (spec.declaration.resume wf f v) = some out := by
  have pos : (spec.order g.label)[f.1.index+1]? = some q.index := by
    rw [←order,List.getElem?_map,next]; rfl
  have hole := f.2.1
  change (spec.order f.1.con)[f.1.index]? = some f.1.before.length at hole
  rw [head,←order,List.getElem?_map,here] at hole
  have atHole : p.index = f.1.before.length := Option.some.inj hole
  have inside : q.index < (f.1.before ++ v.1 :: f.1.after).length := by rw [←full,List.length_ofFn]; exact hq
  obtain ⟨r,mem,_,fire⟩ := advance_row n spec g first rest active p q _ here next hp hq
  refine ⟨r,mem,?_⟩
  intro k out
  rw [←returning_layout n spec g f v k p hp args full atHole,fire,
    resume_next n spec wf g f v k head q pos read inside,atSlot_render _ _ _ _ _ _ full]
  exact ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩

theorem finish_resumption (n : Layout) (spec : Spec) (wf : spec.declaration.WellFormed) (g : GrammarRule)
    (first : OperandSlot) (rest : List OperandSlot) (active : g.label ∉ spec.values)
    (order : (first :: rest).map OperandSlot.index = spec.order g.label)
    (f : spec.declaration.signature.Frame () ()) (v : spec.declaration.signature.Value ())
    (head : f.1.con = g.label) (p : OperandSlot) (here : (first :: rest)[f.1.index]? = some p)
    (last : (first :: rest)[f.1.index+1]? = none) (hp : p.index < g.params.length)
    (args : Fin g.params.length → Pattern) (full : List.ofFn args = f.1.before ++ v.1 :: f.1.after) :
    ∃ r ∈ controlRules n spec g (first :: rest), ∀ k out,
      Fires r (.apply (n.ret p.sort) [v.1,packFrame n g.label f.1.index (f.1.before ++ f.1.after) k]) out ↔
      renderDecision n spec g k (spec.declaration.resume wf f v) = some out := by
  have endOfOrder : (spec.order g.label)[f.1.index+1]? = none := by rw [←order,List.getElem?_map,last]; rfl
  have hole := f.2.1
  change (spec.order f.1.con)[f.1.index]? = some f.1.before.length at hole
  rw [head,←order,List.getElem?_map,here] at hole
  have atHole : p.index = f.1.before.length := Option.some.inj hole
  obtain ⟨r,mem,_,fire⟩ := finish_row n spec g first rest active p _ here last hp
  refine ⟨r,mem,?_⟩
  intro k out
  rw [←returning_layout n spec g f v k p hp args full atHole,fire,resume_last n spec wf g f v k head endOfOrder]
  have rebuilt : (whole (n.reduce g.category) g n.forbidden).render args k = .apply (n.reduce g.category) [f.1.plug v.1,k] := by
    simp [whole,OperandView.render,Declaration.Slot.plug,TermView.ofPattern,head,full]
  rw [rebuilt]
  exact ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩

end Administration
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
