module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Separation

/-!
# A syntax test for serial PeTTa

The bound on the test is a bound on local syntax, including the expansion
of sequential lets. It places no bound on recursion through equations.
Every callable head must be saturated. An unconstrained query is allowed
only while collecting answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

def targetOK (p : Program) (count : Nat) : Eval.Target → Bool
  | .data => true
  | .function head =>
    !Eval.ioHead head &&
      (if StdLib.known head then scalarPrimitive head
        else (Eval.arities p head).contains count)

def callable (p : Program) (head : String) : Bool :=
  Eval.ioHead head || StdLib.known head || p.equations.any (·.head == head)

def ordinaryOK (p : Program) (check : Use → Atom → Bool)
    (head : String) (args : List Atom) : Bool :=
  !DeclarativeSpec.controlForm (form head args) &&
    (if callable p head then targetOK p args.length (.function head)
      else check .argument (.symbol head)) &&
    args.all (check .argument)

def checkExpression (p : Program) (check : Use → Atom → Bool) (m : Use) : Atom → Bool
  | .var _ | .symbol _ | .grounded _ => true
  | .expression [.symbol "let", _, e, body] => check .argument e && check m body
  | .expression [.symbol "let*", .expression pairs, body] =>
    (Eval.nestedLets pairs body).any (check m)
  | .expression [.symbol "case", e, .expression rows] =>
    check .argument e && (Eval.readCases rows).any fun cases =>
      cases.all fun pair => check m pair.2
  | .expression [.symbol "if", e, yes, no] =>
    check .argument e && check m yes && check m no
  | .expression [.symbol "collapse", e] => check .collect e
  | .expression [.symbol "superpose", .expression es] =>
    decide (m = .collect) && es.all (check .collect)
  | .expression [.symbol "empty"] => true
  | .expression [.symbol "quote", _] => true
  | .expression [.symbol "match", space, _, body] =>
    decide (m = .collect) && check .argument space && check .collect body
  | .expression (.symbol head :: args) => ordinaryOK p check head args
  | .expression xs => xs.all (check .argument)

def syntaxOK (p : Program) : Nat → Use → Atom → Bool
  | 0 => fun _ _ => false
  | n+1 => checkExpression p (syntaxOK p n)

def Safe (p : Program) (m : Use) (e : Atom) : Prop :=
  ∃ n, syntaxOK p n m e = true

/-- An argument list can be entered at any position. Count both values
already obtained and arguments still to be evaluated. -/
inductive Inside (p : Program) (m : Use) : Control → Prop where
  | expr {b e} : Safe p m e → Inside p m (.evaluate b e)
  | returned (a) : Inside p m (.returned a)
  | arguments {b target rest values i} :
      targetOK p (values.length + rest.length) target = true →
      (∀ e ∈ rest, Safe p .argument e) → Inside p m (.arguments b target rest values i)

structure Ready (p : Program) : Prop where
  distinct : separated p.equations = true
  bodies : ∀ eq ∈ p.equations, ∀ m, Safe p m eq.body

variable {p : Program} {n : Nat} {s : State} {b : Subst} {m : Use}
  {es vs : List Atom} {head : String} {i : Nat} {target : Eval.Target}
  {c : Control} {e : Atom}

theorem Ready.equations (ready : Ready p) (head : String) (values : List Atom) (m : Use) :
    Admissible (Inside p) m (Serial.equations p head values) := by
  refine ⟨fun _ => equations_unique ready.distinct _ _, ?_⟩
  intro c occurs
  obtain ⟨branch, member, rfl⟩ := List.mem_map.mp occurs
  obtain ⟨item, belongs, mapped⟩ := List.mem_filterMap.mp member
  obtain ⟨eq, source, selected⟩ := List.mem_filterMap.mp belongs
  split at selected
  · obtain ⟨env, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    cases mapped
    exact .expr (ready.bodies eq source m)
  · contradiction

theorem application_ok (ready : Ready p)
    (ok : targetOK p vs.length (.function head) = true) :
    Preserves (Inside p) m (application p s b head vs i) := by
  simp only [targetOK, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨ordinary, ok⟩ := ok
  rw [application, dite_eq_left ordinary]
  split
  · rename_i known
    rw [ite_eq_left known] at ok
    split
    · rename_i reason why
      exact ⟨⟨reason, .primitive_fault rfl ordinary known why⟩,
        fun _ => ⟨reason, .next (.primitive_fault ordinary known why)⟩⟩
    · rename_i t xs result
      exact fun _ => primitive_bound ok result
  · rename_i unknown
    rw [ite_eq_right unknown, List.contains_iff_mem] at ok
    rw [dite_eq_left ok]
    exact ready.equations _ _ _

theorem argument_ok (first : Safe p .argument e)
    (arity : targetOK p (vs.length + (e :: es).length) target = true)
    (tail : ∀ x ∈ es, Safe p .argument x) :
    Preserves (Inside p) m (nextArgument p s b target e es vs i) := by
  have rest (a : Atom) : Inside p m (.arguments b target es (vs ++ [a]) (i+1)) :=
    .arguments (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using arity) tail
  have frame : ∀ u a cs, resumeOne u a (.argument b target es vs i) = some cs →
      Admissible (Inside p) m cs := by
    intro u a cs hand
    cases hand
    exact ⟨fun _ => Nat.le_refl _, fun c mem => List.mem_singleton.mp mem ▸ rest a⟩
  unfold nextArgument
  split
  · exact ⟨.returned _, frame⟩
  · exact ⟨.expr first, frame⟩

theorem headed_ok (ok : ordinaryOK p (syntaxOK p n) head es = true) :
    Preserves (Inside p) m (headed p s b head es) := by
  simp only [ordinaryOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
  obtain ⟨⟨ordinary, shape⟩, args⟩ := ok
  have tail : ∀ a ∈ es, Safe p .argument a := fun a mem => ⟨n, args a mem⟩
  unfold form at ordinary
  unfold callable at shape
  rw [headed, dite_eq_left ordinary]
  split
  · rename_i funHead
    rw [ite_eq_left funHead] at shape
    exact Inside.arguments (by simpa using shape) tail
  · rename_i dataHead
    rw [ite_eq_right dataHead] at shape
    exact Inside.arguments rfl (List.forall_mem_cons.mpr ⟨⟨n, shape⟩, tail⟩)

theorem data_ok (shape : ∀ head rest, es ≠ .symbol head :: rest)
    (ok : es.all (syntaxOK p n .argument) = true) :
    Preserves (Inside p) m (data p s b es shape) :=
  Inside.arguments rfl (fun a mem => ⟨n, List.all_eq_true.mp ok a mem⟩)

private theorem pick_body {a body : Atom} {bs : SpaceSemantics.Cases} {bound : Subst}
    (good : ∀ row ∈ bs, syntaxOK p n m row.2 = true)
    (selected : SpaceSemantics.selectCase b a bs = some (bound, body)) :
    Safe p m body := by
  have reached := SpaceSemantics.selectCase_sound selected
  clear selected
  induction reached with
  | first _ => exact ⟨n, good _ List.mem_cons_self⟩
  | later _ _ ih => exact ih (fun row mem => good row (List.mem_cons_of_mem _ mem))

theorem singleton {C : Control} (h : Inside p m C) : Admissible (Inside p) m [C] :=
  ⟨fun _ => Nat.le_refl _, fun _ member => List.mem_singleton.mp member ▸ h⟩

theorem none_admissible (p : Program) (m : Use) : Admissible (Inside p) m [] :=
  ⟨fun _ => Nat.zero_le _, by simp⟩

theorem expression_ok (ok : checkExpression p (syntaxOK p n) m e = true) :
    Preserves (Inside p) m (expressionPlan p s b e) := by
  unfold expressionPlan
  split
  · exact fun _ => Nat.le_refl _
  · exact fun _ => Nat.le_refl _
  · exact fun _ => Nat.le_refl _
  · rename_i pat arg body
    simp only [checkExpression, Bool.and_eq_true] at ok
    refine ⟨.expr ⟨n, ok.1⟩, ?_⟩
    intro u a cs moved
    cases moved
    cases SpaceSemantics.matchBinding b pat a with
    | none => exact none_admissible _ _
    | some bound => exact singleton (.expr ⟨n, ok.2⟩)
  · split
    · rename_i failed
      simp [checkExpression, failed] at ok
    · rename_i nested parsed
      simp [checkExpression, parsed] at ok
      exact Inside.expr ⟨n, ok⟩
  · split
    · rename_i failed
      simp [checkExpression, failed] at ok
    · rename_i cases parsed
      simp only [checkExpression, parsed, Option.any_some, Bool.and_eq_true, List.all_eq_true] at ok
      refine ⟨.expr ⟨n, ok.1⟩, ?_⟩
      intro u a cs moved
      cases moved
      cases selected : SpaceSemantics.selectCase b a cases with
      | none => exact none_admissible _ _
      | some pair =>
        obtain ⟨bound, body⟩ := pair
        exact singleton (.expr (pick_body ok.2 selected))
  · simp only [checkExpression, Bool.and_eq_true] at ok
    refine ⟨.expr ⟨n, ok.1.1⟩, ?_⟩
    intro u a cs moved
    cases moved
    refine singleton (.expr ⟨n, ?_⟩)
    split
    · exact ok.1.2
    · exact ok.2
  · simp only [checkExpression] at ok
    exact Inside.expr ⟨n, ok⟩
  · simp only [checkExpression, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨rfl, all⟩ := ok
    refine ⟨by intro impossible; contradiction, ?_⟩
    intro c occurs
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp occurs
    exact .expr ⟨n, all x mem⟩
  · exact fun _ => Nat.zero_le _
  · exact fun _ => Nat.le_refl _
  · simp only [checkExpression, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨rfl, space⟩, each⟩ := ok
    refine ⟨.expr ⟨n, space⟩, ?_⟩
    intro u a cs moved
    simp only [resumeOne, Option.map_eq_some_iff] at moved
    obtain ⟨rows, _, rfl⟩ := moved
    refine ⟨by intro impossible; contradiction, ?_⟩
    intro c occurs
    obtain ⟨row, _, rowMatch⟩ := List.mem_filterMap.mp occurs
    obtain ⟨bound, _, rfl⟩ := Option.map_eq_some_iff.mp rowMatch
    exact .expr ⟨n, each⟩
  · apply headed_ok (n := n)
    rw [checkExpression] at ok <;> assumption
  · exact data_ok _ (n := n) ok
  · exact data_ok _ (n := n) ok
  · exact data_ok _ (n := n) ok
  · exact data_ok _ (n := n) ok

theorem Ready.stable (ready : Ready p) : Stable p (Inside p) := by
  intro m c inside s
  cases inside with
  | returned => exact fun _ => Nat.le_refl _
  | expr ok =>
    obtain ⟨n, ok⟩ := ok
    cases n with
    | zero => contradiction
    | succ n => exact expression_ok (n := n) ok
  | @arguments b target rest values i allowed covered =>
    cases rest with
    | nil =>
      cases target with
      | data => exact fun _ => Nat.le_refl _
      | function =>
        rw [List.length_nil, Nat.add_zero] at allowed
        exact application_ok ready allowed
    | cons x xs =>
      exact argument_ok (covered _ List.mem_cons_self) allowed
        (fun a h => covered a (List.mem_cons_of_mem x h))

/-- Check each equation at its own syntax depth, independently of calls
through other equations. -/
def bodyOK (p : Program) (limit : Nat) (eq : SpaceSemantics.Equation) :=
  syntaxOK p limit .argument eq.body && syntaxOK p limit .collect eq.body

theorem Ready.of_checks (distinct : separated p.equations = true)
    (bodies : p.equations.all (bodyOK p n) = true) : Ready p where
  distinct := distinct
  bodies eq member m := by
    have both := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp bodies eq member)
    exact ⟨n, by cases m <;> first | exact both.1 | exact both.2⟩

theorem Ready.complete {final : EagerDFS.Configuration} {budget : Nat}
    (ready : Ready p) (inside : Safe p .collect e)
    (done : EagerDFS.run p budget (EagerDFS.start s e) = .complete final) :
    ∃ t xs, evaluate p budget s e = .ok (t, xs) ∧ final = closed (world t) xs :=
  Serial.complete ready.stable (.expr inside) done

/-- In particular, in any initial state, a quoted argument can contain
arbitrary data. Its contents cannot perform an effect during application. -/
theorem FunctionAt.quoted (h : FunctionAt p head 1) (a : Atom)
    (ordinary : DeclarativeSpec.controlForm (form head [quoteAtom a]) = false) :
    Safe p m (form head [quoteAtom a]) := by
  refine ⟨2, ?_⟩
  rw [syntaxOK]
  change checkExpression p _ _ (.expression (.symbol head :: _)) = _
  rw [checkExpression]
  · have one : callable p head = true := by rw [callable, h.present, Bool.or_true]
    rw [ordinaryOK, ordinary, ite_eq_left one, targetOK, h.ordinary, h.authored]
    have arity := List.contains_iff_mem.mpr h.saturated
    change ((!false && (!false && (Eval.arities p head).contains 1)) && true) = true
    rw [arity]
    rfl
  all_goals
    intros
    subst head
    solve | cases ordinary | simp_all

end Mettapedia.Languages.MeTTa.PeTTa.Serial
