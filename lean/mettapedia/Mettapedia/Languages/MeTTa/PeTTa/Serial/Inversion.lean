module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Qualification
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Batch

/-!
# Inverting completed serial evaluations

These eliminators expose the computations responsible for a returned
occurrence. They work with either calling convention. A collector itself
yields one value even when there were no answers inside it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

variable {p : Program} {s t u : State} {m : Use} {c d : Control} {f : Frame}
  {cs : List Control} {b : Subst} {e a r x y body pat : Atom} {xs ys es : List Atom}
  {head : String} {i : Nat}

/-- A finite functional certificate, with its recursion bound hidden. -/
def Finishes (p : Program) (s : State) (c : Control) (t : State) (xs : List Atom) : Prop :=
  ∃ (n : Nat) (m : Use), eval p n m s c = .ok (t, xs)

abbrev Computes (p : Program) (s : State) (b : Subst) (e : Atom) (t : State) (xs : List Atom) :=
  Finishes p s (.evaluate b e) t xs

abbrev Gives (p : Program) (s : State) (b : Subst) (e : Atom) (t : State) (a : Atom) :=
  Computes p s b e t [a]

def Invokes (p : Program) (s : State) (head : String) (values : List Atom)
    (t : State) (xs : List Atom) :=
  ∃ b i, Finishes p s (.arguments b (.function head) [] values i) t xs

theorem Finishes.agrees (run : Finishes p s c t xs) : Agrees p .collect s c t xs := by
  obtain ⟨n, _, ok⟩ := run
  exact (eval_sound p n ok).top

theorem Finishes.identify (run : Finishes p s c t xs) (result : Agrees p m s c u ys) :
    t = u ∧ xs = ys := by
  have observed := (run.agrees.exact.1 _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩
  have conclusions := (result.exact.1 _ _ _ _).mp observed
  exact ⟨conclusions.1, conclusions.2.1⟩

theorem Finishes.unique (run : Finishes p s c t xs) (other : Finishes p s c u ys) :
    t = u ∧ xs = ys := run.identify other.agrees

theorem Invokes.identify (run : Invokes p s head es t xs) (result : Applies p s head es u ys) :
    t = u ∧ xs = ys := by
  obtain ⟨env, k, run⟩ := run
  exact run.identify (result env k)

theorem Gives.variable {name : String} (run : Gives p s b (.var name) t a) :
    t = s ∧ a = applySubst b (.var name) := by
  simpa only [List.cons.injEq, and_true] using run.identify (Returns.variable p s b name)

theorem Gives.symbol {name : String} (run : Gives p s b (.symbol name) t a) :
    t = s ∧ a = .symbol name := by
  simpa only [List.cons.injEq, and_true] using run.identify (Returns.symbol p s b name)

theorem Gives.quote (run : Gives p s [] (quoteAtom x) t a) : t = s ∧ a = x := by
  simpa only [List.cons.injEq, and_true] using run.identify (Returns.quoteAtom p s x)

theorem Finishes.jump (h : Jump p s c d) (shape : plan p s c = .jump d h)
    (run : Finishes p s c t xs) : Finishes p s d t xs := by
  obtain ⟨_ | n, m, ok⟩ := run
  · contradiction
  simp only [eval, shape] at ok
  exact ⟨n, m, ok⟩

theorem Finishes.push (h : Push p s c d f) (shape : plan p s c = .push d f h)
    (run : Finishes p s c t (a :: xs)) :
    ∃ u v cs, Finishes p s d u [v] ∧ resumeOne u v f = some cs ∧
      ∃ (n : Nat) (m : Use), sequence (eval p n) m u cs = .ok (t, a :: xs) := by
  obtain ⟨_ | n, m, ok⟩ := run
  · contradiction
  simp only [eval, shape, execute] at ok
  split at ok
  · contradiction
  · rename_i u answers first
    rcases answers with _ | ⟨v, _ | ⟨_, _⟩⟩
    · simp [dispatch, resume, sequence] at ok
    · rw [dispatch, resume] at ok
      split at ok
      · rename_i cs hand
        exact ⟨u, v, cs, ⟨n, .argument, first⟩, hand, n, m, ok⟩
      · contradiction
    · contradiction

theorem Computes.collect (run : Gives p s b (form "collapse" [e]) t a) :
    ∃ vs, a = .expression vs ∧ Computes p s b e t vs := by
  obtain ⟨_ | n, m, ok⟩ := run
  · contradiction
  change execute (eval p n) m (.collect (p := p) (s := s)
    (c := .evaluate b (form "collapse" [e])) b e rfl) = .ok (t, [a]) at ok
  simp only [execute.eq_def] at ok
  split at ok
  · contradiction
  · rename_i u vs inner
    cases ok
    exact ⟨_, rfl, n, .collect, inner⟩

theorem Gives.bind (run : Gives p s b (form "let" [pat, e, body]) t a) :
    ∃ u v bound, Gives p s b e u v ∧ SpaceSemantics.matchBinding b pat v = some bound ∧
      Gives p u bound body t a := by
  have enter : Push p s (.evaluate b (form "let" [pat, e, body])) (.evaluate b e)
      (.bind b pat body) := ⟨.let_enter rfl, fun _ => .let_enter⟩
  obtain ⟨u, v, cs, first, hand, n, m, next⟩ := Finishes.push enter rfl run
  simp only [resumeOne, Option.some.injEq] at hand
  subst cs
  cases eq : SpaceSemantics.matchBinding b pat v with
  | none => simp [eq, sequence] at next
  | some bound =>
    rw [eq] at next
    exact ⟨u, v, bound, first, eq, n, m, next⟩

theorem Gives.lets {pairs : List Atom} (run : Gives p s b
    (form "let*" [.expression pairs, body]) t a)
    (expanded : Eval.nestedLets pairs body = some e) : Gives p s b e t a := by
  have move : Jump p s (.evaluate b (form "let*" [.expression pairs, body])) (.evaluate b e) :=
    ⟨.let_star rfl expanded, fun _ => .let_star expanded⟩
  refine Finishes.jump move ?_ run
  simp only [plan, form, expressionPlan]
  split <;> simp_all

theorem Gives.branch (run : Gives p s b (form "if" [e, x, y]) t a) :
    ∃ u v, Gives p s b e u v ∧
      Gives p u b (if v == Effects.boolean true then x else y) t a := by
  have enter : Push p s (.evaluate b (form "if" [e, x, y])) (.evaluate b e)
      (.branch b x y) := ⟨.if_enter rfl, fun _ => .if_enter⟩
  obtain ⟨u, v, _, first, hand, n, m, next⟩ := Finishes.push enter rfl run
  cases hand
  exact ⟨u, v, first, n, m, next⟩

theorem Gives.select {rows : List Atom} {cases : SpaceSemantics.Cases}
    (run : Gives p s b (form "case" [e, .expression rows]) t a)
    (parsed : Eval.readCases rows = some cases) :
    ∃ u v bound code, Gives p s b e u v ∧
      SpaceSemantics.selectCase b v cases = some (bound, code) ∧ Gives p u bound code t a := by
  have enter : Push p s (.evaluate b (form "case" [e, .expression rows])) (.evaluate b e)
      (.select b cases) := ⟨.case_enter rfl parsed, fun _ => .case_enter parsed⟩
  have shape : plan p s (.evaluate b (form "case" [e, .expression rows])) =
      .push (.evaluate b e) (.select b cases) enter := by
    simp only [plan, form, expressionPlan]
    split <;> simp_all
  obtain ⟨u, v, cs, first, hand, n, m, next⟩ := Finishes.push enter shape run
  simp only [resumeOne, Option.some.injEq] at hand
  subst cs
  cases eq : SpaceSemantics.selectCase b v cases with
  | none => simp [eq, sequence] at next
  | some pair =>
    obtain ⟨bound, code⟩ := pair
    rw [eq] at next
    exact ⟨u, v, bound, code, first, eq, n, m, next⟩

theorem Invokes.selection {values : List Atom} (run : Invokes p s head values t xs)
    (dispatch : FunctionAt p head values.length) :
    ∃ n m, sequence (eval p n) m s (equations p head values) = .ok (t, xs) := by
  obtain ⟨env, i, _ | n, m, ok⟩ := run
  · contradiction
  simp only [eval, plan, application, dite_eq_left dispatch.ordinary,
    dite_eq_right (Bool.eq_false_iff.mp dispatch.authored), dite_eq_left dispatch.saturated, execute] at ok
  exact ⟨n, m, ok⟩

/-- A call with a nonempty result reached the body of a matching source
equation. The arity test is essential even on a failed lookup. -/
theorem Definition.reached {params values : List Atom} (source : Definition p head params body)
    (arity : params.length = values.length) (run : Invokes p s head values t (a :: xs)) :
    ∃ env, SpaceSemantics.matchValue.matchValues [] params values = some env ∧
      Computes p s env body t (a :: xs) := by
  obtain ⟨n, m, ok⟩ := run.selection (arity ▸ source.dispatch)
  rw [source.select] at ok
  cases binding : SpaceSemantics.matchValue.matchValues [] params values with
  | none => simp [binding, sequence] at ok
  | some bound =>
    rw [binding] at ok
    exact ⟨bound, rfl, n, m, ok⟩

theorem Definition.invoked {params values : List Atom} (source : Definition p head params body)
    (matched : SpaceSemantics.matchValue.matchValues [] params values = some b)
    (run : Invokes p s head values t xs) : Computes p s b body t xs := by
  obtain ⟨n, m, ok⟩ := run.selection (Eval.matchValues_length matched ▸ source.dispatch)
  rw [source.select, matched] at ok
  exact ⟨n, m, ok⟩

theorem Invokes.primitive (ordinary : Eval.ioHead head = false)
    (builtin : StdLib.known head = true) (run : Invokes p s head es t xs) :
    StdLib.apply s head es = .ok (t, xs) := by
  obtain ⟨env, i, _ | n, m, ok⟩ := run
  · contradiction
  simp only [eval, plan, application, dite_eq_left ordinary, dite_eq_left builtin] at ok
  split at ok
  · contradiction
  · rename_i after ys applied
    cases ok
    exact applied

theorem Computes.function
    (ordinary : DeclarativeSpec.controlForm (form head es) = false)
    (dispatch : callable p head = true)
    (run : Computes p s b (form head es) t xs) :
    Finishes p s (.arguments b (.function head) es [] 0) t xs := by
  have move : Jump p s (.evaluate b (form head es)) (.arguments b (.function head) es [] 0) :=
    ⟨.call_enter rfl ordinary dispatch, fun _ =>
      .call_enter ((control_agreement _).trans ordinary) dispatch⟩
  refine Finishes.jump move ?_ run
  rw [plan]
  change expressionPlan p s b (.expression (.symbol head :: es)) = _
  rw [expressionPlan]
  · unfold form at ordinary
    unfold callable at dispatch
    rw [headed, dite_eq_left ordinary, dite_eq_left dispatch]
    rfl
  all_goals
    intros
    subst head
    subst es
    contradiction

theorem FunctionAt.enter (h : FunctionAt p head es.length)
    (ordinary : DeclarativeSpec.controlForm (form head es) = false)
    (run : Computes p s b (form head es) t xs) :
    Finishes p s (.arguments b (.function head) es [] 0) t xs :=
  Computes.function ordinary (by rw [callable, h.present, Bool.or_true]) run

theorem Finishes.arg {target : Eval.Target} {vs : List Atom}
    (run : Finishes p s (.arguments b target (e :: es) vs i) t (a :: xs))
    (demanded : EagerDFS.rawArgument p target i = false) :
    ∃ u v, Gives p s b e u v ∧
      Finishes p u (.arguments b target es (vs ++ [v]) (i+1)) t (a :: xs) := by
  have enter : Push p s (.arguments b target (e :: es) vs i) (.evaluate b e)
      (.argument b target es vs i) :=
    ⟨by cases target <;> exact .evaluated_argument rfl demanded, fun _ => .evaluated_argument demanded⟩
  have shape : plan p s (.arguments b target (e :: es) vs i) =
      .push (.evaluate b e) (.argument b target es vs i) enter := by
    rw [plan, nextArgument, dite_eq_right (Bool.eq_false_iff.mp demanded)]
  obtain ⟨u, v, _, first, hand, n, m, next⟩ := Finishes.push enter shape run
  cases hand
  exact ⟨u, v, first, n, m, next⟩

theorem FunctionAt.unary_inv (h : FunctionAt p head 1)
    (ordinary : DeclarativeSpec.controlForm (form head [e]) = false)
    (run : Gives p s b (form head [e]) t a) :
    ∃ u x, Gives p s b e u x ∧ Invokes p u head [x] t [a] := by
  obtain ⟨u, x, arg, call⟩ := Finishes.arg (h.enter ordinary run) (h.eager 0 (by decide))
  exact ⟨u, x, arg, _, _, call⟩

theorem FunctionAt.binary_inv (h : FunctionAt p head 2)
    (ordinary : DeclarativeSpec.controlForm (form head [e, body]) = false)
    (run : Gives p s b (form head [e, body]) t a) :
    ∃ u x v y, Gives p s b e u x ∧ Gives p u b body v y ∧
      Invokes p v head [x, y] t [a] := by
  obtain ⟨u, x, arg, next⟩ := Finishes.arg (h.enter ordinary run) (h.eager 0 (by decide))
  obtain ⟨v, y, arg', call⟩ := Finishes.arg next (h.eager 1 (by decide))
  exact ⟨u, x, v, y, arg, arg', _, _, call⟩

theorem FunctionAt.ternary_inv {third : Atom} (h : FunctionAt p head 3)
    (ordinary : DeclarativeSpec.controlForm (form head [e, body, third]) = false)
    (run : Gives p s b (form head [e, body, third]) t a) :
    ∃ u x v y w z, Gives p s b e u x ∧ Gives p u b body v y ∧ Gives p v b third w z ∧
      Invokes p w head [x, y, z] t [a] := by
  obtain ⟨u, x, arg, next⟩ := Finishes.arg (h.enter ordinary run) (h.eager 0 (by decide))
  obtain ⟨v, y, arg', next'⟩ := Finishes.arg next (h.eager 1 (by decide))
  obtain ⟨w, z, arg'', call⟩ := Finishes.arg next' (h.eager 2 (by decide))
  exact ⟨u, x, v, y, w, z, arg, arg', arg'', _, _, call⟩

/-- Effects from ordinary operands are threaded left to right. -/
inductive Operands (p : Program) (b : Subst) :
    State → List Atom → State → List Atom → Prop where
  | nil (s : State) : Operands p b s [] s []
  | cons {s u t : State} {e a : Atom} {es vs : List Atom} :
      Gives p s b e u a → Operands p b u es t vs →
      Operands p b s (e :: es) t (a :: vs)

theorem Operands.length (args : Operands p b s es t xs) : xs.length = es.length := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Finishes.data {vs : List Atom}
    (run : Finishes p s (.arguments b .data es vs i) t [a]) :
    ∃ ys, Operands p b s es t ys ∧ a = .expression (vs ++ ys) := by
  induction es generalizing s vs i with
  | nil =>
    obtain ⟨_ | n, m, ok⟩ := run
    · contradiction
    change Except.ok (ε := Stop) (s, [Atom.expression vs]) = .ok (t, [a]) at ok
    cases ok
    exact ⟨[], .nil _, by simp⟩
  | cons x es ih =>
    obtain ⟨u, v, arg, more⟩ := run.arg rfl
    obtain ⟨ys, tail, eq⟩ := ih more
    exact ⟨v :: ys, .cons arg tail, by simpa using eq⟩

theorem Gives.construct (ordinary : DeclarativeSpec.controlForm (form head es) = false)
    (inert : callable p head = false) (run : Gives p s b (form head es) t a) :
    ∃ vs, Operands p b s es t vs ∧ a = form head vs := by
  have move : Jump p s (.evaluate b (form head es))
      (.arguments b .data (.symbol head :: es) [] 0) :=
    ⟨.data_enter rfl ordinary inert, fun _ =>
      .data_enter ((control_agreement _).trans ordinary) inert⟩
  have shape : plan p s (.evaluate b (form head es)) =
      .jump (.arguments b .data (.symbol head :: es) [] 0) move := by
    rw [plan]
    change expressionPlan p s b (.expression (.symbol head :: es)) = _
    rw [expressionPlan]
    · unfold form at ordinary
      unfold callable at inert
      rw [headed, dite_eq_left ordinary, dite_eq_right (Bool.eq_false_iff.mp inert)]
      rfl
    all_goals
      intros
      subst head
      subst es
      contradiction
  obtain ⟨u, v, symbol, rest⟩ := (run.jump move shape).arg rfl
  obtain ⟨rfl, rfl⟩ := symbol.symbol
  exact rest.data

theorem Gives.unary (ordinary : DeclarativeSpec.controlForm (form head [e]) = false)
    (inert : callable p head = false) (run : Gives p s b (form head [e]) t a) :
    ∃ x, Gives p s b e t x ∧ a = form head [x] := by
  obtain ⟨_, args, rfl⟩ := Gives.construct ordinary inert run
  cases args with
  | cons first tail =>
    cases tail
    exact ⟨_, first, rfl⟩

theorem Gives.binary (ordinary : DeclarativeSpec.controlForm (form head [e, body]) = false)
    (inert : callable p head = false) (run : Gives p s b (form head [e, body]) t a) :
    ∃ u x y, Gives p s b e u x ∧ Gives p u b body t y ∧ a = form head [x, y] := by
  obtain ⟨_, args, rfl⟩ := Gives.construct ordinary inert run
  cases args with
  | cons first tail =>
    cases tail with
    | cons second done =>
      cases done
      exact ⟨_, _, _, first, second, rfl⟩

theorem Invokes.with_caller (run : Invokes p s head es t xs) (env : Subst) (k : Nat) :
    Finishes p s (.arguments env (.function head) [] es k) t xs := by
  obtain ⟨b, i, _ | n, m, ok⟩ := run
  · contradiction
  refine ⟨n+1, m, ?_⟩
  simp only [eval, plan, application] at ok ⊢
  split <;> rename_i io
  · rw [dite_eq_left io] at ok
    split <;> rename_i known
    · rw [dite_eq_left known] at ok
      split <;> split at ok <;> simp_all [execute]
      grind
    · rw [dite_eq_right known] at ok
      split <;> rename_i arity
      · rw [dite_eq_left arity] at ok
        exact ok
      · rw [dite_eq_right arity] at ok
        contradiction
  · rw [dite_eq_right io] at ok
    contradiction

theorem FunctionAt.invocation (h : FunctionAt p head 1)
    (ordinary : DeclarativeSpec.controlForm (form head [quoteAtom e]) = false)
    (run : Invokes p s head [e] t xs) :
    Agrees p .collect s (.evaluate [] (form head [quoteAtom e])) t xs :=
  h.call ordinary (Returns.arg (Returns.quoteAtom p s e) (h.eager 0 (by decide))
    (run.with_caller [] 1).agrees)

end Mettapedia.Languages.MeTTa.PeTTa.Serial
