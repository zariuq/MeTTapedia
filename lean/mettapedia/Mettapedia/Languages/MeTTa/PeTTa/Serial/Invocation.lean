module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Eval

/-!
# Calling an equation and collecting matches

The caller can use a value obtained in a different invocation without
evaluating it again. A collected query observes all matching occurrences in
the order stored, including every copy of a repeated row.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

variable {p : Program} {s t u : State} {b : Subst} {m : Use}
  {e a body pat space : Atom} {xs ys rows : List Atom} {head : String}

def form (head : String) (args : List Atom) : Atom := .expression (.symbol head :: args)

abbrev Returns (p : Program) (s : State) (b : Subst) (e : Atom) (t : State)
    (xs : List Atom) := Agrees p .argument s (.evaluate b e) t xs

abbrev Applies (p : Program) (s : State) (head : String) (values : List Atom)
    (t : State) (xs : List Atom) :=
  ∀ (env : Subst) (i : Nat), Agrees p .argument s (.arguments env (.function head) [] values i) t xs

/-- All syntactic premises of an eager, non-primitive saturated call. -/
structure FunctionAt (p : Program) (head : String) (arity : Nat) : Prop where
  ordinary : Eval.ioHead head = false
  authored : StdLib.known head = false
  saturated : arity ∈ Eval.arities p head
  eager : ∀ i, i < arity → Eval.argumentIsRaw p head i = false

theorem FunctionAt.present {n : Nat} (h : FunctionAt p head n) :
    p.equations.any (·.head == head) = true := by
  obtain ⟨eq, mem, _⟩ := List.mem_map.mp h.saturated
  exact List.any_eq_true.mpr ⟨eq, List.mem_filter.mp mem⟩

theorem FunctionAt.applies {vs : List Atom} (h : FunctionAt p head vs.length)
    (select : equations p head vs = [.evaluate b body])
    (done : Returns p s b body t xs) : Applies p s head vs t xs := by
  intro env i
  apply (select_equations head vs i h.ordinary h.authored h.saturated).agrees
  rw [select]
  exact Sequence.one done

theorem FunctionAt.miss {vs : List Atom} (h : FunctionAt p head vs.length)
    (select : equations p head vs = []) : Applies p s head vs s [] := by
  intro env i
  apply (select_equations head vs i h.ordinary h.authored h.saturated).agrees
  rw [select]
  exact Sequence.nil _ _ _

theorem Returns.variable (p : Program) (s : State) (b : Subst) (name : String) :
    Returns p s b (.var name) s [applySubst b (.var name)] :=
  ⟨Eval.variable_returns _ _ _ _, fun _ _ => .next .variable⟩

theorem Returns.symbol (p : Program) (s : State) (b : Subst) (name : String) :
    Returns p s b (.symbol name) s [.symbol name] :=
  ⟨Eval.symbol_returns _ _ _ _, fun _ _ => .next .symbol⟩

theorem Returns.arg {target : Eval.Target} {vs rest : List Atom} {i : Nat}
    (arg : Returns p s b e u [a]) (demanded : EagerDFS.rawArgument p target i = false)
    (tail : Agrees p m u (.arguments b target rest (vs ++ [a]) (i+1)) t xs) :
    Agrees p m s (.arguments b target (e :: rest) vs i) t xs := by
  have enter : Push p s (.arguments b target (e :: rest) vs i) (.evaluate b e)
      (.argument b target rest vs i) :=
    ⟨by cases target <;> exact .evaluated_argument rfl demanded, fun _ => .evaluated_argument demanded⟩
  exact enter.agrees arg rfl (Sequence.one tail)

theorem FunctionAt.call {args : List Atom} (h : FunctionAt p head args.length)
    (notControl : DeclarativeSpec.controlForm (form head args) = false)
    (result : Agrees p m s (.arguments b (.function head) args [] 0) t xs) :
    Agrees p m s (.evaluate b (form head args)) t xs := by
  have known : (Eval.ioHead head || StdLib.known head ||
      p.equations.any (·.head == head)) = true := by rw [h.present, Bool.or_true]
  have jump : Jump p s (.evaluate b (form head args))
      (.arguments b (.function head) args [] 0) :=
    ⟨.call_enter rfl notControl known, fun _ =>
      .call_enter ((control_agreement _).trans notControl) known⟩
  exact jump.agrees result

theorem FunctionAt.unary (h : FunctionAt p head 1)
    (notControl : DeclarativeSpec.controlForm (form head [e]) = false)
    (arg : Returns p s b e u [a]) (act : Applies p u head [a] t xs) :
    Returns p s b (form head [e]) t xs :=
  h.call notControl (Returns.arg arg (h.eager 0 (by decide)) (act b 1))

theorem FunctionAt.binary {f v : Atom} {r : State} (h : FunctionAt p head 2)
    (notControl : DeclarativeSpec.controlForm (form head [e, f]) = false)
    (arg : Returns p s b e u [a]) (arg' : Returns p u b f r [v])
    (act : Applies p r head [a, v] t xs) :
    Returns p s b (form head [e, f]) t xs :=
  h.call notControl (Returns.arg arg (h.eager 0 (by decide))
    (Returns.arg arg' (h.eager 1 (by decide)) (act b 2)))

theorem Returns.bind {bound : Subst} (first : Returns p s b e u [a])
    (test : SpaceSemantics.matchBinding b pat a = some bound)
    (rest : Returns p u bound body t xs) :
    Returns p s b (form "let" [pat, e, body]) t xs := by
  have enter : Push p s (.evaluate b (form "let" [pat, e, body])) (.evaluate b e)
      (.bind b pat body) := ⟨.let_enter rfl, fun _ => .let_enter⟩
  exact enter.agrees first (by simp [resume, resumeOne, test]) (.one rest)

theorem Returns.querySequence (p : Program) (s : State) (b : Subst)
    (pat body : Atom) (value : Subst → Atom)
    (produce : ∀ row bound, SpaceSemantics.matchValue b pat row = some bound →
      Returns p s bound body s [value bound]) (rows : List Atom) :
    Sequence p .collect s (query b rows pat body) s
      (rows.filterMap fun row => (SpaceSemantics.matchValue b pat row).map value) := by
  induction rows with
  | nil => exact .nil _ _ _
  | cons row rest ih =>
    cases matched : SpaceSemantics.matchValue b pat row with
    | none => simpa [query, matched] using ih
    | some bound =>
      simpa only [query, List.filterMap_cons, matched, Option.map_some,
        List.singleton_append] using Sequence.cons (produce row bound matched).top ih

theorem Returns.query (first : Returns p s b space u [a])
    (found : (Effects.readHandle a >>= u.read) = some rows)
    (value : Subst → Atom)
    (produce : ∀ row bound, SpaceSemantics.matchValue b pat row = some bound →
      Returns p u bound body u [value bound]) :
    Returns p s b (form "collapse" [form "match" [space, pat, body]]) u
      [.expression (rows.filterMap fun row => (SpaceSemantics.matchValue b pat row).map value)] := by
  have enter : Push p s (.evaluate b (form "match" [space, pat, body])) (.evaluate b space)
      (.query b pat body) := ⟨.query_enter rfl, fun _ => .query_enter⟩
  exact Agrees.collapse (enter.agrees first (by rw [resume, resumeOne, found]; rfl)
    (Returns.querySequence p u b pat body value produce rows))

/-- A structural interface to one source equation. This excludes every other
equation with that head, including one that a caller might enable by writing
to a cell. Shape checks concern the loaded syntax alone. -/
structure Definition (p : Program) (head : String) (params : List Atom) (body : Atom) : Prop where
  ordinary : Eval.ioHead head = false
  authored : StdLib.known head = false
  eager : p.declarations = []
  only : p.equations.filter (·.head == head) = [⟨head, params, body⟩]

variable {params vs : List Atom}

theorem Definition.dispatch (h : Definition p head params body) :
    FunctionAt p head params.length := by
  refine ⟨h.ordinary, h.authored, ?_, ?_⟩
  · simp [Eval.arities, h.only]
  · intro i _
    simp [Eval.argumentIsRaw, h.authored, h.eager]

theorem Definition.select (h : Definition p head params body) (vs : List Atom) :
    equations p head vs =
      ((SpaceSemantics.matchValue.matchValues [] params vs).map
        (fun env => Control.evaluate env body)).toList := by
  rw [equations, EagerDFS.equationBranches, Eval.clauses_use_only_the_named_equations, h.only]
  simp only [List.filterMap_cons]
  cases SpaceSemantics.matchValue.matchValues [] params vs <;> rfl

theorem Definition.invoke (h : Definition p head params body)
    (binding : SpaceSemantics.matchValue.matchValues [] params vs = some b)
    (done : Returns p s b body t xs) : Applies p s head vs t xs := by
  have f := h.dispatch
  rw [Eval.matchValues_length binding] at f
  apply f.applies _ done
  rw [h.select, binding]
  rfl

theorem Definition.miss (h : Definition p head params body)
    (saturated : params.length = vs.length)
    (unmatched : SpaceSemantics.matchValue.matchValues [] params vs = none) :
    Applies p s head vs s [] := by
  have f := h.dispatch
  rw [saturated] at f
  apply f.miss
  rw [h.select, unmatched]
  rfl

def quoteAtom (x : Atom) := form "quote" [x]

theorem Returns.quoteAtom (p : Program) (s : State) (x : Atom) :
    Returns p s [] (Serial.quoteAtom x) s [x] := by
  have h : Returns p s [] (Serial.quoteAtom x) s [applySubst [] x] :=
    ⟨Eval.quote_returns _ _ _ _, fun _ _ => .next .quote_enter⟩
  rwa [Mettapedia.Languages.ProcessCalculi.MORK.applySubst_nil] at h

/-- A common exact observation law for an expression in an arbitrary
environment. The scalar statement makes no assumption on a budget. -/
theorem Returns.completed (h : Returns p s b e t xs) (after : State) (answers : List Atom) :
    (DeclarativeSpec.Runs p {state := s, control := .evaluate b e}
      (.complete after answers [] []) ↔ after = t ∧ answers = xs) ∧
    ((∃ n, EagerDFS.run p n (pending (world s) [⟨.evaluate b e, []⟩]) =
      .complete (closed (world after) answers)) ↔ after = t ∧ answers = xs) := by
  have equal : closed (world after) answers = closed (world t) xs ↔ after = t ∧ answers = xs := by
    constructor
    · intro eq
      exact ⟨congrArg (fun cfg : EagerDFS.Configuration => cfg.world.state) eq,
        congrArg EagerDFS.answers eq⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  constructor
  · exact (h.exact.1 _ _ _ _).trans (by simp)
  · exact (h.exact.2 _).trans equal

end Mettapedia.Languages.MeTTa.PeTTa.Serial
