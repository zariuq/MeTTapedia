module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Constructors

/-!
# Composing calls that return a single argument

A constructor, a primitive and a call to a user equation all evaluate
their strict arguments in the same order. Outputs carries the successive
states and the stronger, contextual result needed before resuming the
caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (Control Frame)
variable {p : Program} {s t u r : State} {b bound : Subst}
  {e a f v x y code : Atom} {head name : String} {es vs xs : List Atom}

inductive Outputs (p : Program) (b : Subst) : State → List Atom → State → List Atom → Prop
  | nil (s : State) : Outputs p b s [] s []
  | cons {s u t : State} {e a : Atom} {es vs : List Atom} :
      Returns p s b e u [a] → Outputs p b u es t vs →
      Outputs p b s (e :: es) t (a :: vs)

theorem Outputs.run {target : Eval.Target} {acc : List Atom} {i : Nat}
    (args : Outputs p b s es u vs)
    (strict : ∀ j, i ≤ j → j < i + es.length → EagerDFS.rawArgument p target j = false)
    (done : Agrees p .argument u (.arguments b target [] (acc ++ vs) (i+es.length)) t xs) :
    Agrees p .argument s (.arguments b target es acc i) t xs := by
  induction args generalizing acc i with
  | nil => simpa using done
  | cons act _ ih =>
    simp only [List.length_cons] at strict done
    apply Returns.arg act (strict _ le_rfl (by omega))
    apply ih
    · intro j lo hi
      apply strict <;> omega
    · simpa only [List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1] using done

theorem FunctionAt.invoke {k : Nat} (fn : FunctionAt p head k)
    (arity : es.length = k) (ordinary : DeclarativeSpec.controlForm (form head es) = false)
    (args : Outputs p b s es u vs) (result : Applies p u head vs t xs) :
    Returns p s b (form head es) t xs := by
  subst k
  apply fn.call ordinary
  apply args.run
  · intro j _ hj
    exact fn.eager _ (by simpa using hj)
  · simpa using result b es.length

theorem FunctionAt.ternary {g w : Atom} {q : State} (fn : FunctionAt p head 3)
    (ordinary : DeclarativeSpec.controlForm (form head [e,f,g]) = false)
    (left : Returns p s b e u [a]) (mid : Returns p u b f r [v]) (right : Returns p r b g q [w])
    (done : Applies p q head [a,v,w] t xs) : Returns p s b (form head [e,f,g]) t xs :=
  fn.invoke rfl ordinary (.cons left (.cons mid (.cons right (.nil _)))) done

theorem Returns.fields (args : Outputs p b s es u vs)
    (ordinary : DeclarativeSpec.controlForm (form head es) = false)
    (inert : callable p head = false) :
    Returns p s b (form head es) u [form head vs] := by
  have move : Jump p s (.evaluate b (form head es))
      (.arguments b .data (.symbol head :: es) [] 0) :=
    ⟨.data_enter rfl ordinary inert, fun _ =>
      .data_enter ((control_agreement _).trans ordinary) inert⟩
  apply move.agrees
  apply (Outputs.cons (Returns.symbol _ _ _ head) args).run (fun _ _ _ => rfl)
  exact ⟨.step (.construct rfl) (.refl _), fun _ _ => .next .construct⟩

theorem Returns.expression (args : Outputs p b s es u vs)
    (unheaded : ∀ head rest, es ≠ .symbol head :: rest) :
    Returns p s b (.expression es) u [.expression vs] := by
  have move : Jump p s (.evaluate b (.expression es)) (.arguments b .data es [] 0) :=
    ⟨.expression_enter rfl unheaded, fun _ => .expression_enter unheaded⟩
  apply move.agrees
  apply args.run (fun _ _ _ => rfl)
  exact ⟨.step (.construct rfl) (.refl _), fun _ _ => .next .construct⟩

theorem Returns.empty (p : Program) (s : State) (b : Subst) :
    Returns p s b (.expression []) s [.expression []] :=
  Returns.expression (.nil _) (by simp)

theorem Returns.field (ordinary : DeclarativeSpec.controlForm (form head [e]) = false)
    (inert : callable p head = false) (arg : Returns p s b e u [a]) :
    Returns p s b (form head [e]) u [form head [a]] :=
  Returns.fields (.cons arg (.nil _)) ordinary inert

theorem Returns.pair (ordinary : DeclarativeSpec.controlForm (form head [e,f]) = false)
    (inert : callable p head = false) (first : Returns p s b e u [a]) (last : Returns p u b f t [v]) :
    Returns p s b (form head [e,f]) t [form head [a,v]] :=
  Returns.fields (.cons first (.cons last (.nil _))) ordinary inert

theorem Returns.grounded (p : Program) (s : State) (b : Subst)
    (v : Mettapedia.Languages.MeTTa.OSLFCore.GroundedValue) :
    Returns p s b (.grounded v) s [.grounded v] :=
  ⟨Eval.grounded_returns _ _ _ _, fun _ _ => .next .grounded⟩

theorem Returns.lookup (p : Program) (s : State) (bound : b.lookup name = some a) :
    Returns p s b (.var name) s [a] := by
  simpa only [applySubst, bound, Option.getD_some] using Returns.variable p s b name

theorem Returns.branch {d : Bool} (cond : Returns p s b e u [Effects.boolean d])
    (next : Returns p u b (if d then x else y) t xs) :
    Returns p s b (form "if" [e,x,y]) t xs := by
  have enter : Push p s (.evaluate b (form "if" [e,x,y])) (.evaluate b e)
      (.branch b x y) := ⟨.if_enter rfl, fun _ => .if_enter⟩
  exact enter.agrees cond (by cases d <;> rfl) (.one next)

theorem Returns.cases {rows : SpaceSemantics.Cases} (arg : Returns p s b e u [a])
    (selected : SpaceSemantics.selectCase b a rows = some (bound,code))
    (body : Returns p u bound code t xs) :
    Returns p s b (casesOn e rows) t xs := by
  have enter : Push p s (.evaluate b (casesOn e rows)) (.evaluate b e) (.select b rows) :=
    ⟨.case_enter rfl (Eval.read_cases_encoded rows), fun _ => .case_enter (Eval.read_cases_encoded rows)⟩
  exact enter.agrees arg (by simp [resume, resumeOne, selected]) (.one body)

theorem Returns.builtin₂
    (ordinary : DeclarativeSpec.controlForm (form head [e,f]) = false)
    (nonIO : Eval.ioHead head = false)
    (known : StdLib.known head = true)
    (arg0 : Eval.argumentIsRaw p head 0 = false) (arg1 : Eval.argumentIsRaw p head 1 = false)
    (first : Returns p s b e u [a]) (last : Returns p u b f r [v])
    (call : StdLib.apply r head [a,v] = .ok (t, xs)) :
    Returns p s b (form head [e,f]) t xs := by
  have present : callable p head = true := by simp [callable, known]
  have jump : Jump p s (.evaluate b (form head [e,f]))
      (.arguments b (.function head) [e,f] [] 0) :=
    ⟨.call_enter rfl ordinary present, fun _ =>
      .call_enter ((control_agreement _).trans ordinary) present⟩
  apply jump.agrees
  apply Returns.arg (target := .function head) (i := 0) first arg0
  apply Returns.arg (target := .function head) (i := 1) last arg1
  exact primitive head [a, v] 2 nonIO known call

theorem Returns.equal (first : Returns p s b e u [a]) (last : Returns p u b f r [v]) :
    Returns p s b (form "==" [e,f]) r [Effects.boolean (a == v)] :=
  Returns.builtin₂ rfl rfl rfl rfl rfl first last rfl

theorem Returns.cons (first : Returns p s b e u [a]) (last : Returns p u b f r [.expression vs]) :
    Returns p s b (form "cons" [e,f]) r [.expression (a :: vs)] :=
  Returns.builtin₂ rfl rfl rfl rfl rfl first last rfl

theorem Returns.add {i j : Nat}
    (first : Returns p s b e u [.grounded (.int i)]) (last : Returns p u b f r [.grounded (.int j)]) :
    Returns p s b (form "+" [e,f]) r [.grounded (.int (i+j : Nat))] :=
  Returns.builtin₂ rfl rfl rfl rfl rfl first last rfl

theorem Returns.le {i j : Nat}
    (first : Returns p s b e u [.grounded (.int i)]) (last : Returns p u b f r [.grounded (.int j)]) :
    Returns p s b (form "<=" [e,f]) r [Effects.boolean (i ≤ j)] := by
  have result : StdLib.apply r "<=" [.grounded (.int i),.grounded (.int j)] =
      .ok (r,[Effects.boolean (i ≤ j)]) := by
    change Except.ok (ε := Effects.Fault) (r, [Effects.boolean ((i : Int) ≤ j)]) = _
    simp
  exact Returns.builtin₂ rfl rfl rfl rfl rfl first last result

theorem Returns.selected {rows : SpaceSemantics.Cases}
    (test : SpaceSemantics.selectCase b a rows = some (bound,code))
    (seen : b.lookup name = some a)
    (body : Returns p s bound code t xs) :
    Returns p s b (casesOn (.var name) rows) t xs :=
  Returns.cases (Returns.lookup _ _ seen) test body

theorem Applies.identified (h : Applies p s head vs t [a])
    (run : Invokes p s head vs u [x]) : u = t ∧ x = a := by
  simpa only [List.cons.injEq, and_true] using run.identify h

end Mettapedia.Languages.MeTTa.PeTTa.Serial
