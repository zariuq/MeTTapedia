module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Compose
public import Mettapedia.Validation.Lean.PeTTa.ParameterCheck

/-!
# Actions on lists of kernel data

A list traversal calls the named action on each element in order.
The test traversals stop at the first deciding answer. The forward
results below specialize to typed input lists and arbitrary read-only
actions. The converse for mapping retains every intermediate store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace ListSyntax

def cases (nil cons : Atom) := casesOn (.var "xs") [
  (.expression [], nil), (form "cons" [.var "x",.var "more"],cons)]
def mapTail := form "kernel:each" [.var "f", .var "more"]
def mapStep := form "cons" [TestSyntax.action (.var "f") (.var "x"), mapTail]
def each := cases (.expression []) mapStep
def anyStep := form "if" [TestSyntax.action (.var "test") (.var "x"), Effects.boolean true,
  form "kernel:some" [.var "test", .var "more"]]
def any := cases (Effects.boolean false) anyStep
def appendStep := form "cons" [.var "x", form "kernel:append" [.var "more",.var "ys"]]
def env (arg : String) (f : Atom) (xs : List Atom) : Subst :=
  [("xs",.expression xs), (arg, f)]
def bound (arg : String) (f x : Atom) (xs : List Atom) : Subst :=
  [("more",.expression xs),("x",x)] ++ env arg f (x :: xs)

end ListSyntax

structure ListCode (p : Program) : Prop where
  action : FunctionAt p "kernel:do" 2
  map : Definition p "kernel:each" [.var "f",.var "xs"] ListSyntax.each
  all : Definition p "kernel:every" [.var "test",.var "xs"] GroundSyntax.every
  any : Definition p "kernel:some" [.var "test",.var "xs"] ListSyntax.any
  append : Definition p "kernel:append" [.var "xs",.var "ys"] NameSyntax.appendBody

open ListSyntax (env bound)

variable {p : Program} {s t : State} {a b x f : Atom} {xs ys : List Atom}

theorem ListCode.append_values (code : ListCode p) (s : State) (xs ys : List Atom) :
    Applies p s "kernel:append" [.expression xs,.expression ys] s [.expression (xs ++ ys)] := by
  induction xs with
  | nil =>
    let base : Subst := [("ys",.expression ys),("xs",.expression [])]
    apply code.append.invoke (b := base) (by with_unfolding_all rfl)
    apply Returns.cases (bound := base) (code := .var "ys")
      (Returns.lookup _ _ (a := .expression []) rfl)
    · with_unfolding_all rfl
    · exact Returns.lookup _ _ rfl
  | cons x xs ih =>
    let base : Subst := [("ys",.expression ys),("xs",.expression (x :: xs))]
    let next : Subst := [("more",.expression xs),("x",x)] ++ base
    apply code.append.invoke (b := base) (by with_unfolding_all rfl)
    apply Returns.cases (bound := next) (code := ListSyntax.appendStep)
      (Returns.lookup _ _ (a := .expression (x :: xs)) rfl)
    · with_unfolding_all rfl
    · apply Returns.cons
      · exact Returns.lookup _ _ rfl
      · exact code.append.dispatch.binary rfl (Returns.lookup _ _ rfl) (Returns.lookup _ _ rfl) ih

theorem ListCode.mapped {α : Type} (code : ListCode p) (s : State) (f : Atom)
    (input result : α → Atom) (xs : List α)
    (call : ∀ x ∈ xs, Applies p s "kernel:do" [f,input x] s [result x]) :
    Applies p s "kernel:each" [f,.expression (xs.map input)] s [.expression (xs.map result)] := by
  induction xs with
  | nil =>
    apply code.map.invoke (b := env "f" f []) (by with_unfolding_all rfl)
    apply Returns.cases (bound := env "f" f []) (code := .expression [])
      (Returns.lookup _ _ (a := .expression []) rfl)
    · with_unfolding_all rfl
    · exact Returns.empty _ _ _
  | cons x xs ih =>
    have step := call x List.mem_cons_self
    have tail := ih (fun z hz => call z (List.mem_cons_of_mem _ hz))
    apply code.map.invoke (b := env "f" f (input x :: xs.map input)) (by with_unfolding_all rfl)
    apply Returns.cases (bound := bound "f" f (input x) (xs.map input)) (code := ListSyntax.mapStep)
      (Returns.lookup _ _ (a := .expression (input x :: xs.map input)) rfl)
    · with_unfolding_all rfl
    · apply Returns.cons
      · exact code.action.binary rfl (Returns.lookup _ _ rfl) (Returns.lookup _ _ rfl) step
      · exact code.map.dispatch.binary rfl (Returns.lookup _ _ rfl) (Returns.lookup _ _ rfl) tail

namespace ListSyntax

def scanName (stop : Bool) := if stop then "kernel:some" else "kernel:every"
def scanStep (stop : Bool) := if stop then anyStep else GroundSyntax.more
def scan (stop : Bool) := cases (Effects.boolean (!stop)) (scanStep stop)
def test {α : Type} (stop : Bool) (pred : α → Bool) (items : List α) :=
  if stop then items.any pred else items.all pred

end ListSyntax

open ListSyntax (scanName scanStep scan test)

theorem ListCode.scan_source (code : ListCode p) (stop : Bool) :
    Definition p (scanName stop) [.var "test",.var "xs"] (scan stop) := by
  cases stop
  · exact code.all
  · exact code.any

theorem ListCode.predicate {α : Type} (code : ListCode p) (s : State) (stop : Bool) (f : Atom)
    (input : α → Atom) (pred : α → Bool) (xs : List α)
    (call : ∀ x ∈ xs, Applies p s "kernel:do" [f,input x] s [Effects.boolean (pred x)]) :
    Applies p s (scanName stop) [f,.expression (xs.map input)] s [Effects.boolean (test stop pred xs)] := by
  have source := code.scan_source stop
  induction xs with
  | nil =>
    apply source.invoke (b := env "test" f []) (by with_unfolding_all rfl)
    apply Returns.cases (bound := env "test" f []) (code := Effects.boolean (!stop))
      (Returns.lookup _ _ (a := .expression []) rfl)
    · with_unfolding_all rfl
    · cases stop <;> exact Returns.grounded _ _ _ _
  | cons x xs ih =>
    have step := call x List.mem_cons_self
    have tail := ih (fun z hz => call z (List.mem_cons_of_mem _ hz))
    apply source.invoke (b := env "test" f (input x :: xs.map input)) (by with_unfolding_all rfl)
    let localEnv := bound "test" f (input x) (xs.map input)
    apply Returns.cases (bound := localEnv) (code := scanStep stop)
      (Returns.lookup _ _ (a := .expression (input x :: xs.map input)) rfl)
    · with_unfolding_all rfl
    · have act : Returns p s localEnv (TestSyntax.action (.var "test") (.var "x"))
          s [Effects.boolean (pred x)] :=
        code.action.binary rfl (Returns.lookup _ _ rfl) (Returns.lookup _ _ rfl) step
      have later : Returns p s localEnv (form (scanName stop) [.var "test",.var "more"])
          s [Effects.boolean (test stop pred xs)] :=
        source.dispatch.binary (by cases stop <;> rfl) (Returns.lookup _ _ rfl)
          (Returns.lookup _ _ rfl) tail
      cases stop <;> apply Returns.branch act <;>
        cases bit : pred x <;> simp [test, bit, scanName] at later ⊢
      all_goals first | exact later | exact Returns.grounded _ _ _ _

/-- All input and output elements, through the actual intermediate states. -/
inductive Traversal (p : Program) (f : Atom) : State → List Atom → State → List Atom → Prop
  | empty (s : State) : Traversal p f s [] s []
  | next {s t u : State} {x a : Atom} {xs ys : List Atom} :
      Invokes p s "kernel:do" [f,x] u [a] →
      Traversal p f u xs t ys → Traversal p f s (x::xs) t (a::ys)

theorem ListCode.traversal (code : ListCode p)
    (run : Invokes p s "kernel:each" [f,x] t [a]) :
    ∃ xs ys, x = .expression xs ∧ a = .expression ys ∧ Traversal p f s xs t ys := by
  induction x using WellFounded.induction (measure (fun v : Atom => sizeOf v)).wf
      generalizing s a with
  | h x ih =>
    obtain ⟨mid, value, env, action, arg, chosen, act⟩ :=
      Gives.casesOn (code.map.binary_vars (by decide) run)
    obtain ⟨same, input⟩ := arg.lookup (v := x) rfl
    subst mid value
    rcases Serial.select_cons chosen with ⟨empty, rfl⟩ | ⟨_, more⟩
    · obtain ⟨rfl, _⟩ := Serial.match_empty empty
      obtain ⟨rfl, rfl⟩ := act.empty_data
      exact ⟨[], [], rfl, rfl, .empty _⟩
    obtain ⟨fields, rfl⟩ := Serial.select_single more
    obtain ⟨x, xs, rfl, first, rest⟩ := Serial.matched_cons_vars fields
    have fn := SpaceSemantics.matchValue_lookup_extends fields "f" f rfl
    obtain ⟨u, v, vs, head, tail, rfl⟩ := Gives.cons act
    have item := head.arguments code.action rfl fn first
    have recurse := tail.arguments code.map.dispatch rfl fn rest
    obtain ⟨_, _, input, output, next⟩ := ih (.expression xs)
      (by change sizeOf (Atom.expression xs) < sizeOf (Atom.expression (x::xs)); simp) recurse
    cases input
    cases output
    exact ⟨_, _, rfl, rfl, .next item next⟩

theorem Traversal.length (h : Traversal p f s xs t ys) : xs.length = ys.length := by
  induction h <;> simp_all

theorem Traversal.read_only {α : Type} {src out : α → Atom}
    (tr : Traversal p f s xs t ys)
    (read : ∀ {s₁ s₂ : State} {e y : Atom}, Invokes p s₁ "kernel:do" [f,e] s₂ [y] →
      ∃ item, e = src item ∧ y = out item ∧ s₂ = s₁) :
    ∃ items : List α, xs = items.map src ∧ ys = items.map out ∧ t = s := by
  induction tr with
  | empty => exact ⟨[], rfl, rfl, rfl⟩
  | next step _ ih =>
    obtain ⟨item, rfl, rfl, eq⟩ := read step
    obtain ⟨items, rfl, rfl, same⟩ := ih
    exact ⟨item :: items, rfl, rfl, same.trans eq⟩

theorem ListCode.universes (code : ListCode p) (traversal : Universe.ParameterCode p)
    (run : Invokes p s "kernel:each" [Universe.Syntax.has,x] t [a]) :
    ∃ us : List Lean4Lean.VLevel, x = .expression (us.map Universe.term) ∧
      a = .expression (us.map (Effects.boolean ∘ Universe.uses)) ∧ t = s := by
  obtain ⟨xs, ys, rfl, rfl, trace⟩ := code.traversal run
  obtain ⟨us, rfl, rfl, same⟩ :=
    trace.read_only (src := Universe.term) (out := Effects.boolean ∘ Universe.uses)
      fun {_ _ x _} => traversal.inspect x
  exact ⟨us, rfl, rfl, same⟩

end Mettapedia.Validation.Lean.PeTTa
