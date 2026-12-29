module

public import Mettapedia.Validation.Lean.PeTTa.Witnesses
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Cases

/-!
# Finishing a document

A nonempty record sequence requires at least one declaration. Every
export requires a unique response to the driver's own end message.
The displayed count comes from the driver.
In the conditional form the listed names come from spelling out the
assumptions returned by the kernel.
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

def number (n : Nat) : Atom := .grounded (.int n)
def assuming (cs : Atom) := form "Assuming" [cs]

def verified (n : Nat) : Option Atom → Atom
  | none => form "Verified" [number n]
  | some cs => form "Verified" [number n, assuming cs]

def ReportsSuccess (a : Atom) := ∃ fields, a = form "Verified" fields

theorem verified_success (n : Nat) (cs : Option Atom) : ReportsSuccess (verified n cs) := by
  cases cs <;> exact ⟨_, rfl⟩

theorem verified_inj {n m : Nat} {xs ys : Option Atom}
    (eq : verified n xs = verified m ys) : n = m ∧ xs = ys := by
  cases xs <;> cases ys <;> simp [verified, number, form, assuming] at * <;> assumption

theorem ReportsSuccess.other {p : Program} {s t : State} {b : Subst}
    {head : String} {es : List Atom} {a : Atom} (success : ReportsSuccess a)
    (different : head ≠ "Verified") (ordinary : DeclarativeSpec.controlForm (form head es) = false)
    (data : Serial.callable p head = false)
    (run : Gives p s b (form head es) t a) : False := by
  obtain ⟨fields, rfl⟩ := success
  obtain ⟨_, _, eq⟩ := Gives.construct ordinary data run
  exact different (by simpa [form] using (List.cons.inj (Atom.expression.inj eq)).1.symm)

namespace EndSyntax

def empty := form "Refused" [number 0, .symbol "End"]
def reply := form "collapse" [form "kernel:hear" [.symbol "End"]]
def spelled := form "let" [.var "names", form "check:spelled-all" [.var "cs"],
  form "Verified" [.var "n", assuming (.var "names")]]
def rows (last : Atom) : Cases := [
  (singletonPattern (assuming (.expression [])), form "Verified" [.var "n"]),
  (singletonPattern (assuming (.var "cs")), spelled),
  (last, form "Refused" [.var "n", .symbol "End"])]
def body (last : Atom) :=
  form "if" [form "==" [.var "n", number 0], empty, casesOn reply (rows last)]

end EndSyntax

structure EndCode (p : Program) : Prop where
  equation : ∃ last, Definition p "check:end" [.var "n"] (EndSyntax.body last)
  hear : FunctionAt p "kernel:hear" 1
  spelling : FunctionAt p "check:spelled-all" 1
  verifiedData : Serial.callable p "Verified" = false
  refusedData : Serial.callable p "Refused" = false
  assumingData : Serial.callable p "Assuming" = false

inductive Finished (p : Program) : State → Nat → State → Atom → Prop
  | bare {s t : State} {n : Nat} : 0 < n →
      Invokes p s "kernel:hear" [.symbol "End"] t [assuming (.expression [])] →
      Finished p s n t (verified n none)
  | names {s u t : State} {n : Nat} {ids spelling : Atom} : 0 < n →
      ids ≠ .expression [] →
      Invokes p s "kernel:hear" [.symbol "End"] u [assuming ids] →
      Invokes p u "check:spelled-all" [ids] t [spelling] →
      Finished p s n t (verified n (some spelling))

variable {p : Program} {s t : State} {n : Nat} {ans : Atom}

theorem Finished.count {reported : Nat} {extra : Option Atom}
    (h : Finished p s n t (verified reported extra)) : reported = n ∧ 0 < n := by
  generalize eq : verified reported extra = result at h
  cases h with
  | bare positive _ | names positive _ _ _ => exact ⟨(verified_inj eq).1, positive⟩

theorem EndCode.function (code : EndCode p) : FunctionAt p "check:end" 1 := by
  obtain ⟨_, source⟩ := code.equation
  exact source.dispatch

open EndSyntax in
private theorem EndCode.present (code : EndCode p) (positive : 0 < n)
    {ids : Atom} (different : ids ≠ .expression [])
    (heard : Invokes p s "kernel:hear" [.symbol "End"] t [assuming ids])
    {final : State}
    (run : Gives p t [("cs",ids),("n",number n)] spelled final ans) :
    Finished p s n final ans := by
  obtain ⟨u, names, env, read, bound, result⟩ := Gives.bind run
  have displayed := Gives.argument read code.spelling rfl (v := ids) rfl
  have eq : env = [("names", names), ("cs", ids), ("n", number n)] :=
    Option.some.inj (bound.symm.trans (by with_unfolding_all rfl))
  subst env
  obtain ⟨mid, amount, list, first, rest, resultEq⟩ := Gives.binary rfl code.verifiedData result
  obtain ⟨same, size⟩ := first.lookup (v := number n) rfl
  subst mid amount ans
  obtain ⟨printed, value, listEq⟩ := Gives.unary rfl code.assumingData rest
  obtain ⟨same, listed⟩ := value.lookup (v := names) rfl
  subst final list printed
  exact .names positive different heard displayed

open EndSyntax in
theorem EndCode.finish (code : EndCode p) (success : ReportsSuccess ans)
    (run : Invokes p s "check:end" [number n] t [ans]) : Finished p s n t ans := by
  obtain ⟨last, source⟩ := code.equation
  obtain ⟨u, cond, test, chosen⟩ := Gives.branch (source.unary_var run)
  obtain ⟨middle, x, y, left, right, result⟩ := Gives.equal test
  obtain ⟨same, xEq⟩ := left.lookup (v := number n) rfl
  obtain ⟨uEq, yEq⟩ := right.grounded
  subst middle u x y cond
  by_cases zero : n = 0
  · subst n
    rw [ite_eq_left (by rfl)] at chosen
    exact (success.other (by decide) rfl code.refusedData chosen).elim
  have positive : 0 < n := Nat.pos_of_ne_zero zero
  have different : (Effects.boolean (number n == .grounded (.int ((0 : Nat) : Int))) ==
      Effects.boolean true) ≠ true := by simp [number, Effects.boolean, zero]
  rw [ite_eq_right different] at chosen
  obtain ⟨mid, values, bound, action, call, selected, response⟩ := Gives.collectCases chosen
  simp only [rows] at selected
  rcases Serial.select_cons selected with ⟨one, rfl⟩ | ⟨other, tail⟩
  · obtain ⟨reply, rfl, pattern⟩ := Serial.singleton_match one
    obtain ⟨ids, rfl, emptyIds⟩ := Serial.capture_form (by decide) pattern
    obtain ⟨rfl, rfl⟩ := Serial.match_empty emptyIds
    obtain ⟨arg, _, argProof, heard⟩ := code.hear.unary_inv rfl call
    obtain ⟨rfl, rfl⟩ := argProof.symbol
    obtain ⟨_, count, rfl⟩ := Gives.unary rfl code.verifiedData response
    obtain ⟨rfl, rfl⟩ := count.lookup (v := number n) rfl
    exact .bare positive heard
  · rcases Serial.select_cons tail with ⟨one, rfl⟩ | ⟨_, failed⟩
    · obtain ⟨reply, rfl, pattern⟩ := Serial.singleton_match one
      obtain ⟨ids, rfl, capture⟩ := Serial.capture_form (by decide) pattern
      have nonempty : ids ≠ .expression [] := by
        intro eq
        subst ids
        have ok : matchValue [("n",number n)]
            (singletonPattern (assuming (.expression []))) (.expression [assuming (.expression [])]) =
            some [("n",number n)] := by with_unfolding_all rfl
        cases other.symm.trans ok
      have env := Serial.fresh_value (by rfl) capture
      subst bound
      obtain ⟨_, _, argProof, heard⟩ := code.hear.unary_inv rfl call
      obtain ⟨rfl, rfl⟩ := argProof.symbol
      exact code.present positive nonempty heard response
    · obtain ⟨_, rfl⟩ := Serial.select_single failed
      exact (success.other (by decide) rfl code.refusedData response).elim

/-- A header can be the whole export. It has a separate closing
question which demands a single reply with an empty assumption list. -/
def EndSyntax.headerOnly (last : Atom) := casesOn EndSyntax.reply [
  (singletonPattern (assuming (.expression [])), verified 0 none),
  (last, EndSyntax.empty)]

/-- A nonempty record sequence must reach a declaration. With no
records, closure needs the same kernel end message and no assumptions. -/
inductive DocumentEnd (p : Program) (s : State) : List Atom → Nat → State → Atom → Prop
  | header {t : State} : Invokes p s "kernel:hear" [.symbol "End"] t [assuming (.expression [])] →
      DocumentEnd p s [] 0 t (verified 0 none)
  | declared {rs : List Atom} {n : Nat} {t : State} {a : Atom} :
      Finished p s n t a → DocumentEnd p s rs n t a

theorem DocumentEnd.count {rs : List Atom} {reported : Nat} {extra : Option Atom}
    (h : DocumentEnd p s rs n t (verified reported extra)) :
    reported = n ∧ (n = 0 → rs = [] ∧ extra = none) := by
  generalize eq : verified reported extra = result at h
  cases h with
  | header =>
    obtain ⟨rfl, rfl⟩ := verified_inj eq
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | declared done =>
    subst result
    obtain ⟨count, pos⟩ := done.count
    exact ⟨count, fun zero => absurd zero (Nat.ne_of_gt pos)⟩

theorem EndCode.header (code : EndCode p) {last : Atom}
    (source : Definition p "check:empty-export" [] (EndSyntax.headerOnly last))
    (success : ReportsSuccess ans)
    (run : Invokes p s "check:empty-export" [] t [ans]) :
    DocumentEnd p s [] 0 t ans := by
  have body := source.invoked (b := []) (by simp [matchValue.matchValues]) run
  obtain ⟨mid, values, bound, action, call, selected, response⟩ := Gives.collectCases body
  rcases Serial.select_cons selected with ⟨one, rfl⟩ | ⟨_, failed⟩
  · obtain ⟨reply, rfl, pattern⟩ := Serial.singleton_match one
    obtain ⟨ids, rfl, emptyIds⟩ := Serial.capture_form (by decide) pattern
    obtain ⟨rfl, rfl⟩ := Serial.match_empty emptyIds
    obtain ⟨arg, _, argProof, heard⟩ := code.hear.unary_inv rfl call
    obtain ⟨rfl, rfl⟩ := argProof.symbol
    obtain ⟨_, eq, rfl⟩ := Gives.unary rfl code.verifiedData response
    obtain ⟨rfl, rfl⟩ := eq.grounded
    exact .header heard
  · obtain ⟨_, rfl⟩ := Serial.select_single failed
    exact (success.other (by decide) rfl code.refusedData response).elim

end Mettapedia.Validation.Lean.PeTTa
