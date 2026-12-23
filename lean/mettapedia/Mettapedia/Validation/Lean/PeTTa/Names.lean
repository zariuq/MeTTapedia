module

public import Mettapedia.Validation.Lean.PeTTa.Fields

/-!
# Recovering names from the pair table

The prefixes that a successful spelling call followed are recovered by
induction on its output length. This works even for an arbitrary starting
store. An unknown, ambiguous or cyclic chain cannot give a different
spelling. The result accounts for every assumption in order.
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

open Serial (rowsAt)

def pair (x y : Atom) := form "Pair" [x,y]

namespace NameSyntax

def appendBody := casesOn (.var "xs") [
  (.expression [], .var "ys"),
  (form "cons" [.var "x", .var "more"], form "cons" [.var "x",
    form "kernel:append" [.var "more", .var "ys"]])]
def query := form "collapse" [form "match" [.symbol "&kernel:pairs",
  form "Pair" [.var "a", .var "b", .var "c"], pair (.var "a") (.var "b")]]
def pattern := singletonPattern (pair (.var "prefix") (.var "part"))
def result := form "kernel:append" [form "check:spelled" [.var "prefix"],
    form "cons" [.var "part", .expression []]]
def body := form "if" [form "==" [.var "c", number 0], .expression [],
  form "let" [pattern, query, result]]
def allBindings := [Atom.expression [.var "name", form "check:spelled" [.var "c"]],
  Atom.expression [.var "names", form "check:spelled-all" [.var "more"]]]
def allResult := form "cons" [.var "name", .var "names"]
def allBody := casesOn (.var "cs") [
  (.expression [], .expression []),
  (form "cons" [.var "c", .var "more"], form "let*" [.expression allBindings, allResult])]

end NameSyntax

structure NameCode (p : Program) : Prop where
  append : Definition p "kernel:append" [.var "xs", .var "ys"] NameSyntax.appendBody
  spell : Definition p "check:spelled" [.var "c"] NameSyntax.body
  spellAll : Definition p "check:spelled-all" [.var "cs"] NameSyntax.allBody
  pairData : Serial.callable p "Pair" = false

variable {p : Program} {s t : State} {xs x y a c : Atom} {ys : List Atom}

theorem NameCode.append_list (code : NameCode p)
    (run : Invokes p s "kernel:append" [xs, .expression ys] t [a]) :
    ∃ prefixParts, xs = .expression prefixParts ∧ a = .expression (prefixParts ++ ys) ∧ t = s := by
  induction xs using WellFounded.induction (measure (fun a : Atom => sizeOf a)).wf
      generalizing s t a with
  | h xs ih =>
    obtain ⟨mid, value, env, action, arg, chosen, act⟩ :=
      Gives.casesOn (code.append.binary_vars (by decide) run)
    obtain ⟨same, input⟩ := arg.lookup (v := xs) rfl
    subst mid value
    rcases Serial.select_cons chosen with ⟨empty, rfl⟩ | ⟨_, second⟩
    · obtain ⟨rfl, rfl⟩ := Serial.match_empty empty
      obtain ⟨eq, out⟩ := act.lookup (v := .expression ys) rfl
      exact ⟨[], rfl, out, eq⟩
    · obtain ⟨fields, rfl⟩ := Serial.select_single second
      obtain ⟨v, vs, rfl, first, rest⟩ := Serial.matched_cons_vars fields
      have right := SpaceSemantics.matchValue_lookup_extends fields "ys" (.expression ys) rfl
      obtain ⟨before, result, values, start, tail, cons⟩ := act.cons
      obtain ⟨unchanged, term⟩ := start.lookup first
      subst before result
      have next := Gives.arguments tail code.append.dispatch rfl rest right
      obtain ⟨prefixParts, inputEq, out, equal⟩ :=
        ih (.expression vs) (by change sizeOf (Atom.expression vs) < sizeOf (Atom.expression (v :: vs)); simp) next
      cases inputEq
      cases out
      exact ⟨_, rfl, cons, equal⟩

/-- All matching decompositions, with multiplicity. -/
def reversePairs (s : State) (c : Atom) : List Atom :=
  (rowsAt s pairSlot).filterMap fun row =>
    (matchValue [("c",c)] (form "Pair" [.var "a", .var "b", .var "c"]) row).map
      fun b => pair (applySubst b (.var "a")) (applySubst b (.var "b"))

theorem NameCode.pair (code : NameCode p) (s : State) (b : Subst) :
    Returns p s b (PeTTa.pair (.var "a") (.var "b")) s
      [PeTTa.pair (applySubst b (.var "a")) (applySubst b (.var "b"))] := by
  have move : Serial.Jump p s (.evaluate b (PeTTa.pair (.var "a") (.var "b")))
      (.arguments b .data [.symbol "Pair", .var "a", .var "b"] [] 0) :=
    ⟨.data_enter rfl rfl code.pairData, fun _ => .data_enter rfl code.pairData⟩
  apply move.agrees
  apply Returns.arg (Returns.symbol p s b "Pair") rfl
  apply Returns.arg (Returns.variable p s b "a") rfl
  apply Returns.arg (Returns.variable p s b "b") rfl
  exact ⟨.step (.construct rfl) (.refl _), fun _ _ => .next .construct⟩

theorem NameCode.reverse (code : NameCode p) (s : State) (c : Atom) :
    Returns p s [("c", c)] NameSyntax.query s [.expression (reversePairs s c)] :=
  Returns.query (rows := rowsAt s pairSlot) (Returns.symbol _ _ _ "&kernel:pairs") rfl
    (fun b => PeTTa.pair (applySubst b (.var "a")) (applySubst b (.var "b")))
    (fun _ env _ => code.pair s env)

inductive Spells (s : State) : Atom → List Atom → Prop
  | anon : Spells s (number 0) []
  | next {c k part : Atom} {parts : List Atom} :
      c ≠ number 0 → reversePairs s c = [pair k part] →
      Spells s k parts → Spells s c (parts ++ [part])

theorem Spells.unique {as bs : List Atom} (h : Spells s c as) (k : Spells s c bs) : as = bs := by
  induction h generalizing bs with
  | anon => cases k <;> first | rfl | contradiction
  | next nonzero one _ ih =>
    cases k with
    | anon => contradiction
    | next _ other tail =>
      have same := one.symm.trans other
      simp only [pair, form, List.cons.injEq, Atom.expression.injEq, and_true, true_and] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [ih tail]

private def partsLength : Atom → Nat
  | .expression parts => parts.length
  | _ => 0

theorem NameCode.spell_one (code : NameCode p)
    (run : Invokes p s "check:spelled" [c] t [a]) :
    ∃ parts, a = .expression parts ∧ Spells s c parts ∧ t = s := by
  induction a using WellFounded.induction (measure partsLength).wf generalizing c s t with
  | h a ih =>
    obtain ⟨mid, value, test, chosen⟩ := Gives.branch (code.spell.unary_var run)
    obtain ⟨u, v, w, left, right, rfl⟩ := Gives.equal test
    obtain ⟨e₁, e₂⟩ := left.lookup (v := c) rfl
    obtain ⟨e₃, e₄⟩ := right.grounded
    subst v w mid u
    split at chosen
    · rename_i h
      have zero : c = number 0 := by simpa [Effects.boolean,number] using h
      subst c
      obtain ⟨same, eq⟩ := chosen.empty_data
      exact ⟨[], eq, .anon, same⟩
    · rename_i h
      have nonzero : c ≠ number 0 := by simpa [Effects.boolean,number] using h
      obtain ⟨visit, result, bound, query, binding, body⟩ := Gives.bind chosen
      obtain ⟨rfl, exactList⟩ := query.identify (code.reverse _ c)
      cases exactList
      rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by
        simp [NameSyntax.pattern, singletonPattern, form])] at binding
      obtain ⟨one, unique, matched⟩ := Serial.singleton_match binding
      obtain ⟨k, part, tmp, rfl, prefixBinding, partBinding⟩ := Serial.match_pair (by decide) matched
      have before := SpaceSemantics.matchValue_lookup_extends partBinding "prefix" k
        (Serial.matched_variable prefixBinding)
      obtain ⟨u, first, v, second, spells, addPart, append⟩ :=
        code.append.dispatch.binary_inv rfl body
      have smaller := spells.argument code.spell.dispatch rfl before
      obtain ⟨w, item, rest, start, finish, cons⟩ := addPart.cons
      obtain ⟨intro₁, intro₂⟩ := start.lookup (Serial.matched_variable partBinding)
      obtain ⟨rest₁, rest₂⟩ := finish.empty_data
      cases rest₂
      subst item v w
      subst second
      obtain ⟨parts, rfl, rfl, same⟩ := code.append_list append
      obtain ⟨_, eq, reads, identical⟩ := ih (.expression parts)
        (by change parts.length < (parts ++ [part]).length; simp) smaller
      cases eq
      exact ⟨_, rfl, .next nonzero unique reads, same.trans identical⟩

open NameSyntax (allResult)

theorem NameCode.spell_all (code : NameCode p) {ids : List Atom}
    (run : Invokes p s "check:spelled-all" [.expression ids] t [a]) :
    ∃ shown, a = .expression (shown.map Atom.expression) ∧
      List.Forall₂ (Spells s) ids shown ∧ t = s := by
  induction ids generalizing s t a with
  | nil =>
    obtain ⟨mid, value, env, action, arg, chosen, act⟩ :=
      Gives.casesOn (code.spellAll.unary_var run)
    obtain ⟨same, input⟩ := arg.lookup (v := .expression []) rfl
    subst mid value
    rcases Serial.select_cons chosen with ⟨_, rfl⟩ | ⟨fail, _⟩
    · obtain ⟨eq, out⟩ := act.empty_data
      exact ⟨[], out, .nil, eq⟩
    · simp [matchValue, matchValue.matchValues] at fail
  | cons c cs ih =>
    obtain ⟨mid, value, env, action, arg, chosen, act⟩ :=
      Gives.casesOn (code.spellAll.unary_var run)
    obtain ⟨same, input⟩ := arg.lookup (v := .expression (c :: cs)) rfl
    subst mid value
    rcases Serial.select_cons chosen with ⟨empty, _⟩ | ⟨_, more⟩
    · cases (Serial.match_empty empty).1
    obtain ⟨fields, rfl⟩ := Serial.select_single more
    obtain ⟨id, ids, eq, head, tail⟩ := Serial.matched_cons_vars fields
    cases eq
    have expanded := Gives.lets (e := form "let" [.var "name", form "check:spelled" [.var "c"],
      form "let" [.var "names", form "check:spelled-all" [.var "more"], allResult]]) act rfl
    obtain ⟨u, name, locals, spell, first, next⟩ := Gives.bind expanded
    have here := spell.argument code.spell.dispatch rfl head
    obtain ⟨parts, rfl, read, same⟩ := code.spell_one here
    subst u
    obtain ⟨v, names, final, rest, following, result⟩ := Gives.bind next
    have remains := Serial.binding_preserves first _ _ tail
    have there := rest.argument code.spellAll.dispatch rfl remains
    obtain ⟨shown, rfl, reads, same⟩ := ih there
    subst v
    obtain ⟨w, item, items, one, all, cons⟩ := Gives.cons result
    have recalled := Serial.binding_preserves following _ _ (Serial.bound_variable first)
    obtain ⟨eq, itemEq⟩ := one.lookup recalled
    subst w item
    obtain ⟨eq, itemsEq⟩ := all.lookup (Serial.bound_variable following)
    cases itemsEq
    exact ⟨parts :: shown, cons, .cons read reads, eq⟩

/-- The extra argument is absent exactly when there are no assumptions. -/
def displayed (names : List (List Atom)) : Option Atom :=
  if names.isEmpty then none else some (.expression (names.map Atom.expression))

theorem Finished.names_exact {n : Nat} {extra : Option Atom}
    (code : ResponseCode p) (spell : NameCode p)
    (finish : Finished p s n t (verified n extra)) :
    ∃ names, extra = displayed names ∧ List.Forall₂ (Spells s) (idsAt s) names ∧ t = s := by
  cases extra with
  | none =>
    have empty := (finish.empty_iff code).mp rfl
    refine ⟨[], rfl, empty ▸ .nil, ?_⟩
    generalize eq : verified n none = answer at finish
    cases finish with
    | bare _ heard => exact (code.end_exact heard).2.2
    | names => cases (verified_inj eq).2
  | some printed =>
    obtain ⟨nonempty, run⟩ := finish.disclosed code
    obtain ⟨shown, rfl, reads, same⟩ := spell.spell_all run
    refine ⟨shown, ?_, reads, same⟩
    generalize idsAt s = ids at nonempty reads
    cases reads with
    | nil => contradiction
    | cons => rfl

end Mettapedia.Validation.Lean.PeTTa
