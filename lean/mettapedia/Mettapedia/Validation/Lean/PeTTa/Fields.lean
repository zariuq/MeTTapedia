module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Constructors
public import Mettapedia.Validation.Lean.PeTTa.AssumptionRows

/-!
# Reading JSON fields as data

A lookup in the decoded export returns exactly the matching values in
their original order, with duplicate fields preserved. This permits the
format header to select the first and declaration fields to require one.
The text parser is outside this statement.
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

open Serial (matched_cons matched_variable match_pair)

def text (key : String) : Atom := .grounded (.string key)
def jsonPair (key value : Atom) := form "JsonPair" [key, value]
def jsonObject (fields : List Atom) := form "JsonObject" [.expression fields]

def fieldValue (key : Atom) : Atom → Option Atom
  | .expression [.symbol "JsonPair", name, value] => if name = key then some value else none
  | _ => none

def fieldValues (pairs : List Atom) (key : Atom) := pairs.filterMap (fieldValue key)

namespace FieldSyntax

def pattern := jsonPair (.var "key") (.var "x")
def head := form "cons" [pattern, .var "more"]
def recur := form "kernel:values" [.var "more", .var "key"]
def selection (wild : Atom) : Cases := [
  (.expression [], .expression []),
  (head, form "cons" [.var "x", recur]),
  (form "cons" [wild, .var "more"], recur)]
def body (wild : Atom) := casesOn (.var "pairs") (selection wild)
def env (pairs key : Atom) : Subst := [("key", key), ("pairs", pairs)]

end FieldSyntax

structure FieldCode (p : Program) : Prop where
  values : ∃ wild, Definition p "kernel:values" [.var "pairs", .var "key"] (FieldSyntax.body wild)

variable {p : Program} {s t : State} {args key ans : Atom}

namespace FieldSyntax

theorem present {value : Atom} {tail : List Atom} (pairs key : Atom) :
    (matchValue (env pairs key) head (.expression (jsonPair key value :: tail))).isSome = true := by
  let b := env pairs key
  have pair : matchValue b pattern (jsonPair key value) = some (("x", value) :: b) := by
    rw [show pattern = form "JsonPair" [.var "key", .var "x"] from rfl, jsonPair,
      Serial.match_tuple (by decide)]
    simp only [matchValue.matchValues, Serial.match_bound (key := "key") (b := b) (a := key) rfl,
      ite_true, bind, Option.bind, Serial.match_fresh (b := b) (name := "x") rfl]
  rw [head, Serial.match_cons_pair, pair]
  change (matchValue (("x", value) :: b) (.var "more") (.expression tail)).isSome = true
  rw [Serial.match_fresh (by rfl)]
  rfl

theorem missing {r : Atom} {rs : List Atom}
    (skipped : matchValue (env (.expression (r :: rs)) key) head (.expression (r :: rs)) = none) :
    fieldValue key r = none := by
  unfold fieldValue
  split
  · rename_i name value
    split
    · rename_i eq
      subst name
      have impossible := present (value := value) (tail := rs)
        (.expression (jsonPair key value :: rs)) key
      unfold jsonPair form at impossible
      rw [skipped] at impossible
      contradiction
    · rfl
  · rfl

end FieldSyntax

open FieldSyntax

theorem FieldCode.function (code : FieldCode p) : FunctionAt p "kernel:values" 2 := by
  obtain ⟨_, eq⟩ := code.values
  exact eq.dispatch

private theorem next_smaller (r : Atom) (rs : List Atom) :
    sizeOf (Atom.expression rs) < sizeOf (Atom.expression (r :: rs)) := by
  simp

theorem FieldCode.read (code : FieldCode p)
    (run : Invokes p s "kernel:values" [args, key] t [ans]) :
    ∃ fields, args = .expression fields ∧ ans = .expression (fieldValues fields key) ∧ t = s := by
  induction args using WellFounded.induction (measure (fun a : Atom => sizeOf a)).wf
      generalizing s t ans with
  | h pairs ih =>
    obtain ⟨wild, source⟩ := code.values
    have result := source.binary_vars (by decide) run
    obtain ⟨u, v, b, expr, which, selected, response⟩ := Gives.casesOn result
    obtain ⟨same, eq⟩ := which.lookup (v := pairs) rfl
    subst u v
    unfold selection at selected
    rcases Serial.select_cons selected with ⟨empty, rfl⟩ | ⟨_, more⟩
    · obtain ⟨rfl, rfl⟩ := Serial.match_empty empty
      obtain ⟨same, value⟩ := response.empty_data
      exact ⟨[], rfl, value, same⟩
    rcases Serial.select_cons more with ⟨matched, rfl⟩ | ⟨absent, last⟩
    · obtain ⟨entry, tail, temp, rfl, field, rest⟩ := matched_cons matched
      obtain ⟨k, value, mid, rfl, first, second⟩ := match_pair (by decide) field
      have keyFound := SpaceSemantics.matchValue_lookup_extends first "key" key rfl
      have same := Option.some.inj ((matched_variable first).symm.trans keyFound)
      subst k
      have slot := SpaceSemantics.matchValue_lookup_extends rest "x" value (matched_variable second)
      have keyAgain := SpaceSemantics.matchValue_lookup_extends matched "key" key rfl
      obtain ⟨u, x, xs, start, finish, cons⟩ := response.cons
      obtain ⟨unchanged, xEq⟩ := start.lookup slot
      subst u x
      have call := Gives.arguments finish code.function rfl (matched_variable rest) keyAgain
      obtain ⟨fields, tailEq, valuesEq, same⟩ :=
        ih (.expression tail) (next_smaller _ _) call
      cases tailEq
      cases valuesEq
      exact ⟨_, rfl, by simpa [fieldValues, jsonPair, form, fieldValue] using cons, same⟩
    · obtain ⟨matched, rfl⟩ := Serial.select_single last
      obtain ⟨r, rs, b', rfl, _, found⟩ := matched_cons matched
      have noField := missing (r := r) (rs := rs) (key := key) absent
      have keyAgain := SpaceSemantics.matchValue_lookup_extends matched "key" key rfl
      have call := Gives.arguments response code.function rfl (matched_variable found) keyAgain
      obtain ⟨fields, tailEq, valuesEq, same⟩ := ih (.expression rs) (next_smaller r rs) call
      cases tailEq
      exact ⟨_, rfl, by simpa [fieldValues, noField] using valuesEq, same⟩

namespace FieldSyntax

def firstArgs := [form "JsonObject" [.var "pairs"], Atom.var "key"]
def first := form "let" [form "cons" [.var "x", .var "_others"],
  form "kernel:values" [.var "pairs", .var "key"], .var "x"]
def metaArg := jsonObject [jsonPair (text "meta") (.var "meta")]
def version := form "check:first" [form "check:first" [.var "meta", text "format"], text "version"]

end FieldSyntax

structure VersionCode (p : Program) : Prop where
  fields : FieldCode p
  first : Definition p "check:first" firstArgs FieldSyntax.first
  version : Definition p "check:version" [metaArg] FieldSyntax.version

theorem VersionCode.first_field (code : VersionCode p)
    (read : Invokes p s "check:first" [args, key] t [ans]) :
    ∃ fields, args = jsonObject fields ∧ (fieldValues fields key).head? = some ans ∧ t = s := by
  obtain ⟨env, matchArgs, result⟩ := code.first.reached (values := [args,key]) rfl read
  have binds := SpaceSemantics.matchValues_sound matchArgs
  cases binds with
  | cons object tail =>
    cases tail with
    | cons keyRead done =>
      cases done
      obtain ⟨pairs, rfl, pRead⟩ := Serial.capture_form (by decide)
        (SpaceSemantics.matchValue_complete object)
      have pRef := keyRead.lookupExtends "pairs" pairs (matched_variable pRead)
      have kRef := matched_variable (SpaceSemantics.matchValue_complete keyRead)
      obtain ⟨u, values, bound, gather, pattern, headRead⟩ := Gives.bind result
      have call := Gives.arguments gather code.fields.function rfl pRef kRef
      obtain ⟨fields, rfl, rfl, rfl⟩ := code.fields.read call
      rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by simp [form])] at pattern
      obtain ⟨x, others, eq, found, _⟩ := Serial.matched_cons_vars pattern
      obtain ⟨rfl, rfl⟩ := headRead.lookup found
      exact ⟨fields, rfl, by rw [Atom.expression.inj eq]; rfl, rfl⟩

private theorem one_pattern {x a : Atom} {b bound : Subst}
    (h : matchValue b (.expression [x]) a = some bound) :
    ∃ y, a = .expression [y] ∧ matchValue b x y = some bound := by
  cases SpaceSemantics.matchValue_sound h with
  | atomic invalid _ => exact (invalid _ rfl).elim
  | expression _ fields =>
    cases fields with
    | cons item rest =>
      cases rest
      exact ⟨_, rfl, SpaceSemantics.matchValue_complete item⟩

/-- At the normalized boundary the first version wins, even when a key is
repeated. This describes the driver's actual header convention. -/
def Format (input version : Atom) (metadata : List Atom) : Prop :=
  ∃ format, input = jsonObject [jsonPair (text "meta") (jsonObject metadata)] ∧
    (fieldValues metadata (text "format")).head? = some (jsonObject format) ∧
    (fieldValues format (text "version")).head? = some version

theorem VersionCode.read (code : VersionCode p)
    (read : Invokes p s "check:version" [args] t [ans]) :
    (∃ metadata, Format args ans metadata) ∧ t = s := by
  obtain ⟨env, matchArgs, result⟩ := code.version.reached (values := [args]) rfl read
  have binds := SpaceSemantics.matchValues_sound matchArgs
  cases binds with
  | cons object tail =>
    cases tail
    obtain ⟨inside, rfl, fields⟩ := Serial.capture_form (by decide)
      (SpaceSemantics.matchValue_complete object)
    obtain ⟨pair, rfl, payload⟩ := one_pattern fields
    obtain ⟨key, contents, _, rfl, marker, value⟩ := match_pair (by decide) payload
    obtain ⟨rfl, rfl⟩ := Serial.match_literal (.grounded _) marker
    obtain ⟨u, format, v, versionKey, find, name, second⟩ := code.first.dispatch.binary_inv rfl result
    obtain ⟨w, obj, r, formatKey, fromInput, literal, first⟩ :=
      code.first.dispatch.binary_inv rfl find
    obtain ⟨same, supplied⟩ := fromInput.lookup (matched_variable value)
    subst w obj
    obtain ⟨rfl, rfl⟩ := literal.grounded
    obtain ⟨rfl, rfl⟩ := name.grounded
    obtain ⟨metadata, rfl, chosen, rfl⟩ := code.first_field first
    obtain ⟨entries, rfl, versionAt, rfl⟩ := code.first_field second
    exact ⟨⟨metadata, entries, rfl, chosen, versionAt⟩, rfl⟩

namespace HeaderSyntax

def pattern := jsonObject [jsonPair (text "meta") (form "JsonObject" [.var "meta"])]
def body := form "let" [pattern, .var "header",
  form "kernel:select-format" [form "check:version" [.var "header"], .var "meta"]]

/-- Selection of the version predates interpretation of the compiler
labels in the historical format. -/
def selection (legacy : Atom) := casesOn (.var "format") [
  (text "3.2.0", form "kernel:select" [.symbol "Declared"]),
  (text "3.1.0", legacy)]

end HeaderSyntax

structure HeaderCode (p : Program) : Prop where
  extract : VersionCode p
  entry : Definition p "check:header" [.var "header"] HeaderSyntax.body
  choose : ∃ legacy, Definition p "kernel:select-format" [.var "format", .var "meta"]
    (HeaderSyntax.selection legacy)

/-- The reader supplied the complete metadata from the header and its
first version field to the format selector. Keep the state that this
selector actually returns. -/
def Selected (p : Program) (s : State) (header : Atom) (t : State) : Prop :=
  ∃ version metadata, Format header version metadata ∧
    (version = text "3.2.0" ∨ version = text "3.1.0") ∧
    Invokes p s "kernel:select-format" [version, .expression metadata] t [Effects.boolean true]

theorem HeaderCode.allowed (code : HeaderCode p) {version metadata : Atom}
    (used : Invokes p s "kernel:select-format" [version, metadata] t [Effects.boolean true]) :
    version = text "3.2.0" ∨ version = text "3.1.0" := by
  obtain ⟨_, choose⟩ := code.choose
  obtain ⟨u, v, b, _, key, selected, _⟩ := Gives.casesOn (choose.binary_vars (by decide) used)
  obtain ⟨rfl, rfl⟩ := key.lookup (v := version) rfl
  rcases Serial.select_cons selected with ⟨one, _⟩ | ⟨_, more⟩
  · exact .inl (Serial.match_literal (.grounded _) one).1
  obtain ⟨other, _⟩ := Serial.select_single more
  exact .inr (Serial.match_literal (.grounded _) other).1

theorem HeaderCode.read (code : HeaderCode p)
    (read : Invokes p s "check:header" [args] t [Effects.boolean true]) :
    Selected p s args t := by
  obtain ⟨_, choose⟩ := code.choose
  obtain ⟨mid, value, env, input, pattern, result⟩ := Gives.bind (code.entry.unary_var read)
  obtain ⟨initial, actualInput⟩ := input.lookup (v := args) rfl
  subst mid value
  obtain ⟨u, version, w, supplied, extract, metadata, select⟩ := choose.dispatch.binary_inv rfl result
  have file := Serial.binding_preserves pattern "header" args rfl
  have parsed := Gives.argument extract code.extract.version.dispatch rfl file
  obtain ⟨⟨pairs, shape⟩, rfl⟩ := code.extract.read parsed
  have bound : env = [("meta", .expression pairs), ("header",args)] := by
    obtain ⟨_, rfl, _⟩ := shape
    exact Option.some.inj (pattern.symm.trans (by with_unfolding_all rfl))
  subst env
  obtain ⟨same, actual⟩ := metadata.lookup (v := .expression pairs) rfl
  subst w supplied
  exact ⟨_, _, shape, code.allowed select, select⟩

theorem Selected.no_other {header : Atom}
    (selected : Selected p s header t) (metadata fields : List Atom)
    (document : header = jsonObject [jsonPair (text "meta") (jsonObject metadata)])
    (first : (fieldValues metadata (text "format")).head? = some (jsonObject fields))
    (other : (fieldValues fields (text "version")).head? ≠ some (text "3.1.0"))
    (newer : (fieldValues fields (text "version")).head? ≠ some (text "3.2.0")) : False := by
  obtain ⟨v, _, ⟨_, shape, fmt, actual⟩, choices, _⟩ := selected
  have same := document.symm.trans shape
  simp [jsonObject, jsonPair, form] at same
  subst metadata
  have equal := Option.some.inj (first.symm.trans fmt)
  simp [jsonObject, form] at equal
  subst fields
  rcases choices with rfl | rfl
  · exact newer actual
  · exact other actual

end Mettapedia.Validation.Lean.PeTTa
