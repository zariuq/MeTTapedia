module

public import Mettapedia.GSLT.LanguageDef.CollectionRunRequests
public import Mettapedia.OSLF.MeTTaIL.PassageControls

/-!
# Collection occurrences with two people of the same sort

The captured sequence has two votes by the first binder index and
one by the other. The second port reverses the people. Erasing that
distinction changes multiplicities even modulo bag permutation.
A separate control substitutes a sequence for a collection variable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionRun.Controls

open Mettapedia.OSLF.MeTTaIL
open Syntax Match RuleBinding ReferenceStep OccurrenceDependencies
open OccurrenceDependencies.Controls
open WellSorted

def language : LanguageDef.Source where
  name := "Panel"
  types := [.plain "Person"]
  terms := []
  equations := []
  rewrites := [rule]

abbrev closed := FreeTypeContext.empty
abbrev atTwo (i : ℕ) (h : two[i]? = some person) : OpenPattern language closed two person :=
  ⟨.bvar i,.bvar h,rfl,rfl,(HasType.bvar (language := language) (free := closed) h).isWellScopedAt⟩

def row : Run language closed (two ++ []) person := [atTwo 1 rfl, atTwo 1 rfl, atTwo 0 rfl]

def left : Ports language closed two [] two
  | ⟨0,_⟩ => atTwo 1 rfl
  | ⟨1,_⟩ => atTwo 0 rfl
  | ⟨n+2,h⟩ => by simp [two] at h

def right : Ports language closed two [] two
  | ⟨0,_⟩ => atTwo 0 rfl
  | ⟨1,_⟩ => atTwo 1 rfl
  | ⟨n+2,h⟩ => by simp [two] at h

theorem rule_occurs : rule ∈ language.rewrites := List.mem_cons_self

theorem binding_is_pattern : Invertible left := by
  unfold Invertible
  decide

theorem first_port :
    frame.rest 0 replies .hashBag [0,0] 2 (some "votes") =
      some ([.bvar 0, .bvar 0, .bvar 1], none) := by
  exact receive left left (port := 0) (frame := frame) (path := [0,0]) (name := "votes")
    (key := "votes") (bs := replies) (k := .hashBag) binding_is_pattern row rfl rfl

theorem second_port :
    frame.rest 1 replies .hashBag [0,0] 2 (some "votes") =
      some ([.bvar 1, .bvar 1, .bvar 0], none) := by
  exact receive left right (port := 1) (frame := frame) (path := [0,0]) (name := "votes")
    (key := "votes") (bs := replies) (k := .hashBag) binding_is_pattern row rfl rfl

theorem count_changes :
    ¬ List.Perm ([.bvar 0, .bvar 0, .bvar 1] : List Pattern) [.bvar 1, .bvar 1, .bvar 0] := by
  intro h
  have wrong := h.count_eq (.bvar 0)
  contradiction

theorem result_from_typed_run :
    frame.finishRest replies [0,0] 2 .hashBag (some "votes") =
      some [.bvar 1, .bvar 1, .bvar 0] := by
  have eq := produce left right (frame := frame) (bs := replies) (name := "votes") (path := [0,0])
    binding_is_pattern (pack .hashBag row) rfl rfl
  rw [atUse_pack] at eq
  exact eq

theorem movement_would_change_reply :
    (restSpliceMoved? template replies 2 .hashBag (some "votes")).bind resolved ≠
       (atUse right (pack .hashBag row)).map raw := by
  intro eq
  have h := (moved_exact left right (k := .hashBag) (name := "votes") (key := "votes")
    (sites := template) (bs := replies) row rfl rfl).mp eq
  revert h
  decide

theorem raw_would_change_reply :
    resolved (restSplice template replies 2 .hashBag (some "votes")) ≠
       (atUse right (pack .hashBag row)).map raw := by
  intro eq
  have h := (raw_exact left right (k := .hashBag) (name := "votes") (key := "votes")
    (sites := template) (bs := replies) row rfl rfl).mp eq
  revert h
  decide

abbrev batch := TypeExpr.collection .hashBag person

def unknown : Value language closed [batch] .hashBag person :=
  write (.bound 0 rfl)

def supply : Ports language closed [batch] [] two
  | ⟨0,_⟩ => pack .hashBag row
  | ⟨_+1,h⟩ => by simp at h

/-- As a bound collection variable there is no sequence to read yet. -/
theorem suspended : unpack unknown = none := rfl

/-- Computing a typed argument can expose all three members. -/
theorem filled : (atUse supply unknown).map raw = some [.bvar 1, .bvar 1, .bvar 0] := by
  have changed : (plug supply).act unknown = pack .hashBag row := Subtype.ext rfl
  rw [atUse, changed, unpack_pack]
  rfl

theorem not_stable : ¬ (plug supply).Commutes .hashBag person := by
  intro stable
  have h := stable unknown
  rw [suspended, Option.map_none] at h
  have no := congrArg (Option.map raw) h
  have clash := filled.symm.trans no
  cases clash

namespace AppliedBag

def emptyBucket : Pattern := .collection .hashBag [] none
def splice : Pattern := .collection .hashBag [] (some "xs")

def spec : RuleBindingSpec where
  dependencies := [("xs",[batch])]
  occurrences := [
    ⟨"xs", .left, [0], [.bvar 0]⟩,
    ⟨"xs", .premise 0 0 0, [0], [emptyBucket]⟩,
    ⟨"xs", .premise 0 0 1, [0,0], [second]⟩,
    ⟨"xs", .right, [0,0], [emptyBucket]⟩]

def fill : RewriteRule where
  name := "Fill"
  typeContext := [("xs",batch)]
  premises := [.relationQuery "observe" [splice, .multiLambda 2 [] splice]]
  left := .lambda none (.fvar "xs")
  right := .lambda none splice
  bindings := some spec

def here := Inputs.schematic.start fill
def stored : Bindings := [("xs",.bvar 0)]
def captured : ScopedRuleMatching.Assignment := [("xs",⟨[batch],0,.bvar 0⟩)]
def caller := Pattern.lambda none (.bvar 0)

def source : Ports language closed [batch] [] [batch]
  | ⟨0,_⟩ => unknown
  | ⟨_+1,h⟩ => by simp at h

def vacant : Ports language closed [batch] [] []
  | ⟨0,_⟩ => pack .hashBag []
  | ⟨_+1,h⟩ => by simp at h

theorem reached :
    admittedFor fill spec = true ∧ admittedCalls fill spec = true ∧
    Inputs.schematic.matchLeft fill caller = [stored] ∧
    ScopedRuleMatching.matchRuleAt fill spec 0 caller = [captured] := by decide +kernel

theorem requests :
    Inputs.schematic.send here stored 0 splice = some emptyBucket ∧
    here.instantiate 1 stored [] 0 (.multiLambda 2 [] splice) = some (.multiLambda 2 [] second) ∧
    here.finish stored [] 0 fill.right = some (.lambda none emptyBucket) := by decide

theorem scoped_requests :
    ScopedRuleMatching.instantiateAt? fill spec 0 (.premise 0 0 0) [] 0 captured splice = some emptyBucket ∧
    ScopedRuleMatching.instantiateAt? fill spec 0 (.premise 0 0 1) [] 0 captured (.multiLambda 2 [] splice) =
      some (.multiLambda 2 [] second) ∧
    ScopedRuleMatching.reduct? fill spec 0 captured = some (.lambda none emptyBucket) := by decide

theorem empty_run_from_bound :
    (here.rest 0 stored .hashBag [0] 0 (some "xs")).bind resolved = some [] := by
  have inv : Invertible source := by unfold Invertible; decide
  have eq := receive_value source vacant (frame := here) (bs := stored) (port := 0)
    (name := "xs") (path := [0]) inv unknown rfl rfl
  have suppliedEmpty : (plug vacant).act unknown =
      pack .hashBag ([] : Run language closed ([] ++ []) person) := Subtype.ext rfl
  rw [atUse, suppliedEmpty, unpack_pack] at eq
  exact eq

theorem triple_from_bound :
    (here.rest 1 stored .hashBag [0,0] 2 (some "xs")).bind resolved =
      some [.bvar 1, .bvar 1, .bvar 0] := by
  have inv : Invertible source := by unfold Invertible; decide
  exact (receive_value source supply (frame := here) (bs := stored) (port := 1)
    (name := "xs") (path := [0,0]) inv unknown rfl rfl).trans filled

/-- A missing run, a different kind and a genuinely empty argument
are pairwise distinct observations at the request boundary. -/
theorem shape_matters :
    here.rest 0 [] .hashBag [0] 0 (some "xs") = some ([], some "xs") ∧
    (here.rest 0 stored .vec [0] 0 (some "xs")).bind resolved = none ∧
    here.rest 0 stored .hashBag [0] 0 (some "xs") = some ([], none) := by decide

end AppliedBag

end Mettapedia.GSLT.LanguageDef.CollectionRun.Controls
