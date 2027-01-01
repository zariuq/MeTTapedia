module

public import Mettapedia.GSLT.Compilation.Correctness.CallConversion

/-!
# Factoring a scoped proof into a focus and its surrounding calls

A one-step premise in isolation admits a compact representation. Read
the left template and construct a request. When its child returns, check
the result template, merge the captures and construct the enclosing
answer. A rule with other premises retains its entire continuation.

The factorization retains the proof through the surrounding calls. It
does not authorize descent based on constructor membership alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedContexts

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence (answer)
open ScopedPremiseCorrespondence.ToTransform
open ScopedPatterns (ReturnPattern Subject emit)

variable {size : Nat}

/-- The data needed to rebuild one layer of the original proof. -/
structure Layer where
  rule : Nat
  initial : Bindings
  candidate : Pattern
  matched : Bindings
  final : Bindings

def Layer.fill (p : Layer) (w : Witness) : Witness :=
  .rule p.rule p.initial [.premiseStep w p.candidate p.matched p.final]

def split : Witness → Option (Layer × Witness)
  | .rule i bs [.premiseStep child t matched final] => some (⟨i,bs,t,matched,final⟩,child)
  | _ => none

/-- A compressed frame carries a child request and a returned candidate.
For a schematic request the final environment also determines the inputs
that were still open before entering the child. -/
def atPort (known : Option Bindings) (source : Subject) (target : ReturnPattern)
    (p : Layer) (request : Pattern) : Prop :=
  (known.bind fun bs => source.offer bs) = some request ∧
    p.matched ∈ target.read known p.candidate ∧
    (known.bind fun bs => target.mode.combine bs p.matched) = some p.final

def Load (tests : List Test) (p : Layer) (request : Pattern) : Prop :=
  match tests with
  | [.step _ _ source target] => atPort (some p.initial) source target p request
  | [.solve names (.step _ _ source target)] =>
    let keys := (names.filter fun x => (p.initial.lookup x).isNone).eraseDups
    atPort (ScopedPremiseCorrespondence.assign? p.initial keys p.final) source target p request
  | _ => False

/-- Only the templates of the selected declaration can justify a place.
The environment shared by the two sides includes any captures in
unchanged siblings. -/
def Place (image : Image size) (p : Layer) (outer request result : Pattern) : Prop :=
  ∃ i : Fin size, i.val = p.rule ∧
    let code := image.rules.get i
    p.initial ∈ ScopedPatterns.run code.left outer ∧ Load code.tests p request ∧
    emit code.right p.final = some result

open ScopedPremiseCorrespondence

theorem load_iff (mode : Inputs) (sites : Frame) (ps : List Premise) (p : Layer) (request : Pattern) :
    Load (RequestInputs.tests mode sites ps) p request ↔
      ∃ prem s t, ps = [prem] ∧ stepEndpoints prem = some (s,t) ∧
        mode.request? sites p.initial (mode.level sites prem) s p.final = some request ∧
        p.matched ∈ mode.outputs sites (mode.level sites prem) t p.candidate (mode.enter? p.initial s p.final) ∧
        mode.resolve? p.initial s p.matched p.final = some p.final := by
  cases ps with
  | nil => simp [Load, RequestInputs.tests]
  | cons prem tail =>
    cases tail <;> cases mode <;> cases prem <;> simp [Load, atPort, RequestInputs.tests, RequestInputs.port, RequestInputs.stepPort,
      stepEndpoints, ScopedPatterns.request_exact, ScopedPatterns.reply_exact, ScopedPatterns.reply_mode, Inputs.missing,
      Inputs.request?, Inputs.resolve?, Inputs.enter?, assign?, Option.bind_eq_bind]

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

theorem place_iff_at (mode : Inputs) (p : Layer) (s a t : Pattern) :
    Place (RequestInputs.translate mode env lang) p s a t ↔
      ∃ r, lang.rewrites[p.rule]? = some r ∧ p.initial ∈ mode.matchLeft r s ∧
        (∃ prem left right, r.premises = [prem] ∧ stepEndpoints prem = some (left,right) ∧
          mode.request? (mode.start r) p.initial (mode.level (mode.start r) prem) left p.final = some a ∧
          p.matched ∈ mode.outputs (mode.start r) (mode.level (mode.start r) prem) right p.candidate
            (mode.enter? p.initial left p.final) ∧
          mode.resolve? p.initial left p.matched p.final = some p.final) ∧
        ruleReduct? r p.final mode = some t := by
  simp only [Place, RequestInputs.rule_at, RequestInputs.encode, ScopedPatterns.entry_exact,
    load_iff, RequestInputs.emit_result]
  constructor
  · rintro ⟨i,eq,rest⟩
    rw [← eq, List.getElem?_eq_getElem i.isLt]
    exact ⟨_,rfl,rest⟩
  · rintro ⟨r,found,rest⟩
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp found
    exact ⟨⟨_,bound⟩,rfl,rest⟩

theorem place_iff (p : Layer) (s a t : Pattern) :
    Place (translate env lang) p s a t ↔
      ∃ r, lang.rewrites[p.rule]? = some r ∧ p.initial ∈ matchRule r s ∧
        (∃ prem left right, r.premises = [prem] ∧ stepEndpoints prem = some (left,right) ∧
          applyBindingsMoved? (captureSites r) p.initial (stepDepth (captureSites r) prem) left = some a ∧
          p.matched ∈ matchPattern right p.candidate) ∧
        mergeBindings p.initial p.matched = some p.final ∧ ruleReduct? r p.final = some t := by
  rw [← RequestInputs.fixed, place_iff_at]
  simp only [Inputs.left_literal,Inputs.start, Inputs.level, Inputs.request?, Inputs.outputs, Inputs.resolve?, Inputs.send,
    Inputs.enter?, Option.bind_eq_bind, Option.bind_some, ← and_assoc, exists_and_right]

abbrev Returned (image : Image size) (s : Pattern) (w : Witness) (t : Pattern) :=
  SyntacticCalls.Returns (SyntacticCalls.program image) (.inl (.step s)) (answer (w,t))

theorem returned_iff (s : Pattern) (w : Witness) (t : Pattern) :
    Returned (translate env lang) s w t ↔ Fixed.StepValid env lang s w t :=
  SyntacticCalls.returns_iff_valid env lang s t w

theorem one_layer (p : Layer) (s t : Pattern) (w : Witness) :
    Returned (translate env lang) s (p.fill w) t ↔
      ∃ a, Place (translate env lang) p s a t ∧ Returned (translate env lang) a w p.candidate := by
  simp only [returned_iff, Layer.fill, place_iff]
  constructor
  · intro valid
    cases valid with
    | @rule _ _ _ r _ _ _ found input premises output =>
      generalize ps : r.premises = decls at premises
      cases premises with
      | cons first later =>
        cases later
        cases first with
        | step endpoints moved child matched merged =>
          exact ⟨_,⟨_,found,input,⟨_,_,_,ps,endpoints,moved,matched⟩,merged,output⟩,child⟩
  · rintro ⟨a, ⟨r,found,input,⟨prem,left,right,ps,ends,moved,matched⟩,merged,output⟩, child⟩
    refine .rule found input ?_ output
    rw [ps]
    exact .cons (.step ends moved child matched merged) (.nil _)

#print axioms one_layer

/-- The caller may select any subset of declaration indices to run by
context descent. The same equation on witnesses licenses every choice. -/
def peel (select : Nat → Bool) (w : Witness) : Option (Layer × Witness) :=
  (split w).filter fun (p,_) => select p.rule

theorem split_correct {w : Witness} {pair : Layer × Witness}
    (seen : split w = some pair) : w = pair.1.fill pair.2 := by
  unfold split at seen
  split at seen
  · cases seen
    rfl
  · contradiction

abbrev Computation := Pattern → Witness → Pattern → Prop
abbrev Context := Layer → Pattern → Pattern → Pattern → Pattern → Prop

def literal (image : Image size) : Context :=
  fun p s a b t => Place image p s a t ∧ b = p.candidate

def modulo (T : Setoid Pattern) (image : Image size) : Context :=
  fun p s a b t => ∃ request shown, Place image {p with candidate := shown} s request t ∧
    T.r request a ∧ T.r b p.candidate ∧ T.r p.candidate shown

def converted (T : Setoid Pattern) (image : Image size) : Computation :=
  fun s w t => CallFirings.Returns (CallConversion.compile T image) (.inl s) (answer (w,t))

theorem converted_iff (T : Setoid Pattern) (s : Pattern) (w : Witness) (t : Pattern) :
    converted T (translate env lang) s w t ↔ Fixed.StepValid env lang s w t (.equational T) :=
  CallConversion.returns_iff_valid T env lang s t w

/-- Descending a step modulo equations must retain three possibly
distinct representatives. In particular a candidate recorded in the
proof can differ from the value seen by its output matcher. -/
theorem one_converted_at (mode : Inputs) (T : Setoid Pattern) (p : Layer) (s t : Pattern) (w : Witness) :
    converted T (RequestInputs.translate mode env lang) s (p.fill w) t ↔
      ∃ a b, modulo T (RequestInputs.translate mode env lang) p s a b t ∧
        converted T (RequestInputs.translate mode env lang) a w b := by
  simp only [converted, CallConversion.returns_iff_valid_at, Layer.fill, modulo, place_iff_at]
  constructor
  · intro valid
    cases valid with
    | @equationalRule _ _ _ _ r _ _ _ found input premises output =>
      generalize ps : r.premises = decls at premises
      cases premises with
      | equationalCons first later =>
        cases later
        cases first with
        | equationalStep ends moved before child after presented merged =>
          obtain ⟨shown,eq,matched⟩ := presented
          exact ⟨_,_,⟨_,shown,⟨_,found,input,⟨_,_,_,ps,ends,moved,matched,merged⟩,output⟩,before,after,eq⟩,child⟩
  · rintro ⟨a,b,⟨request,shown,⟨r,found,input,⟨prem,left,right,ps,ends,moved,matched,merged⟩,output⟩,
      before,after,eq⟩, child⟩
    refine .equationalRule found input ?_ output
    rw [ps]
    exact .equationalCons (.equationalStep ends moved before child after ⟨shown,eq,matched⟩ merged)
      (.equationalNil _)

theorem one_converted (T : Setoid Pattern) (p : Layer) (s t : Pattern) (w : Witness) :
    converted T (translate env lang) s (p.fill w) t ↔
      ∃ a b, modulo T (translate env lang) p s a b t ∧ converted T (translate env lang) a w b := by
  simpa only [RequestInputs.fixed] using one_converted_at env lang .literal T p s t w

/-- Factor only the selected surrounding calls. All other rules execute
through the original machine, including rules with multiple premises. -/
inductive Focused (select : Nat → Bool) (R : Computation) (C : Context) :
    Pattern → Witness → Pattern → Prop
  | focus {s t : Pattern} {w : Witness} : peel select w = none → R s w t → Focused select R C s w t
  | under {p : Layer} {s a b t : Pattern} {w : Witness} :
    select p.rule = true → C p s a b t → Focused select R C a w b →
    Focused select R C s (p.fill w) t

section Factorization

variable {R : Computation} {C : Context} (select : Nat → Bool)
  (layer : ∀ p : Layer, ∀ s t w, R s (p.fill w) t ↔ ∃ a b, C p s a b t ∧ R a w b)

include layer in
theorem descend (s t : Pattern) (w : Witness) (returned : R s w t) : Focused select R C s w t := by
  cases h : peel select w with
  | none => exact .focus h returned
  | some pair =>
    obtain ⟨p,child⟩ := pair
    rw [peel, Option.filter_eq_some_iff] at h
    obtain ⟨seen,allowed⟩ := h
    have eq : w = p.fill child := split_correct seen
    subst w
    obtain ⟨a,b,place,innerRun⟩ := (layer p s t child).mp returned
    exact .under allowed place (descend a b child innerRun)
termination_by sizeOf w
decreasing_by rw [eq]; simp [Layer.fill]; omega

include layer in
theorem focus_iff (s t : Pattern) (w : Witness) : Focused select R C s w t ↔ R s w t := by
  refine ⟨fun h => ?_,descend select layer s t w⟩
  induction h with
  | focus _ done => exact done
  | under _ place _ child => exact (layer _ _ _ _).mpr ⟨_,_,place,child⟩

end Factorization

variable (select : Nat → Bool)

theorem literal_iff (s t : Pattern) (w : Witness) :
    Focused select (Returned (translate env lang)) (literal (translate env lang)) s w t ↔
      Fixed.StepValid env lang s w t := by
  refine (focus_iff select ?_ s t w).trans (returned_iff env lang s w t)
  intro p x y proof
  rw [one_layer]
  simp [literal, and_assoc]

theorem modulo_iff_at (mode : Inputs) (T : Setoid Pattern) (s t : Pattern) (w : Witness) :
    Focused select (converted T (RequestInputs.translate mode env lang))
      (modulo T (RequestInputs.translate mode env lang)) s w t ↔
      mode.StepValid env lang s w t (.equational T) :=
  (focus_iff select (one_converted_at env lang mode T) s t w).trans
    (CallConversion.returns_iff_valid_at T env lang mode s t w)

#print axioms modulo_iff_at

theorem modulo_iff (T : Setoid Pattern) (s t : Pattern) (w : Witness) :
    Focused select (converted T (translate env lang)) (modulo T (translate env lang)) s w t ↔
      Fixed.StepValid env lang s w t (.equational T) :=
  (focus_iff select (one_converted env lang T) s t w).trans (converted_iff env lang T s w t)

def contracts (select : Nat → Bool) (image : Image size) (s t : Pattern) :=
  ∃ w, Focused select (Returned image) (literal image) s w t

def contractsModulo (select : Nat → Bool) (lib : PathsModulo.Library size) (s t : Pattern) :=
  let T := CallConversion.conversion lib
  ∃ w, Focused select (converted T lib.image) (modulo T lib.image) s w t

#print axioms literal_iff
#print axioms modulo_iff

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)

def tape (xs : List Pattern) : Pattern := .collection .vec xs none

def first : RewriteRule where
  name := "First"
  typeContext := [("P", .base "Term"), ("Q", .base "Term"), ("rest", .collection .vec (.base "Term"))]
  premises := [.congruence (.fvar "P") (.fvar "Q")]
  left := .collection .vec [.fvar "P"] (some "rest")
  right := .collection .vec [.fvar "Q"] (some "rest")

def redex := Pattern.apply "Test" [atom "B"]

def vectorLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Vector" [] [] [] [first, ⟨"Pass", [], [], redex, atom "Ok", none⟩]

/-- With the context rule selected the hole is at the head. A redex
in the rest has no authorized step. The negative is exhaustive. -/
theorem vector_position :
    let image := translate Engine.RelationEnv.empty vectorLanguage
    let takeFirst := fun i : Nat => i == 0
    contracts takeFirst image (tape [redex,atom "A"]) (tape [atom "Ok",atom "A"]) ∧
      ¬ contracts takeFirst image (tape [atom "A",redex]) (tape [atom "A",atom "Ok"]) := by
  let env := Engine.RelationEnv.empty
  have yes : enough env vectorLanguage 2 (tape [redex,atom "A"]) = true := by decide +kernel
  have no : enough env vectorLanguage 2 (tape [atom "A",redex]) = true := by decide +kernel
  have same (s t : Pattern) :
      contracts (fun i => i == 0) (translate env vectorLanguage) s t ↔ Fixed.Step env vectorLanguage s t :=
    exists_congr fun w => literal_iff env vectorLanguage _ s t w
  dsimp only
  rw [same, same, step_iff_mem_of_enough yes, step_iff_mem_of_enough no]
  decide +kernel

/-- Decomposing a prefix of a flattening vector. A slot can be empty
exactly when the empty piece denotes the declared unit. -/
def Prefix (unit : Bool) (k n : Nat) : Prop :=
  ∃ lengths : List Nat, lengths.length = k ∧ lengths.sum = n ∧
    ∀ x ∈ lengths, unit = true ∨ 0 < x

theorem prefix_iff (unit : Bool) (k n : Nat) :
    Prefix unit k n ↔ k = n ∨ (0 < k ∧ (unit = true ∨ k < n)) := by
  constructor
  · rintro ⟨lengths,rfl,rfl,good⟩
    cases lengths with
    | nil => exact .inl rfl
    | cons l ls =>
      by_cases empty : unit = true
      · exact .inr ⟨by simp, .inl empty⟩
      have positive : ∀ x ∈ l :: ls, 0 < x := fun x h => (good x h).resolve_left empty
      have bound : ∀ xs : List Nat, (∀ x ∈ xs, 0 < x) → xs.length ≤ xs.sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons a rest ih =>
          intro all
          have := all a (.head _)
          have := ih (fun x mem => all x (.tail _ mem))
          simp only [List.length_cons, List.sum_cons]
          omega
      have := bound _ positive
      simp only [List.length_cons, List.sum_cons] at *
      omega
  · rintro (rfl | ⟨pos,can⟩)
    · exact ⟨List.replicate k 1, by simp, by simp, by simp⟩
    · cases k with
      | zero => omega
      | succ k =>
        rcases can with empty | enough
        · exact ⟨n :: List.replicate k 0, by simp, by simp, by simp [empty]⟩
        · refine ⟨(n-k) :: List.replicate k 1, by simp, by simp; omega, ?_⟩
          intro x mem
          right
          simp at mem
          omega

end Examples

#print axioms Examples.vector_position
#print axioms Examples.prefix_iff

end Mettapedia.GSLT.Compilation.Correctness.ScopedContexts
