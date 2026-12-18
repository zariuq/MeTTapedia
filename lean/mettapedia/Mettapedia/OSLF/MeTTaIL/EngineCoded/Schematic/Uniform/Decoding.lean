module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Codes

/-!
# Reading numbers as rules, premises, binding declarations, addresses and frames

Every number is read as a type expression, a site, a binding declaration, a premise, a rule, an address and a frame,
and the code of each value is read as that value, computably on codes (`Decoder`). A type expression and a premise
are read by recursion within a fuel on the codes of their immediate parts, which are smaller than their own code
(`readTypeWithin_code`, `readPremiseWithin_code`); a structure is read from the reading of its fields (`Decoder.via`).
So the codes of all of these are injective (`Decoder.injective`), and every list of rules is the reading of its own
code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic

open Mettapedia.Computability
open CodeComputable

namespace Decoder

variable {α β : Type} [Coded α] [Coded β]

/-- **A value is determined by its code** when numbers are read as values. -/
theorem injective (decoder : Decoder α) : Function.Injective (code : α → ℕ) := fun a b same => by
  rw [← decoder.read_code a, ← decoder.read_code b, same]

/-- Reading an optional value: `0` is nothing, and `n + 1` is the value `n` is read as. -/
def option (member : Decoder α) : Decoder (Option α) where
  read n := if n = 0 then none else some (member.read (n - 1))
  read_code value := by cases value <;> simp [member.read_code]
  computable := (CodeComputable.ite (nat_eq CodeComputable.id (const 0)) (const none)
    (option_some (member.computable.comp (nat_sub CodeComputable.id (const 1))))).of_eq fun n => by
      simp only [decide_eq_true_eq]

/-- Reading a structure from the reading of its fields, when its code is the code of its fields. -/
def via (fields : Decoder β) (make : β → α) (parts : α → β) (same : ∀ value : α, code value = code (parts value))
    (back : ∀ value : α, make (parts value) = value) (made : ∀ x : β, code (make x) = code x) : Decoder α where
  read n := make (fields.read n)
  read_code value := by rw [same, fields.read_code, back]
  computable := by
    obtain ⟨track, computable, tracks⟩ := fields.computable
    exact ⟨track, computable, fun n => by rw [tracks, made]⟩

end Decoder

namespace Uniform

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Frame Address BindingPlace)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (Decoder string pattern collType read_stringCode
  read_collectionCode read_patternCode)

namespace Decode

theorem first : CodeComputable fun n : ℕ => n.unpair.1 := Decoder.unpair_fst
theorem second : CodeComputable fun n : ℕ => n.unpair.2 := Decoder.unpair_snd

theorem tagIs (tag : ℕ) : CodeComputable fun n : ℕ => decide (n.unpair.1 = tag) := nat_eq first (const tag)

/-- A constructor whose code pairs a tag with the code of its fields is computable on codes. -/
theorem tagged {α β : Type} [Coded α] [Coded β] (tag : ℕ) {make : β → α}
    (coded : ∀ x, code (make x) = Nat.pair tag (code x)) : CodeComputable make :=
  ⟨fun n => Nat.pair tag n, (Primrec₂.natPair.comp (Primrec.const tag) Primrec.id).to_comp, fun x => (coded x).symm⟩

/-! ## Type expressions -/

/-- The codes of the immediate parts of the type expression a number codes. -/
def typeCalls (n : ℕ) : List ℕ :=
  if n.unpair.1 = 1 then [n.unpair.2.unpair.1, n.unpair.2.unpair.2]
  else if n.unpair.1 = 2 then [n.unpair.2]
  else if n.unpair.1 = 3 then [n.unpair.2.unpair.2]
  else []

/-- The type expression a number codes, from the type expressions its immediate parts code. -/
def typeNode (n : ℕ) (parts : List TypeExpr) : TypeExpr :=
  if n.unpair.1 = 1 then .arrow (parts.getD 0 (.base "")) (parts.getD 1 (.base ""))
  else if n.unpair.1 = 2 then .multiBinder (parts.getD 0 (.base ""))
  else if n.unpair.1 = 3 then .collection (collType.read n.unpair.2.unpair.1) (parts.getD 0 (.base ""))
  else .base (string.read n.unpair.2)

/-- Reading a type expression within a fuel. -/
def readTypeWithin : ℕ → ℕ → TypeExpr
  | 0, _ => .base ""
  | fuel + 1, n => typeNode n ((typeCalls n).map (readTypeWithin fuel))

theorem code_type (type : TypeExpr) : code type = typeExprCode type := rfl

theorem typeCalls_computable : CodeComputable typeCalls :=
  (CodeComputable.ite (tagIs 1) (list_cons (first.comp second) (list_cons (second.comp second) list_nil))
    (CodeComputable.ite (tagIs 2) (list_cons second list_nil)
    (CodeComputable.ite (tagIs 3) (list_cons (second.comp second) list_nil) list_nil))).of_eq
    fun n => by simp only [decide_eq_true_eq, typeCalls]

theorem base_computable : CodeComputable TypeExpr.base := tagged 0 fun _ => rfl
theorem arrow_computable : CodeComputable fun p : TypeExpr × TypeExpr => TypeExpr.arrow p.1 p.2 :=
  tagged 1 fun _ => rfl
theorem multiBinder_computable : CodeComputable TypeExpr.multiBinder := tagged 2 fun _ => rfl
theorem collectionType_computable : CodeComputable fun p : CollType × TypeExpr => TypeExpr.collection p.1 p.2 :=
  tagged 3 fun _ => rfl

theorem typeNode_computable :
    CodeComputable fun input : ℕ × ℕ × List TypeExpr => typeNode input.2.1 input.2.2 := by
  have parts : CodeComputable fun input : ℕ × ℕ × List TypeExpr => input.2.2 := snd.comp snd
  have number : CodeComputable fun input : ℕ × ℕ × List TypeExpr => input.2.1 := fst.comp snd
  have part : ∀ index : ℕ, CodeComputable fun input : ℕ × ℕ × List TypeExpr => input.2.2.getD index (.base "") :=
    fun index => list_getD _ parts (const index)
  have isTag : ∀ value : ℕ, CodeComputable fun input : ℕ × ℕ × List TypeExpr =>
      decide (input.2.1.unpair.1 = value) := fun value => (tagIs value).comp number
  exact (CodeComputable.ite (isTag 1) ((arrow_computable.comp (pair (part 0) (part 1))).of_eq fun _ => rfl)
    (CodeComputable.ite (isTag 2) ((multiBinder_computable.comp (part 0)).of_eq fun _ => rfl)
    (CodeComputable.ite (isTag 3) ((collectionType_computable.comp
        (pair (collType.computable.comp ((first.comp second).comp number)) (part 0))).of_eq fun _ => rfl)
      ((base_computable.comp (string.computable.comp (second.comp number))).of_eq fun _ => rfl)))).of_eq
    fun input => by simp only [decide_eq_true_eq, typeNode]

theorem readTypeWithin_computable : CodeComputable₂ readTypeWithin :=
  CodeComputable.fuel (base := fun _ => TypeExpr.base "") (calls := fun _ n => typeCalls n)
    (combine := fun _ n parts => typeNode n parts) (fun _ => rfl) (fun _ _ => rfl)
    (base_computable.comp (const "")) (typeCalls_computable.comp snd) typeNode_computable

theorem typeCode_lt_domain (domain codomain : TypeExpr) :
    typeExprCode domain < typeExprCode (.arrow domain codomain) :=
  (Nat.left_le_pair _ _).trans_lt (lt_pair_of_pos (tag := 1) (by omega) _)

theorem typeCode_lt_codomain (domain codomain : TypeExpr) :
    typeExprCode codomain < typeExprCode (.arrow domain codomain) :=
  (Nat.right_le_pair _ _).trans_lt (lt_pair_of_pos (tag := 1) (by omega) _)

theorem typeCode_lt_body (body : TypeExpr) : typeExprCode body < typeExprCode (.multiBinder body) :=
  lt_pair_of_pos (tag := 2) (by omega) _

theorem typeCode_lt_element (kind : CollType) (element : TypeExpr) :
    typeExprCode element < typeExprCode (.collection kind element) :=
  (Nat.right_le_pair _ _).trans_lt (lt_pair_of_pos (tag := 3) (by omega) _)

theorem readTypeWithin_code (n : ℕ) :
    ∀ type : TypeExpr, typeExprCode type = n → ∀ fuel, n < fuel → readTypeWithin fuel n = type := by
  induction n using Nat.strong_induction_on with
  | _ n recurse =>
    intro type coded fuel bounded
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have read : ∀ part : TypeExpr, typeExprCode part < n → readTypeWithin fuel (typeExprCode part) = part :=
      fun part smaller => recurse _ smaller part rfl fuel (by omega)
    subst coded
    show typeNode _ ((typeCalls _).map (readTypeWithin fuel)) = _
    cases type with
    | base name => simp [typeNode, typeExprCode, read_stringCode]
    | arrow domain codomain =>
        have calls : typeCalls (typeExprCode (.arrow domain codomain)) =
            [typeExprCode domain, typeExprCode codomain] := by
          simp [typeCalls, typeExprCode]
        rw [calls, List.map_cons, List.map_singleton, read domain (typeCode_lt_domain domain codomain),
          read codomain (typeCode_lt_codomain domain codomain)]
        simp [typeNode, typeExprCode]
    | multiBinder body =>
        have calls : typeCalls (typeExprCode (.multiBinder body)) = [typeExprCode body] := by
          simp [typeCalls, typeExprCode]
        rw [calls, List.map_singleton, read body (typeCode_lt_body body)]
        simp [typeNode, typeExprCode]
    | collection kind element =>
        have calls : typeCalls (typeExprCode (.collection kind element)) = [typeExprCode element] := by
          simp [typeCalls, typeExprCode]
        rw [calls, List.map_singleton, read element (typeCode_lt_element kind element)]
        simp [typeNode, typeExprCode, read_collectionCode]

/-- **Reading type expressions.** -/
def typeExpr : Decoder TypeExpr where
  read n := readTypeWithin (n + 1) n
  read_code value := readTypeWithin_code _ value rfl _ (Nat.lt_succ_self _)
  computable := readTypeWithin_computable.comp (pair (nat_add CodeComputable.id (const 1)) CodeComputable.id)

/-! ## Sites, occurrences and binding declarations -/

/-- The site a number codes. -/
def readSite (n : ℕ) : RulePatternSite :=
  if n.unpair.1 = 1 then .right
  else if n.unpair.1 = 2 then .premise n.unpair.2.unpair.1 n.unpair.2.unpair.2.unpair.1 n.unpair.2.unpair.2.unpair.2
  else .left

theorem premiseSite_mk : CodeComputable fun x : ℕ × ℕ × ℕ => RulePatternSite.premise x.1 x.2.1 x.2.2 :=
  tagged 2 fun _ => rfl

/-- **Reading sites.** -/
def site : Decoder RulePatternSite where
  read := readSite
  read_code value := by cases value <;> simp [readSite, code_site, siteCode]
  computable := (CodeComputable.ite (tagIs 1) (const RulePatternSite.right)
    (CodeComputable.ite (tagIs 2) ((premiseSite_mk.comp (pair (first.comp second) (pair (first.comp (second.comp second))
      (second.comp (second.comp second))))).of_eq fun _ => rfl) (const RulePatternSite.left))).of_eq
    fun n => by simp only [decide_eq_true_eq, readSite]

/-- **Reading occurrences of metavariables.** -/
def occurrence : Decoder MetavariableOccurrence :=
  .via (Decoder.pair string (Decoder.pair site (Decoder.pair (Decoder.list Decoder.nat) (Decoder.list pattern))))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun o => (o.name, o.site, o.path, o.arguments)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- **Reading binding declarations.** -/
def spec : Decoder RuleBindingSpec :=
  .via (Decoder.pair (Decoder.list (Decoder.pair string (Decoder.list typeExpr))) (Decoder.list occurrence))
    (fun x => ⟨x.1, x.2⟩) (fun s => (s.dependencies, s.occurrences)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ## Premises -/

/-- **Reading freshness conditions.** -/
def freshness : Decoder FreshnessCondition :=
  .via (Decoder.pair string pattern) (fun x => ⟨x.1, x.2⟩) (fun c => (c.varName, c.term)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- **Reading scoped step premises.** -/
def scopedStep : Decoder ScopedStepPremise :=
  .via (Decoder.pair (Decoder.list typeExpr) (Decoder.pair typeExpr (Decoder.pair pattern pattern)))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun p => (p.binders, p.resultType, p.source, p.target)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- The codes of the immediate parts of the premise a number codes. -/
def premiseCalls (n : ℕ) : List ℕ := if n.unpair.1 = 4 then [n.unpair.2.unpair.2.unpair.2] else []

/-- The default premise. -/
def blank : Premise := .congruence (.bvar 0) (.bvar 0)

/-- The premise a number codes, from the premise its immediate part codes. -/
def premiseNode (n : ℕ) (parts : List Premise) : Premise :=
  if n.unpair.1 = 0 then .freshness (freshness.read n.unpair.2)
  else if n.unpair.1 = 1 then .congruence (pattern.read n.unpair.2.unpair.1) (pattern.read n.unpair.2.unpair.2)
  else if n.unpair.1 = 2 then .scopedStep (scopedStep.read n.unpair.2)
  else if n.unpair.1 = 3 then
    .relationQuery (string.read n.unpair.2.unpair.1) ((Decoder.list pattern).read n.unpair.2.unpair.2)
  else .forAll (string.read n.unpair.2.unpair.1) (string.read n.unpair.2.unpair.2.unpair.1) (parts.getD 0 blank)

/-- Reading a premise within a fuel. -/
def readPremiseWithin : ℕ → ℕ → Premise
  | 0, _ => blank
  | fuel + 1, n => premiseNode n ((premiseCalls n).map (readPremiseWithin fuel))

theorem premiseCalls_computable : CodeComputable premiseCalls :=
  (CodeComputable.ite (tagIs 4) (list_cons (second.comp (second.comp second)) list_nil) list_nil).of_eq
    fun n => by simp only [decide_eq_true_eq, premiseCalls]

theorem freshness_mk : CodeComputable Premise.freshness := tagged 0 fun _ => rfl
theorem congruence_mk : CodeComputable fun p : Pattern × Pattern => Premise.congruence p.1 p.2 := tagged 1 fun _ => rfl
theorem scopedStep_mk : CodeComputable Premise.scopedStep := tagged 2 fun _ => rfl
theorem relationQuery_mk : CodeComputable fun p : String × List Pattern => Premise.relationQuery p.1 p.2 :=
  tagged 3 fun _ => rfl
theorem forAll_mk : CodeComputable fun p : String × String × Premise => Premise.forAll p.1 p.2.1 p.2.2 :=
  tagged 4 fun _ => rfl

theorem premiseNode_computable :
    CodeComputable fun input : ℕ × ℕ × List Premise => premiseNode input.2.1 input.2.2 := by
  have number : CodeComputable fun input : ℕ × ℕ × List Premise => input.2.1 := fst.comp snd
  have at' : ∀ {f : ℕ → ℕ}, CodeComputable f → CodeComputable fun input : ℕ × ℕ × List Premise => f input.2.1 :=
    fun hf => hf.comp number
  have isTag : ∀ value : ℕ, CodeComputable fun input : ℕ × ℕ × List Premise =>
      decide (input.2.1.unpair.1 = value) := fun value => at' (tagIs value)
  exact (CodeComputable.ite (isTag 0) ((freshness_mk.comp (freshness.computable.comp (at' second))).of_eq fun _ => rfl)
    (CodeComputable.ite (isTag 1) ((congruence_mk.comp (pair (pattern.computable.comp (at' (first.comp second)))
      (pattern.computable.comp (at' (second.comp second))))).of_eq fun _ => rfl)
    (CodeComputable.ite (isTag 2) ((scopedStep_mk.comp (scopedStep.computable.comp (at' second))).of_eq fun _ => rfl)
    (CodeComputable.ite (isTag 3) ((relationQuery_mk.comp (pair (string.computable.comp (at' (first.comp second)))
      ((Decoder.list pattern).computable.comp (at' (second.comp second))))).of_eq fun _ => rfl)
      ((forAll_mk.comp (pair (string.computable.comp (at' (first.comp second))) (pair
        (string.computable.comp (at' (first.comp (second.comp second))))
        (list_getD blank (snd.comp snd) (const 0))))).of_eq fun _ => rfl))))).of_eq
    fun input => by simp only [decide_eq_true_eq, premiseNode]

theorem readPremiseWithin_computable : CodeComputable₂ readPremiseWithin :=
  CodeComputable.fuel (base := fun _ => blank) (calls := fun _ n => premiseCalls n)
    (combine := fun _ n parts => premiseNode n parts) (fun _ => rfl) (fun _ _ => rfl)
    (const blank) (premiseCalls_computable.comp snd) premiseNode_computable

theorem premiseCode_lt_body (collection parameter : String) (body : Premise) :
    premiseCode body < premiseCode (.forAll collection parameter body) :=
  ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)).trans_lt (lt_pair_of_pos (tag := 4) (by omega) _)

theorem readPremiseWithin_code (n : ℕ) :
    ∀ premise : Premise, premiseCode premise = n → ∀ fuel, n < fuel → readPremiseWithin fuel n = premise := by
  induction n using Nat.strong_induction_on with
  | _ n recurse =>
    intro premise coded fuel bounded
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    subst coded
    show premiseNode _ ((premiseCalls _).map (readPremiseWithin fuel)) = _
    cases premise with
    | freshness condition => simp [premiseNode, premiseCode, freshness.read_code]
    | congruence source target =>
        simp only [premiseNode, premiseCode, code_pair, Nat.unpair_pair]
        simp [read_patternCode]
    | scopedStep step => simp [premiseNode, premiseCode, scopedStep.read_code]
    | relationQuery name arguments =>
        simp only [premiseNode, premiseCode, code_pair, Nat.unpair_pair]
        simp [read_stringCode, (Decoder.list pattern).read_code]
    | forAll collection parameter body =>
        have calls : premiseCalls (premiseCode (.forAll collection parameter body)) = [premiseCode body] := by
          simp [premiseCalls, premiseCode]
        rw [calls, List.map_singleton, recurse _ (premiseCode_lt_body collection parameter body) body rfl fuel
          (by have := premiseCode_lt_body collection parameter body; omega)]
        simp [premiseNode, premiseCode, read_stringCode]

/-- **Reading premises.** -/
def premise : Decoder Premise where
  read n := readPremiseWithin (n + 1) n
  read_code value := readPremiseWithin_code _ value rfl _ (Nat.lt_succ_self _)
  computable := readPremiseWithin_computable.comp (pair (nat_add CodeComputable.id (const 1)) CodeComputable.id)

/-! ## Rules, addresses and frames -/

/-- **Reading rules.** -/
def rule : Decoder RewriteRule :=
  .via (Decoder.pair string (Decoder.pair (Decoder.list (Decoder.pair string typeExpr)) (Decoder.pair
      (Decoder.list premise) (Decoder.pair pattern (Decoder.pair pattern (Decoder.option spec))))))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩)
    (fun r => (r.name, r.typeContext, r.premises, r.left, r.right, r.bindings)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

/-- **Reading binding places.** -/
def place : Decoder BindingPlace where
  read n := if n = 0 then .occurrence else .parameters
  read_code value := by cases value <;> rfl
  computable := (CodeComputable.ite (nat_eq CodeComputable.id (const 0)) (const BindingPlace.occurrence)
    (const BindingPlace.parameters)).of_eq fun n => by simp only [decide_eq_true_eq]

/-- **Reading addresses.** -/
def address : Decoder Address :=
  .via (Decoder.pair rule (Decoder.pair spec (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat
      (Decoder.pair (Decoder.list string) place)))))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩)
    (fun a => (a.rule, a.spec, a.index, a.nested, a.locals, a.place)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **Reading frames.** -/
def frame : Decoder Frame :=
  .via (Decoder.pair pattern (Decoder.pair (Decoder.option address) Decoder.nat)) (fun x => ⟨x.1, x.2.1, x.2.2⟩)
    (fun f => (f.sites, f.address, f.depth)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **Every list of rules is the reading of its code**, and lists of rules are determined by their codes. -/
theorem rules_round_trip (rules : List RewriteRule) : (Decoder.list rule).read (code rules) = rules :=
  (Decoder.list rule).read_code rules

theorem rules_injective : Function.Injective (code : List RewriteRule → ℕ) := (Decoder.list rule).injective

end Decode

#print axioms Decode.rule
#print axioms Decode.rules_injective
#print axioms Decode.frame

end Uniform

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic
