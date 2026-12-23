module

public import Mathlib.Data.Int.Bitwise
meta import Mathlib.Data.Int.Bitwise
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.Extension

/-!
# Receipts of derivations, and their replay

A receipt of a call is the sequence of the rules of one derivation, a rule before the derivations of its premises, the
premises in their written order.  It holds no term.  `replay` computes the terms again: it matches the rule's left side
with the call, asks each premise's call in turn, computes the last argument of a built-in relation, and gives the value
of the right side.  What it computes on the way is not trusted: at the end of a rule it checks that one substitution
makes the left side the call, every premise's source the call that was replayed, its target that call's value, and
every query a fact of the built-in relations.

`replay_sound`: what `replay` gives for a call is a value of that call in `ModuleReading.Derives`, for the rules as they
are read from a module file.  Neither the program that wrote the receipt nor its compiler is assumed right.

A definition states the judgments `initial`, `load` and `ask`; `Shows` says what they make of a whole program, and
`replies_sound` that `replies` gives such replies.  They are replies that the rules derive: that they are the only ones
is not proved here, and nothing is said of a program one of whose evaluations does not end.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.Receipts

open Mettapedia.Logic.LP (LPSignature Term Atom Subst)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-! ## Closed terms -/

/-- A closed term: a constructor and its arguments. -/
inductive Closed where
  | node (head : String) (args : List Closed)
  deriving Inhabited, Repr

/- Sharing is an optimization only. Two distinct allocations are compared
structurally, including the complete list of arguments. -/
mutual
  def Closed.equal : (x y : Closed) → Decidable (x = y) := fun x y =>
    withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ =>
      match x, y with
      | .node h xs, .node g ys =>
        if sameHead : h = g then
          match Closed.equalAll xs ys with
          | isTrue found => isTrue (by rw [sameHead, found])
          | isFalse diff => isFalse (fun eq => diff (Closed.node.inj eq).2)
        else isFalse (fun eq => sameHead (Closed.node.inj eq).1)
  def Closed.equalAll : (xs ys : List Closed) → Decidable (xs = ys) := fun xs ys =>
    withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs ys fun _ =>
      match xs, ys with
      | [], [] => isTrue rfl
      | [], _ :: _ | _ :: _, [] => isFalse (by simp)
      | x :: tx, y :: ty =>
        match Closed.equal x y with
        | isFalse diff => isFalse (fun eq => diff (List.cons.inj eq).1)
        | isTrue first =>
          match Closed.equalAll tx ty with
          | isTrue rest => isTrue (by rw [first,rest])
          | isFalse diff => isFalse (fun eq => diff (List.cons.inj eq).2)
end

def Closed.same (x y : Closed) : Bool := (Closed.equal x y).decide
def Closed.sameAll (xs ys : List Closed) : Bool := (Closed.equalAll xs ys).decide

theorem Closed.same_iff {x y : Closed} : x.same y = true ↔ x = y := by
  let _ := Closed.equal x y
  exact decide_eq_true_iff

theorem Closed.eq_of_same {x y : Closed} : x.same y = true → x = y := Closed.same_iff.mp

theorem Closed.eq_of_sameAll {xs ys : List Closed} : Closed.sameAll xs ys = true → xs = ys := by
  let _ := Closed.equalAll xs ys
  exact of_decide_eq_true

mutual
  /-- The term of the reading that a closed term stands for. -/
  def Closed.term {L : Type} : Closed → FTerm L
    | .node h args => mkApp h (Closed.terms args)
  def Closed.terms {L : Type} : List Closed → List (FTerm L)
    | [] => []
    | x :: xs => Closed.term x :: Closed.terms xs
end

/-! ## Instances of patterns -/

/-- The values of a rule's variables, by name. -/
abbrev Values := List (String × Closed)

mutual
  /-- A pattern under the values of its variables; none where a variable has no value, or the pattern is not
  first-order. -/
  def instantiate (values : Values) : Pattern → Option Closed
    | .fvar x => values.lookup x
    | .apply h args => (instantiateAll values args).map (.node h)
    | _ => none
  def instantiateAll (values : Values) : List Pattern → Option (List Closed)
    | [] => some []
    | p :: ps => do return (← instantiate values p) :: (← instantiateAll values ps)
end

/-- The substitution that the values of the variables `names` give. -/
def substitution {L : Type} (names : List String) (values : Values) : FSubst L := fun i =>
  match names[i]? with
  | some x => match values.lookup x with
    | some v => v.term
    | none => .var i
  | none => .var i

theorem substitution_idxOf {L : Type} {names : List String} {values : Values} {x : String} {v : Closed}
    (named : x ∈ names) (valued : values.lookup x = some v) :
    substitution (L := L) names values (names.idxOf x) = v.term := by
  have found : names[names.idxOf x]? = some x := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem named)]
    simp
  simp [substitution, found, valued]

mutual
  theorem instantiate_term {L : Type} {names : List String} {values : Values} :
      ∀ {p : Pattern} {t : FTerm L} {u : Closed}, (∀ x ∈ collectPatVars p, x ∈ names) →
        patToTerm? names p = some t → instantiate values p = some u →
        (substitution names values).applyTerm t = u.term
    | .fvar x, t, u, named, read, valued => by
      simp only [patToTerm?, Option.some.injEq] at read
      subst read
      rw [Subst.applyTerm_var]
      exact substitution_idxOf (named x (by simp [collectPatVars])) (by simpa [instantiate] using valued)
    | .apply h args, t, u, named, read, valued => by
      simp only [patToTerm?, Option.map_eq_some_iff] at read
      obtain ⟨ts, readArgs, rfl⟩ := read
      simp only [instantiate, Option.map_eq_some_iff] at valued
      obtain ⟨us, valuedArgs, rfl⟩ := valued
      rw [applyTerm_mkApp, instantiateAll_terms (fun x inside => named x (by simpa [collectPatVars] using inside)) readArgs valuedArgs]
      simp [Closed.term]
    | .bvar _, _, _, _, read, _ => by simp [patToTerm?] at read
    | .lambda _ _, _, _, _, read, _ => by simp [patToTerm?] at read
    | .multiLambda _ _ _, _, _, _, read, _ => by simp [patToTerm?] at read
    | .subst _ _, _, _, _, read, _ => by simp [patToTerm?] at read
    | .collection _ _ _, _, _, _, read, _ => by simp [patToTerm?] at read
  theorem instantiateAll_terms {L : Type} {names : List String} {values : Values} :
      ∀ {ps : List Pattern} {ts : List (FTerm L)} {us : List Closed}, (∀ x ∈ collectPatVarsList ps, x ∈ names) →
        patToTermList? names ps = some ts → instantiateAll values ps = some us →
        ts.map (substitution names values).applyTerm = Closed.terms us
    | [], ts, us, _, read, valued => by
      simp only [patToTermList?, Option.some.injEq] at read
      simp only [instantiateAll, Option.some.injEq] at valued
      subst read; subst valued; rfl
    | p :: ps, ts, us, named, read, valued => by
      simp only [patToTermList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at read
      obtain ⟨t, readHead, ts', readTail, rfl⟩ := read
      simp only [instantiateAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at valued
      obtain ⟨u, valuedHead, us', valuedTail, rfl⟩ := valued
      simp only [List.map_cons, Closed.terms]
      rw [instantiate_term (fun x inside => named x (by simp [collectPatVarsList, inside])) readHead valuedHead,
        instantiateAll_terms (fun x inside => named x (by simp [collectPatVarsList, inside])) readTail valuedTail]
end

/-! ## The built-in relations

`definition:relation` of `lib/definition_rules.metta` names them; here is what they hold of.  Integers are numerals. -/

/-- The integer a numeral spells. -/
def Closed.int? : Closed → Option Int
  | .node numeral [] => numeral.toInt?
  | _ => none

def numeral (i : Int) : Closed := .node (toString i) []

/-- The last argument that the others determine. -/
def compute (relation : String) (inputs : List Closed) : Option Closed :=
  match relation, inputs with
  | "int-add", [x, y] => do return numeral ((← x.int?) + (← y.int?))
  | "int-subtract", [x, y] => do return numeral ((← x.int?) - (← y.int?))
  | "int-multiply", [x, y] => do return numeral ((← x.int?) * (← y.int?))
  | "int-modulo", [x, y] => do
      let divisor ← y.int?
      if divisor = 0 then none else return numeral (Int.fmod (← x.int?) divisor)
  | "int-exact-divide", [x, y] => do
      let a ← x.int?
      let b ← y.int?
      if b ≠ 0 ∧ a % b = 0 then return numeral (a / b) else none
  | "int-and", [x, y] => do return numeral (Int.land (← x.int?) (← y.int?))
  | "int-or", [x, y] => do return numeral (Int.lor (← x.int?) (← y.int?))
  | "int-xor", [x, y] => do return numeral (Int.xor (← x.int?) (← y.int?))
  | "int-shift-left", [x, y] => do
      let .ofNat n ← y.int? | none
      return numeral ((← x.int?) <<< n)
  | "int-shift-right", [x, y] => do
      let .ofNat n ← y.int? | none
      return numeral ((← x.int?) >>> n)
  | "int-bit-length", [x] => do
      let n := (← x.int?).natAbs
      return numeral (if n = 0 then 0 else Int.ofNat (n.log2 + 1))
  | "int-less", [x, y] => do return .node (if (← x.int?) < (← y.int?) then "tt" else "ff") []
  | "name-after", [.node name []] => some (.node (name ++ "'") [])
  | "text-of-name", [.node name []] => some (.node name [])
  | "text-of-integer", [x] => do return numeral (← x.int?)
  | "text-append", [.node a [], .node b []] => some (.node (a ++ b) [])
  | "text-quoted", [.node text []] =>
      some (.node ("\"" ++ (text.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\"") [])
  | _, _ => none

#guard (compute "int-exact-divide" [numeral (-6), numeral 3]).bind Closed.int? == some (-2)
#guard (compute "int-exact-divide" [numeral 1, numeral 3]).isNone
#guard (compute "int-exact-divide" [numeral 0, numeral 0]).isNone
#guard (compute "int-shift-right" [numeral (-7), numeral 1]).bind Closed.int? == some (-4)
#guard (compute "int-shift-left" [numeral 1, numeral (-1)]).isNone
#guard (compute "int-xor" [numeral (-1), numeral 18]).bind Closed.int? == some (-19)
#guard (compute "int-bit-length" [numeral (-256)]).bind Closed.int? == some 9

/-- Whether a built-in relation holds of closed terms. -/
def fact (relation : String) (args : List Closed) : Bool :=
  if relation == "different" || relation == "distinct" || relation == "int-different" then
    match args with
    | [x, y] => !x.same y
    | _ => false
  else
    match compute relation args.dropLast, args.getLast? with
    | some value, some given => value.same given
    | _, _ => false

/-- The facts of the built-in relations, as atoms of the reading. -/
def Facts {L : Type} : Set (FAtom L) :=
  {atom | ∃ relation args, fact relation args = true ∧ atom = mkAtom relation (Closed.terms args)}

/-! ## Replay -/

mutual
  /-- The values that make a pattern a closed term, beside those known.  A variable that has a value keeps it: whether
  the two agree is seen by the check at the end of the rule. -/
  def matchPattern : Pattern → Closed → Values → Option Values
    | .fvar x, v, values => match values.lookup x with
      | some _ => some values
      | none => some ((x, v) :: values)
    | .apply h ps, .node g xs, values => if h == g then matchPatterns ps xs values else none
    | _, _, _ => none
  def matchPatterns : List Pattern → List Closed → Values → Option Values
    | [], [], values => some values
    | p :: ps, x :: xs, values => do matchPatterns ps xs (← matchPattern p x values)
    | _, _, _ => none
end

/-- What the replay of a call premise gave. -/
structure Answer where
  call : Closed
  value : Closed

/-- A source premise of a module rule. -/
abbrev SourcePremise := Mettapedia.OSLF.MeTTaIL.Syntax.Premise

/-- The premises of a rule in order: `ask` replays a call; a query of a relation that is a function gives its last
argument. -/
def premises (ask : Closed → List ℕ → Option (Closed × List ℕ)) :
    List SourcePremise → Values → List ℕ → Option (Values × List Answer × List ℕ)
  | [], values, events => some (values, [], events)
  | .congruence source target :: rest, values, events => do
      let call ← instantiate values source
      let (value, events) ← ask call events
      let values ← matchPattern target value values
      let (values, answers, events) ← premises ask rest values events
      return (values, ⟨call, value⟩ :: answers, events)
  | .relationQuery relation args :: rest, values, events =>
      let solved := do
        let inputs ← instantiateAll values args.dropLast
        matchPattern (← args.getLast?) (← compute relation inputs) values
      premises ask rest (solved.getD values) events
  | _ :: _, _, _ => none

/-- Whether the values make each premise's source the call that was replayed and its target that call's value, and each
query a fact. -/
def agree (values : Values) : List SourcePremise → List Answer → Bool
  | [], [] => true
  | .congruence source target :: rest, answer :: answers =>
      (instantiate values source).any (·.same answer.call) && (instantiate values target).any (·.same answer.value) &&
        agree values rest answers
  | .relationQuery relation args :: rest, answers => (instantiateAll values args).any (fact relation) && agree values rest answers
  | _, _ => false

/-- The value of a call along a receipt, and the events left. -/
def replay (table : Array RewriteRule) : ℕ → Closed → List ℕ → Option (Closed × List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, call, event :: events => do
      let rule ← table[event]?
      let values ← matchPattern rule.left call []
      let (values, answers, events) ← premises (replay table fuel) rule.premises values events
      let value ← instantiate values rule.right
      if (instantiate values rule.left).any (·.same call) && agree values rule.premises answers then return (value, events)
      else none

/-! ## Soundness -/

theorem same_of_any {found : Option Closed} {given : Closed} (equal : found.any (·.same given) = true) : found = some given := by
  cases found with
  | none => simp at equal
  | some value => simp only [Option.any_some] at equal; rw [Closed.eq_of_same equal]

theorem premises_answers {ask : Closed → List ℕ → Option (Closed × List ℕ)} {P : Closed → Closed → Prop}
    (sound : ∀ call events value rest, ask call events = some (value, rest) → P call value) :
    ∀ {source : List SourcePremise} {values values' : Values} {events events' : List ℕ} {answers : List Answer},
      premises ask source values events = some (values', answers, events') → ∀ a ∈ answers, P a.call a.value
  | [], _, _, _, _, _, ran => by
    simp only [premises, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨_, rfl, _⟩ := ran
    simp
  | .congruence source target :: rest, values, values', events, events', answers, ran => by
    simp only [premises, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨call, _, ⟨value, left⟩, asked, values₁, _, ⟨values₂, answers₂, events₂⟩, later, _, rfl, _⟩ := ran
    intro a inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact sound _ _ _ _ asked
    · exact premises_answers sound later a inside
  | .relationQuery _ _ :: rest, _, _, _, _, _, ran => by
    simp only [premises] at ran
    exact premises_answers sound ran
  | .freshness _ :: _, _, _, _, _, _, ran => by simp [premises] at ran

/-- What a rule read from a module file consists of. -/
theorem read_parts {L : Type} {rule : RewriteRule} {r : FModuleRule L} (read : rewriteRuleToModuleRule? rule = some r) :
    patToTerm? (ruleVarEnv rule) rule.left = some r.lhs ∧ premsToPrems? (ruleVarEnv rule) rule.premises = some r.premises ∧
      patToTerm? (ruleVarEnv rule) rule.right = some r.rhs := by
  unfold rewriteRuleToModuleRule? at read
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at read
  obtain ⟨_, _, read⟩ := read
  split at read
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at read
    obtain ⟨lhs, left, ps, middle, rhs, right, rfl⟩ := read
    exact ⟨left, middle, right⟩
  · contradiction

theorem named_left {rule : RewriteRule} {x : String} (inside : x ∈ collectPatVars rule.left) : x ∈ ruleVarEnv rule := by
  simp [ruleVarEnv, List.mem_eraseDups, inside]

theorem named_right {rule : RewriteRule} {x : String} (inside : x ∈ collectPatVars rule.right) : x ∈ ruleVarEnv rule := by
  simp [ruleVarEnv, List.mem_eraseDups, inside]

theorem named_premise {rule : RewriteRule} {x : String} {p : SourcePremise} (member : p ∈ rule.premises)
    (inside : x ∈ collectPremVars p) : x ∈ ruleVarEnv rule := by
  simp only [ruleVarEnv, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inr ⟨p, member, inside⟩)

/-- Where the values agree with the replayed calls, every premise holds under their substitution. -/
theorem holds_of_agree {L : Type} {M : L → FModuleRule L} {names : List String} {values : Values} :
    ∀ {source : List SourcePremise} {ps : List (FPremise L)} {answers : List Answer},
      (∀ p ∈ source, ∀ x ∈ collectPremVars p, x ∈ names) → premsToPrems? names source = some ps →
      agree values source answers = true → (∀ a ∈ answers, Derives M Facts a.call.term a.value.term) →
      ∀ p ∈ ps, Holds M Facts (substitution names values) p
  | [], ps, answers, _, read, _, _ => by
    simp only [premsToPrems?, Option.some.injEq] at read
    subst read; simp
  | .congruence source target :: rest, ps, answers, named, read, agrees, derived => by
    simp only [premsToPrems?, premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at read
    obtain ⟨_, ⟨s, readSource, t, readTarget, rfl⟩, ps', readRest, rfl⟩ := read
    cases answers with
    | nil => simp [agree] at agrees
    | cons answer answers =>
      simp only [agree, Bool.and_eq_true] at agrees
      obtain ⟨⟨sourceSame, targetSame⟩, restAgrees⟩ := agrees
      have here := named (.congruence source target) (by simp)
      intro p inside
      rcases List.mem_cons.mp inside with rfl | inside
      · have first := instantiate_term (L := L) (fun x m => here x (by simp [collectPremVars, m])) readSource (same_of_any sourceSame)
        have second := instantiate_term (L := L) (fun x m => here x (by simp [collectPremVars, m])) readTarget (same_of_any targetSame)
        simp only [Holds, first, second]
        exact derived answer (by simp)
      · exact holds_of_agree (fun q m => named q (by simp [m])) readRest restAgrees
          (fun a m => derived a (by simp [m])) p inside
  | .relationQuery relation args :: rest, ps, answers, named, read, agrees, derived => by
    simp only [premsToPrems?, premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at read
    obtain ⟨_, ⟨ts, readArgs, rfl⟩, ps', readRest, rfl⟩ := read
    simp only [agree, Bool.and_eq_true] at agrees
    obtain ⟨holds, restAgrees⟩ := agrees
    intro p inside
    rcases List.mem_cons.mp inside with rfl | inside
    · cases found : instantiateAll values args with
      | none => simp [found] at holds
      | some given =>
        simp only [found, Option.any_some] at holds
        have here := named (.relationQuery relation args) (by simp)
        have terms := instantiateAll_terms (L := L) (fun x m => here x (by simpa [collectPremVars] using m)) readArgs found
        simp only [Holds, applyAtom_mkAtom, terms]
        exact ⟨relation, given, holds, rfl⟩
    · exact holds_of_agree (fun q m => named q (by simp [m])) readRest restAgrees derived p inside

/-- **What a receipt gives is derived**: where every rule of the table is a rule of `ModuleReading`, the value that
`replay` gives for a call is a value of the call in the definition. -/
theorem replay_sound {table : Array RewriteRule}
    (valid : ∀ rule ∈ table.toList, (rewriteRuleToModuleRule? (L := Fin table.toList.length) rule).isSome = true) :
    ∀ (fuel : ℕ) (call : Closed) (events : List ℕ) (value : Closed) (rest : List ℕ),
      replay table fuel call events = some (value, rest) →
        Derives (rowRule table.toList) Facts call.term value.term
  | 0, _, _, _, _, ran => by simp [replay] at ran
  | _ + 1, _, [], _, _, ran => by simp [replay] at ran
  | fuel + 1, call, event :: events, value, rest, ran => by
    simp only [replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨rule, found, values₀, _, ⟨values, answers, events'⟩, asked, result, valued, checked⟩ := ran
    split at checked
    case isFalse => contradiction
    case isTrue agrees =>
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at checked
      obtain ⟨rfl, _⟩ := checked
      simp only [Bool.and_eq_true] at agrees
      have inside : event < table.toList.length := by
        have := (Array.getElem?_eq_some_iff.mp found).1
        simpa using this
      have here : table.toList.get ⟨event, inside⟩ = rule := by
        have := (Array.getElem?_eq_some_iff.mp found).2
        simpa using this
      obtain ⟨r, read⟩ := Option.isSome_iff_exists.mp (valid rule (here ▸ List.get_mem _ _))
      have which : rowRule table.toList ⟨event, inside⟩ = r := by
        unfold rowRule; rw [here, read]; rfl
      obtain ⟨left, middle, right⟩ := read_parts read
      refine derives_iff.mpr ⟨⟨event, inside⟩, substitution (ruleVarEnv rule) values, ?_, ?_, ?_⟩
      · rw [which]
        exact (instantiate_term (fun x m => named_left m) left (same_of_any agrees.1)).symm
      · rw [which]
        exact (instantiate_term (fun x m => named_right m) right valued).symm
      · rw [which]
        exact holds_of_agree (fun p m x n => named_premise m n) middle agrees.2
          (premises_answers (P := fun c v => Derives (rowRule table.toList) Facts c.term v.term)
            (fun c e v r ran => replay_sound valid fuel c e v r ran) asked)

/-- Rules that are read for one type of labels are read for every other. -/
theorem valid_at {rules : List RewriteRule} (valid : allRulesValidBool rules = true) {B : Type} :
    ∀ rule ∈ rules, (rewriteRuleToModuleRule? (L := B) rule).isSome = true := by
  intro rule member
  obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp valid rule member)
  obtain ⟨_, again, _⟩ := reindex_rule (B := B) rule read
  simp [again]

/-- **A receipt is a proof**: the value it gives for a call is derived by the rules of the module files. -/
theorem receipt_sound {rules : List RewriteRule} (valid : allRulesValidBool rules = true) {fuel : ℕ} {call value : Closed}
    {events rest : List ℕ} (accepted : replay rules.toArray fuel call events = some (value, rest)) :
    Derives (rowRule rules) Facts call.term value.term :=
  replay_sound (table := rules.toArray) (valid_at valid) fuel call events value rest accepted

/-! ## A whole program -/

/-- The replies of the program that is left, `s` the state it begins in: a statement is loaded (`false`) or asked
(`true`), each in the state that those before it left.  The program ends with its statements, in the state `ended`, or
at a reply that says the definition does not state the query. -/
inductive Shows (gives : Closed → Closed → Prop) : Closed → List (Bool × Closed) → List Closed → Prop
  | done (s : Closed) : Shows gives s [] []
  | ended (rest : List (Bool × Closed)) : Shows gives (.node "ended" []) rest []
  | load {s x after : Closed} {rest : List (Bool × Closed)} {rs : List Closed} :
      gives (.node "load" [s, x]) after → Shows gives after rest rs → Shows gives s ((false, x) :: rest) rs
  | notStated {s x what output after : Closed} (rest : List (Bool × Closed)) :
      gives (.node "ask" [s, x]) (.node "failure" [.node "notStated" [what], output, after]) →
        Shows gives s ((true, x) :: rest) [.node "failure" [.node "notStated" [what], output, after]]
  | ask {s x answers output after : Closed} {how : String} {rest : List (Bool × Closed)} {rs : List Closed} :
      gives (.node "ask" [s, x]) (.node how [answers, output, after]) → Shows gives after rest rs →
        Shows gives s ((true, x) :: rest) (.node how [answers, output, after] :: rs)

/-- The replies of a program along a receipt, and the events left. -/
def replies (ask : Closed → List ℕ → Option (Closed × List ℕ)) :
    Closed → List (Bool × Closed) → List ℕ → Option (List Closed × List ℕ)
  | _, [], events => some ([], events)
  | .node "ended" [], _ :: _, events => some ([], events)
  | s, (false, a) :: rest, events => do
      let (after, events) ← ask (.node "load" [s, a]) events
      replies ask after rest events
  | s, (true, q) :: rest, events => do
      let (reply, events) ← ask (.node "ask" [s, q]) events
      match reply with
      | .node "failure" [.node "notStated" [_], _, _] => return ([reply], events)
      | .node _ [_, _, after] => do
          let (rs, events) ← replies ask after rest events
          return (reply :: rs, events)
      | _ => none

theorem replies_shows {ask : Closed → List ℕ → Option (Closed × List ℕ)} {gives : Closed → Closed → Prop}
    (sound : ∀ call events value rest, ask call events = some (value, rest) → gives call value) :
    ∀ (program : List (Bool × Closed)) (s : Closed) (events left : List ℕ) (rs : List Closed),
      replies ask s program events = some (rs, left) → Shows gives s program rs := by
  intro program
  induction program with
  | nil =>
    intro s events left rs ran
    simp only [replies, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, _⟩ := ran
    exact .done s
  | cons statement rest ih =>
    intro s events left rs ran
    obtain ⟨asks, x⟩ := statement
    unfold replies at ran
    split at ran
    · contradiction
    · simp only [Option.some.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, _⟩ := ran
      exact .ended _
    · rename_i a tail _ same
      simp only [List.cons.injEq, Prod.mk.injEq] at same
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
      obtain ⟨⟨after, events'⟩, asked, later⟩ := ran
      exact .load (sound _ _ _ _ asked) (ih _ _ _ _ later)
    · rename_i q tail _ same
      simp only [List.cons.injEq, Prod.mk.injEq] at same
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
      obtain ⟨⟨reply, events'⟩, asked, later⟩ := ran
      have derived := sound _ _ _ _ asked
      split at later
      · have shape := ‹reply = _›
        subst shape
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at later
        obtain ⟨rfl, _⟩ := later
        exact .notStated _ derived
      · have shape := ‹reply = _›
        subst shape
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at later
        obtain ⟨⟨rs', events''⟩, more, rfl, _⟩ := later
        exact .ask derived (ih _ _ _ _ more)
      · contradiction

/-- **The replies of a whole program are derived**: where the receipt gives the state `s` for `initial()` and from it the
replies `rs`, the rules derive `s`, and `rs` as what the program shows. -/
theorem replies_sound {rules : List RewriteRule} (valid : allRulesValidBool rules = true) {fuel : ℕ} {s : Closed}
    {events middle left : List ℕ} {program : List (Bool × Closed)} {rs : List Closed}
    (begun : replay rules.toArray fuel (.node "initial" []) events = some (s, middle))
    (ran : replies (replay rules.toArray fuel) s program middle = some (rs, left)) :
    Derives (rowRule rules) Facts (Closed.node "initial" []).term s.term ∧
      Shows (fun call value => Derives (rowRule rules) Facts call.term value.term) s program rs :=
  ⟨receipt_sound valid begun,
    replies_shows (gives := fun call value => Derives (rowRule rules) Facts call.term value.term)
      (fun _ _ _ _ accepted => receipt_sound valid accepted) _ _ _ _ _ ran⟩

#print axioms receipt_sound
#print axioms replies_sound

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.Receipts
