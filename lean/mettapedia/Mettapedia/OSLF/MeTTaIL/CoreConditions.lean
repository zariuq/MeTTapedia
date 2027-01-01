module

public import Mettapedia.OSLF.MeTTaIL.Syntax
import Mettapedia.Data.List.MapFixed

/-!
# Conditions of a checked declaration

A condition has a telescope of quantified members and a single leaf.
The leaf is an ordinary step, a step at specified binder sorts or a
relation request. Terms retain their binding syntax. A rewritten rule
and either orientation of an equation share one clause representation.

The forward projection is onto exactly the fragment of the authored
grammar without primitive name tests. Reading the same declaration
under a different private relation namespace can change its meaning,
so the namespace belongs to the enclosing checked language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OrderedQueries

open Syntax

section Namespace

/-- Check inside quantified premises too. Local elaboration cannot
silently consume a guard beneath a quantifier. -/
def guardFree : Premise → Bool
  | .freshness _ => false
  | .forAll _ _ body => guardFree body
  | .relationQuery .. | .congruence .. | .scopedStep _ => true

def noPrimitive (l : LanguageDef.Source) : Bool :=
  l.rewrites.all (fun r => r.premises.all guardFree) &&
    l.equations.all (fun e => e.premises.all guardFree)

def prefixChars (width : Nat) : List Char := List.replicate width '#'

def key (width : Nat) (x : String) : String := String.ofList (prefixChars width ++ x.toList)

def read? (width : Nat) (label : String) : Option String :=
  if label.toList.take width = prefixChars width then
    some (String.ofList (label.toList.drop width))
  else none

theorem read_key (width : Nat) (x : String) : read? width (key width x) = some x := by
  have n : (prefixChars width).length = width := by simp [prefixChars]
  have first : (prefixChars width ++ x.toList).take width = prefixChars width := by
    simpa only [n] using (@List.take_left Char (prefixChars width) x.toList)
  have rest : (prefixChars width ++ x.toList).drop width = x.toList := by
    simpa only [n] using (@List.drop_left Char (prefixChars width) x.toList)
  simp [read?,key,first,rest]

theorem read_other {width : Nat} {s : String} (short : s.toList.length < width) :
    read? width s = none := by
  unfold read?
  apply ite_eq_right
  intro eq
  have equal := congrArg List.length eq
  simp only [prefixChars,List.length_replicate,List.length_take] at equal
  omega

theorem key_injective (width : Nat) : Function.Injective (key width) := by
  intro a b h
  have eq := congrArg (read? width) h
  simpa only [read_key, Option.some.injEq] using eq

def inUse (l : LanguageDef.Source) : List String :=
  "eq" :: ((l.rewrites.flatMap (·.premises) ++ l.equations.flatMap (·.premises)).flatMap
    (fun p => p.relationCalls.map Prod.fst))

def width (l : LanguageDef.Source) : Nat :=
  ((inUse l).map (fun n => n.toList.length)).foldr max 0 + 1

private theorem below {m : Nat} {xs : List Nat} (h : m ∈ xs) :
    m ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | mem
    · exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

theorem reserved {l : LanguageDef.Source} {s : String} (h : s ∈ inUse l) :
    read? (width l) s = none :=
  read_other (Nat.lt_succ_of_le (below
    (List.mem_map_of_mem (f := fun n : String => n.toList.length) h)))

def avoids (k : Nat) (p : Premise) : Prop :=
  ∀ c ∈ p.relationCalls, read? k c.1 = none

theorem separated {l : LanguageDef.Source} {p : Premise}
    (used : p ∈ l.rewrites.flatMap (·.premises) ++ l.equations.flatMap (·.premises)) :
    avoids (width l) p := fun _ h =>
  reserved (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, used, List.mem_map_of_mem h⟩))

variable (k : Nat)

def lower : Premise → Premise
  | .freshness c => .relationQuery (key k c.varName) [c.term]
  | .forAll xs x p => .forAll xs x (lower p)
  | other => other

def rule (r : RewriteRule) : RewriteRule := {r with premises := r.premises.map (lower k)}
def law (e : Equation) : Equation := {e with premises := e.premises.map (lower k)}
def language (l : LanguageDef.Source) : LanguageDef.Source :=
  {l with «rewrites» := l.rewrites.map (rule k), equations := l.equations.map (law k)}

theorem free (p : Premise) : guardFree (lower k p) = true := by
  induction p <;> simp only [lower, guardFree, *]

theorem no_primitive (l : LanguageDef.Source) : noPrimitive (language k l) := by
  simp [noPrimitive, language, rule, law, free]

end Namespace

/-- A table request can return bindings. An input-only request has a
single subject and can only retain or discard the enclosing assignment.
The operand is resolved in the caller's own binding frame. -/
inductive Call where
  | input (operand : String) (subject : Pattern)
  | table (name : String) (arguments : List Pattern)

namespace Call

@[match_pattern] def source : Call → Premise
  | .input name subject => .freshness ⟨name, subject⟩
  | .table label args => .relationQuery label args

/-- Only the source reader sees the extra spelling of an input query. -/
def ofSource? : Premise → Option Call
  | .freshness c => some (.input c.varName c.term)
  | .relationQuery name args => some (.table name args)
  | _ => none

@[simp] theorem ofSource_source (q : Call) : ofSource? q.source = some q := by
  cases q <;> rfl

/-- A malformed private call never falls through to a public table. -/
def decode (k : Nat) (label : String) (args : List Pattern) : Option Call :=
  match read? k label with
  | none => some (.table label args)
  | some name => match args with
    | [subject] => some (.input name subject)
    | _ => none

@[simp] theorem decode_input (k : Nat) (name : String) (subject : Pattern) :
    decode k (key k name) [subject] = some (.input name subject) := by
  simp [decode, read_key]

theorem decode_table {k : Nat} {label : String} (safe : read? k label = none)
    (args : List Pattern) : decode k label args = some (.table label args) := by
  simp [decode, safe]

theorem decode_wrong_arity (k : Nat) (name : String) (args : List Pattern)
    (wrong : args.length ≠ 1) : decode k (key k name) args = none := by
  simp only [decode, read_key]
  match args with
  | [] | _ :: _ :: _ => rfl
  | [_] => exact (wrong rfl).elim

/-- The caller decides how to read a name at a given scope and how to
test it against the subject. Success cannot bind a new variable. -/
def filter {α β γ : Type*} (value : α) (subject : Option β) (operand : Option γ)
    (accept : β → γ → Bool) : List α :=
  match subject, operand with
  | some t, some x => if accept t x then [value] else []
  | _, _ => []

theorem filter_mem {α β γ : Type*} {value other : α} {subject : Option β} {operand : Option γ}
    {accept : β → γ → Bool} :
    other ∈ filter value subject operand accept ↔
      other = value ∧ ∃ t x, subject = some t ∧ operand = some x ∧ accept t x := by
  cases subject <;> cases operand <;> simp [filter]
  exact and_comm

end Call

structure Condition where
  members : List (String × String)
  call : (Pattern × Pattern) ⊕ ScopedStepPremise ⊕ (String × List Pattern)

namespace Condition

def issue (k : Nat) : Premise → Condition
  | .congruence s t => ⟨[],.inl (s,t)⟩
  | .scopedStep p => ⟨[],.inr (.inl p)⟩
  | .relationQuery name args => ⟨[],.inr (.inr (name,args))⟩
  | .freshness c => ⟨[],.inr (.inr (key k c.varName,[c.term]))⟩
  | .forAll xs x p =>
    let body := issue k p
    {body with members := (xs,x) :: body.members}

/-- After peeling the quantifiers, classify a stored request using the
private namespace of the issuing language. -/
def query? (k : Nat) (q : Condition) : Option Call :=
  match q.members, q.call with
  | [], .inr (.inr (label,args)) => Call.decode k label args
  | _, _ => none

/-- Both ways of reading a premise give the same invocation at the
current frame. A quantified premise must enter its member frame first. -/
theorem query_issue {k : Nat} {p : Premise} (safe : avoids k p) :
    (issue k p).query? k = Call.ofSource? p := by
  cases p with
  | freshness c => exact Call.decode_input _ _ _
  | relationQuery label args =>
    exact Call.decode_table (safe (label,args.length) List.mem_cons_self) args
  | _ => rfl

def premise (q : Condition) : Premise :=
  let leaf := match q.call with
    | .inl (s,t) => Premise.congruence s t
    | .inr (.inl p) => .scopedStep p
    | .inr (.inr (name,args)) => .relationQuery name args
  q.members.foldr (fun b p => .forAll b.1 b.2 p) leaf

theorem emit (k : Nat) (p : Premise) : (issue k p).premise = lower k p := by
  induction p with
  | forAll xs x body ih => exact congrArg (Premise.forAll xs x) ih
  | _ => rfl

/-- Distinct instructions always have distinct projected syntax. -/
theorem recover (k : Nat) (q : Condition) : issue k q.premise = q := by
  obtain ⟨members,call⟩ := q
  induction members with
  | nil => rcases call with ⟨s,t⟩ | (p | ⟨name,args⟩) <;> rfl
  | cons pair tail ih =>
    obtain ⟨xs,x⟩ := pair
    exact congrArg (fun r : Condition => {r with members := (xs,x)::r.members}) ih

theorem guard_free (q : Condition) : guardFree q.premise := by
  obtain ⟨members,call⟩ := q
  induction members with
  | nil => rcases call with ⟨s,t⟩ | (p | ⟨name,args⟩) <;> rfl
  | cons _ _ ih => exact ih

theorem representable (p : Premise) :
    (∃ q : Condition, q.premise = p) ↔ guardFree p := by
  constructor
  · rintro ⟨q,rfl⟩
    exact q.guard_free
  · intro h
    refine ⟨issue 0 p,?_⟩
    rw [emit]
    induction p with
    | freshness => contradiction
    | forAll xs x body ih => exact congrArg (Premise.forAll xs x) (ih h)
    | _ => rfl

end Condition

structure Clause where
  name : String
  typeContext : List (String × TypeExpr)
  conditions : List Condition
  left : Pattern
  right : Pattern
  bindings : Option RuleBindingSpec

namespace Clause

def ofRule (k : Nat) (r : RewriteRule) : Clause :=
  ⟨r.name,r.typeContext,r.premises.map (Condition.issue k),r.left,r.right,r.bindings⟩

def ofLaw (k : Nat) (e : Equation) : Clause :=
  ⟨e.name,e.typeContext,e.premises.map (Condition.issue k),e.left,e.right,e.bindings⟩

def rewrite (r : Clause) : RewriteRule :=
  ⟨r.name,r.typeContext,r.conditions.map Condition.premise,r.left,r.right,r.bindings⟩

def equation (r : Clause) : Equation :=
  ⟨r.name,r.typeContext,r.conditions.map Condition.premise,r.left,r.right,r.bindings⟩

theorem project_rule (k : Nat) (r : RewriteRule) : (ofRule k r).rewrite = rule k r := by
  simp only [rewrite,ofRule,List.map_map,Function.comp_def,Condition.emit,rule]

theorem project_law (k : Nat) (e : Equation) : (ofLaw k e).equation = law k e := by
  simp only [equation,ofLaw,List.map_map,Function.comp_def,Condition.emit,law]

theorem recover_rule (k : Nat) (r : Clause) : ofRule k r.rewrite = r := by
  simp [ofRule,rewrite,List.map_map,Function.comp_def,Condition.recover]

theorem recover_law (k : Nat) (r : Clause) : ofLaw k r.equation = r := by
  simp [ofLaw,equation,List.map_map,Function.comp_def,Condition.recover]

end Clause

private theorem fixed {k : Nat} {p : Premise} (clean : guardFree p) : lower k p = p := by
  induction p with
  | freshness => contradiction
  | forAll xs x body ih => exact congrArg (Premise.forAll xs x) (ih clean)
  | _ => rfl

theorem already_lowered {l : LanguageDef.Source} (clean : noPrimitive l) (k : Nat) : language k l = l := by
  simp only [noPrimitive,Bool.and_eq_true,List.all_eq_true] at clean
  have rs : l.rewrites.map (rule k) = l.rewrites := by
    refine List.map_eq_self_iff.mpr fun r hr => ?_
    have ps : r.premises.map (lower k) = r.premises :=
      List.map_eq_self_iff.mpr fun p hp => fixed (clean.1 r hr p hp)
    simp only [rule,ps]
  have es : l.equations.map (law k) = l.equations := by
    refine List.map_eq_self_iff.mpr fun e he => ?_
    have ps : e.premises.map (lower k) = e.premises :=
      List.map_eq_self_iff.mpr fun p hp => fixed (clean.2 e he p hp)
    simp only [law,ps]
  simp only [language,rs,es]

#print axioms Condition.representable
#print axioms Condition.recover
#print axioms Clause.project_rule
#print axioms Clause.project_law

end Mettapedia.OSLF.MeTTaIL.OrderedQueries
