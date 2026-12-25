module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ValuesOfSequents
public import Mettapedia.GSLT.Dedukti.FactsOfPatterns
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# What Dedukti's kernel says of rewrite rules

The theory `Rules` of the kernel's page decides whether a rewrite rule may be taken. The logic has no judgment for what
it says, so here it gets a meaning in the calculus itself. An expression of the page stands for a term of the
λΠ-calculus, a fact for a `PatternFact`, and a rule for a `RuleForm` (`Meaning`, `operations`). `judgments` lists what
each judgment says about them. The most important ones are these.

* `pattern(p, q, A, F)`: whenever the term `q` has a type, it has the type `A`, and the facts `F` hold.
* `splits(a, b, F)`: if `a` and `b` are convertible, then the facts `F` hold.
* `under(F, S, L, W and r of A, r')`: if all facts of `F`, `S` and `L` hold, then `r'` has the type `A`.
* `keeps(R, S, W, Q)`: if the facts `S` hold, then the rule `Q` keeps types.

What a judgment says depends on a typing with certain laws (`RuleTypingLaws`), and on the place where it is said
(`Stage`): the context of the variables, and whether terms are compared by what the file has said so far, or by all that
is convertible in the end. A judgment with a type says something only in a context whose entries are types.

Of six judgments nothing is claimed (`free`): that a constant is `definable`, that a term is a `variable` of the rule or
a `place` in its left side, that it is `loose`, that a fact is `known` or `held`. Whether they are true makes no
difference for what the others say.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst0)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (TreeValues)
open Mettapedia.GSLT.Dedukti (Theory Conv ConvApplied PatternFact RuleForm RuleTypingLaws RigidHead underBinder raised
  consAssignment inst_pi inst_lam)
open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## What trees stand for -/

/-- **What a tree stands for**: a term, a number of arguments, a fact about the variables of a rule, or a rule. Only the
part for the sort of the tree is looked at. -/
@[ext] structure Meaning where
  term : LF.Term := .srt .type
  depth : Nat := 0
  fact : PatternFact := .nothing
  rule : RuleForm := .arrow (.srt .type) (.srt .type)

namespace Meaning

/-- What an instance stands for. -/
def inst (σ : Nat → LF.Term) (a : Meaning) : Meaning :=
  ⟨Dedukti.inst σ a.term, a.depth, a.fact.inst σ, a.rule.inst σ⟩

theorem inst_inst (σ τ : Nat → LF.Term) (a : Meaning) :
    (a.inst τ).inst σ = a.inst fun i => Dedukti.inst σ (τ i) :=
  Meaning.ext (Dedukti.inst_inst σ τ a.term) rfl (a.fact.inst_inst σ τ) (a.rule.inst_inst σ τ)

theorem inst_self (a : Meaning) : a.inst .var = a :=
  Meaning.ext (Dedukti.inst_self a.term) rfl a.fact.inst_self a.rule.inst_self
end Meaning

/-- **The value of a tree**: what it stands for, and for a function what its body stands for. The variable of the
function is the first one there. -/
structure Value where
  here : Meaning
  body : Meaning := {}

namespace Value

/-- What an instance stands for. -/
def move (σ : Nat → LF.Term) (v : Value) : Value := ⟨v.here.inst σ, v.body.inst (underBinder σ)⟩

theorem move_move (σ τ : Nat → LF.Term) (v : Value) : (v.move τ).move σ = v.move fun i => Dedukti.inst σ (τ i) :=
  congrArg₂ Value.mk (v.here.inst_inst σ τ)
    ((v.body.inst_inst _ _).trans (congrArg v.body.inst (Dedukti.underBinder_comp σ τ)))

theorem move_self (v : Value) : v.move .var = v :=
  congrArg₂ Value.mk v.here.inst_self ((congrArg v.body.inst Dedukti.underBinder_var).trans v.body.inst_self)
end Value

/-! ## Operations -/

/-- What some fields with so many binders stand for after a move. -/
def movedAll (σ : Nat → LF.Term) : List Nat → List Meaning → List Meaning
  | n :: ns, a :: as => a.inst (underBinder^[n] σ) :: movedAll σ ns as
  | _, _ => []

/-- What the fields stand for, if they have so many binders. -/
def fieldsWith : List Nat → List (Nat × Value) → Option (List Meaning)
  | [], [] => some []
  | n :: ns, (k, v) :: fields => bif Nat.beq n k then (fieldsWith ns fields).map (v.here :: ·) else none
  | _, _ => none

theorem fieldsWith_length : ∀ {ns : List Nat} {fields : List (Nat × Value)} {as : List Meaning},
    fieldsWith ns fields = some as → as.length = ns.length
  | [], [], _, found => by cases found; rfl
  | n :: ns, (k, v) :: fields, as, found => by
      rw [fieldsWith] at found
      cases same : Nat.beq n k with
      | false => rw [same] at found; cases found
      | true =>
        rw [same] at found
        obtain ⟨others, there, rfl⟩ := Option.map_eq_some_iff.mp found
        exact congrArg (· + 1) (fieldsWith_length there)
  | [], _ :: _, _, found => by cases found
  | _ :: _, [], _, found => by cases found

theorem fieldsWith_moved (σ : Nat → LF.Term) : ∀ (ns : List Nat) (fields : List (Nat × Value)),
    fieldsWith ns (fields.map fun f => (f.1, f.2.move (underBinder^[f.1] σ))) =
      (fieldsWith ns fields).map (movedAll σ ns)
  | [], [] => rfl
  | n :: ns, (k, v) :: fields => by
      rw [List.map_cons, fieldsWith, fieldsWith, fieldsWith_moved σ ns fields]
      cases same : Nat.beq n k with
      | false => rfl
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true same
        cases fieldsWith ns fields <;> rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem fieldsWith_related {R : Meaning → Meaning → Prop} {fields fields' : List (Nat × Value)}
    (related : List.Forall₂ (fun f g => f.1 = g.1 ∧ R f.2.here g.2.here) fields fields') : ∀ ns : List Nat,
      (fieldsWith ns fields = none ∧ fieldsWith ns fields' = none) ∨
        ∃ as as', fieldsWith ns fields = some as ∧ fieldsWith ns fields' = some as' ∧ List.Forall₂ R as as' := by
  induction related with
  | nil => rintro (_ | ⟨n, ns⟩) <;> [exact .inr ⟨[], [], rfl, rfl, .nil⟩; exact .inl ⟨rfl, rfl⟩]
  | @cons f g _ _ first _ ih =>
    obtain ⟨k, v⟩ := f
    obtain ⟨k', w⟩ := g
    obtain ⟨rfl, first⟩ : k = k' ∧ R v.here w.here := first
    rintro (_ | ⟨n, ns⟩)
    · exact .inl ⟨rfl, rfl⟩
    · rw [fieldsWith, fieldsWith]
      cases Nat.beq n k with
      | false => exact .inl ⟨rfl, rfl⟩
      | true =>
        rcases ih ns with ⟨none, none'⟩ | ⟨as, as', found, found', all⟩
        · rw [none, none']
          exact .inl ⟨rfl, rfl⟩
        · rw [found, found']
          exact .inr ⟨_, _, rfl, rfl, .cons first all⟩

/-- Close the two laws of an operation with up to three fields. -/
local macro "operation_moves" : tactic => `(tactic| (
  rintro σ (_ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, as⟩⟩⟩⟩) count <;>
  first
  | cases count; done
  | rfl
  | exact congrArg (fun t => ({ term := t } : Meaning)) (inst_pi _ _ _)
  | exact congrArg (fun t => ({ term := t } : Meaning)) (inst_lam _ _ _)))

@[inherit_doc tacticOperation_moves]
local macro "operation_compares" : tactic => `(tactic| (
  rintro theory _ _ (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩) <;>
  first
  | exact .refl _
  | exact a
  | exact c
  | exact Conv.pi a b
  | exact Conv.lam a b
  | exact Conv.app a b))

/-- **An operation on what trees stand for.** It can be computed before or after a move, and it keeps conversion. -/
structure Operation where
  /-- The numbers of the binders of its fields. -/
  binders : List Nat
  meaning : List Meaning → Meaning
  moves : ∀ (σ : Nat → LF.Term) (as : List Meaning), as.length = binders.length →
    (meaning as).inst σ = meaning (movedAll σ binders as) := by operation_moves
  compares : ∀ {theory : Theory} {as as' : List Meaning}, List.Forall₂ (fun a a' => Conv theory a.term a'.term) as as' →
    Conv theory (meaning as).term (meaning as').term := by operation_compares

/-- **What the operations of the page stand for**, by their names. -/
def operations : List (String × Operation) := [
  ("Type", { binders := [], meaning := fun _ => { term := .srt .type } }),
  ("Kind", { binders := [], meaning := fun _ => { term := .srt .kind } }),
  ("Sort", { binders := [0], meaning := fun | [s] => { term := s.term } | _ => {} }),
  ("Pi", { binders := [0, 1], meaning := fun | [A, B] => { term := .pi A.term B.term } | _ => {} }),
  ("Lam", { binders := [0, 1], meaning := fun | [A, t] => { term := .lam A.term t.term } | _ => {} }),
  ("App", { binders := [0, 0], meaning := fun | [f, a] => { term := .app f.term a.term } | _ => {} }),
  ("Here", { binders := [], meaning := fun _ => { depth := 0 } }),
  ("Below", { binders := [0], meaning := fun | [k] => { depth := k.depth + 1 } | _ => {} }),
  ("One", { binders := [], meaning := fun _ => {} }),
  ("More", { binders := [0], meaning := fun _ => {} }),
  ("Fun", { binders := [1], meaning := fun _ => {} }),
  ("Arrow", { binders := [0, 0], meaning := fun | [p, q] => { rule := .arrow p.term q.term } | _ => {} }),
  ("Variable", { binders := [1], meaning := fun | [R] => { rule := .variable R.rule } | _ => {} }),
  ("Annotated", { binders := [0, 1], meaning := fun | [_, R] => { rule := .variable R.rule } | _ => {} }),
  ("Guarded", { binders := [0, 1], meaning := fun | [t, R] => { rule := .guarded t.term R.rule } | _ => {} }),
  ("Nothing", { binders := [], meaning := fun _ => { fact := .nothing } }),
  ("Both", { binders := [0, 0], meaning := fun | [F, G] => { fact := .both F.fact G.fact } | _ => {} }),
  ("Has", { binders := [0, 0], meaning := fun | [e, A] => { fact := .has e.term A.term } | _ => {} }),
  ("Gives", { binders := [0, 0, 0], meaning := fun
    | [k, v, w] => { fact := .gives k.depth v.term w.term }
    | _ => {} }),
  ("Are", { binders := [0, 0], meaning := fun | [a, b] => { fact := .are a.term b.term } | _ => {} }),
  ("Waits", { binders := [0, 0], meaning := fun | [a, b] => { fact := .are a.term b.term } | _ => {} }),
  ("Each", { binders := [0, 1], meaning := fun | [D, F] => { fact := .each D.term F.fact } | _ => {} }),
  ("Wanted", { binders := [0, 0, 0], meaning := fun | [_, _, B] => { term := B.term } | _ => {} })]

/-- These are the operations of the page. -/
theorem operations_names : operations.map (·.1) = operationNames := by rfl

/-- What an operation stands for. -/
def Operation.value (o : Operation) (fields : List (Nat × Value)) : Meaning :=
  ((fieldsWith o.binders fields).map o.meaning).getD {}

theorem Operation.value_moved (o : Operation) (σ : Nat → LF.Term) (fields : List (Nat × Value)) :
    (o.value fields).inst σ = o.value (fields.map fun f => (f.1, f.2.move (underBinder^[f.1] σ))) := by
  unfold value
  rw [fieldsWith_moved]
  cases found : fieldsWith o.binders fields with
  | none => rfl
  | some as => exact o.moves σ as (fieldsWith_length found)

theorem Operation.value_related (o : Operation) {theory : Theory} {fields fields' : List (Nat × Value)}
    (related : List.Forall₂ (fun f g => f.1 = g.1 ∧ Conv theory f.2.here.term g.2.here.term) fields fields') :
    Conv theory (o.value fields).term (o.value fields').term := by
  unfold value
  rcases fieldsWith_related (R := fun a a' => Conv theory a.term a'.term) related o.binders with
    ⟨none, none'⟩ | ⟨as, as', found, found', all⟩
  · rw [none, none']
    exact .refl _
  · rw [found, found']
    exact o.compares all

/-- What the operation with this number stands for. -/
def operationValue (i : Nat) (fields : List (Nat × Value)) : Meaning :=
  match operations[i]? with
  | some o => o.2.value fields
  | none => {}

theorem operationValue_moved (i : Nat) (σ : Nat → LF.Term) (fields : List (Nat × Value)) :
    (operationValue i fields).inst σ =
      operationValue i (fields.map fun f => (f.1, f.2.move (underBinder^[f.1] σ))) := by
  unfold operationValue
  cases operations[i]? with
  | none => rfl
  | some o => exact o.2.value_moved σ fields

theorem operationValue_related (i : Nat) {theory : Theory} {fields fields' : List (Nat × Value)}
    (related : List.Forall₂ (fun f g => f.1 = g.1 ∧ Conv theory f.2.here.term g.2.here.term) fields fields') :
    Conv theory (operationValue i fields).term (operationValue i fields').term := by
  unfold operationValue
  cases operations[i]? with
  | none => exact .refl _
  | some o => exact o.2.value_related related

/-- What the body of a function stands for, from the field of the function. -/
def bodyValue (fields : List (Nat × Value)) : Meaning :=
  match fieldsWith [1] fields with
  | some [a] => a
  | _ => {}

theorem bodyValue_moved (σ : Nat → LF.Term) (fields : List (Nat × Value)) :
    (bodyValue fields).inst (underBinder σ) =
      bodyValue (fields.map fun f => (f.1, f.2.move (underBinder^[f.1] σ))) := by
  unfold bodyValue
  rw [fieldsWith_moved]
  cases found : fieldsWith [1] fields with
  | none => rfl
  | some as =>
    match as, fieldsWith_length found with
    | [a], _ => rfl

/-- **What a head stands for.** `name` gives the names of the constants. -/
def combine (name : Nat → String) : HeadCode → List (Nat × Value) → Value
  | .operation i _, fields => ⟨operationValue i fields, {}⟩
  | .lambda _ _, fields => ⟨{}, bodyValue fields⟩
  | .unknown n, _ => ⟨{ term := .con (name n) }, {}⟩
  | _, _ => ⟨{}, {}⟩

theorem combine_moved (name : Nat → String) (σ : Nat → LF.Term) (h : HeadCode) (fields : List (Nat × Value)) :
    (combine name h fields).move σ = combine name h (fields.map fun f => (f.1, f.2.move (underBinder^[f.1] σ))) := by
  cases h with
  | operation i _ => exact congrArg (Value.mk · {}) (operationValue_moved i σ fields)
  | lambda _ _ => exact congrArg (Value.mk {}) (bodyValue_moved σ fields)
  | _ => rfl

/-- **The values of the trees of the page.** A move puts terms for the variables. -/
def values (name : Nat → String) : TreeValues HeadCode where
  Value := Value
  Move := Nat → LF.Term
  act := Value.move
  under := underBinder
  raise := raised
  newest := ⟨{ term := .var 0 }, {}⟩
  combine := combine name
  act_newest κ := congrArg (fun t => (⟨{ term := t }, {}⟩ : Value)) (Dedukti.inst_var _ 0)
  act_raise κ v := by
    rw [Value.move_move, Value.move_move]
    refine congrArg v.move (funext fun i => ?_)
    exact (Dedukti.inst_var _ (i + 1)).trans (Dedukti.inst_raised _).symm
  act_combine κ h fields := combine_moved name κ h fields

/-! ## What the judgments say -/

/-- **A place where a judgment is said**: the context of the variables, and whether terms are compared strictly, by what
has been told so far. -/
structure Stage where
  context : Ctx
  strict : Bool

/-- The theory by which terms are compared there. -/
def Stage.theory (told used : Theory) (s : Stage) : Theory := bif s.strict then told else used

section Judgments
variable {told used : Theory} {static : String → Prop} (L : RuleTypingLaws told used static)

/-- Two terms are convertible. -/
def Same (_ : RuleTypingLaws told used static) (s : Stage) (t u : LF.Term) : Prop := Conv (s.theory told used) t u

/-- A term has a type, if the entries of the context are types. -/
def Typed (s : Stage) (t A : LF.Term) : Prop := L.Entries s.context → L.Ty s.context t A

/-- The body of a function is convertible with a term that does not mention the variable. -/
def Without (s : Stage) (f u : Value) : Prop :=
  ∀ a, Same L s (Dedukti.inst (consAssignment a .var) f.body.term) u.here.term

/-- The operation `c` is associative and commutative. -/
def IsSum (s : Stage) (c : LF.Term) : Prop :=
  (∀ a b, Same L s (.app (.app c a) b) (.app (.app c b) a)) ∧
    ∀ a b d, Same L s (.app (.app c (.app (.app c a) b)) d) (.app (.app c a) (.app (.app c b) d))

/-- If a fact holds below a variable of the type `D`, then the other one holds. -/
def Closes (s : Stage) (D F G : Value) : Prop :=
  F.body.fact.Holds L (D.here.term :: s.context) → G.here.fact.Holds L s.context

/-- If two terms are convertible, then a fact holds. -/
def Splits (s : Stage) (a b F : Value) : Prop := Conv used a.here.term b.here.term → F.here.fact.Holds L s.context

/-- Whenever `q` has a type, it has the type `A`, and a fact holds. -/
def Pattern (s : Stage) (q A F : Value) : Prop := s.strict = true → L.Entries s.context → ∀ T,
  L.Ty s.context q.here.term T → L.Ty s.context q.here.term A.here.term ∧ F.here.fact.Holds L s.context

/-- If `q` has the type `A`, then a fact holds. -/
def Suits (s : Stage) (A q F : Value) : Prop := s.strict = true → L.Entries s.context →
  L.Ty s.context q.here.term A.here.term → F.here.fact.Holds L s.context

/-- If `v` with `k` arguments is convertible with `w`, then `u` is convertible with `w`. -/
def Expands (_ : RuleTypingLaws told used static) (k : Nat) (v w u : LF.Term) : Prop :=
  ConvApplied used k v w → Conv used u w

/-- If the facts `F`, `S` and `W` hold, then the term `t` has the type `A`. -/
def Under (s : Stage) (F S W : PatternFact) (A t : LF.Term) : Prop :=
  F.Holds L s.context → S.Holds L s.context → W.Holds L s.context → Typed L s t A

/-- If the facts `S` hold, then the rule `Q` keeps types. -/
def Keeps (s : Stage) (S : PatternFact) (Q : RuleForm) : Prop :=
  s.strict = true → S.Holds L s.context → Q.Keeps L s.context .var

/-- Nothing is claimed of the judgment. -/
def free : Stage → List Value → Prop := fun _ _ => True

/-- **What the judgments of the page say**, by their names. The last one is the equation. -/
def judgments : List (String × (Stage → List Value → Prop)) := [
  ("typed", fun s => fun | [t, A] => Typed L s t.here.term A.here.term | _ => False),
  ("fires", fun s => fun | [e, w] => Same L s e.here.term w.here.term | _ => False),
  ("head", fun s => fun | [e, w] => Same L s e.here.term w.here.term | _ => False),
  ("applied", fun s => fun | [f, a, w] => Same L s (.app f.here.term a.here.term) w.here.term | _ => False),
  ("gives", fun s => fun
    | [k, v, w] => ConvApplied (s.theory told used) k.here.depth v.here.term w.here.term
    | _ => False),
  ("inside", fun s => fun | [_, e, w] => Same L s e.here.term w.here.term | _ => False),
  ("same", fun s => fun | [a, b] => Same L s a.here.term b.here.term | _ => False),
  ("meets", fun s => fun | [a, b] => Same L s a.here.term b.here.term | _ => False),
  ("without", fun s => fun | [f, u] => Without L s f u | _ => False),
  ("outside", fun s => fun | [f, u] => Without L s f u | _ => False),
  ("ac", fun s => fun | [c] => IsSum L s c.here.term | _ => False),
  ("unit", fun s => fun | [c, u] => ∀ a, Same L s (.app (.app c.here.term a) u.here.term) a | _ => False),
  ("flat", fun s => fun | [_, e, _, w] => Same L s e.here.term w.here.term | _ => False),
  ("onto", fun s => fun
    | [c, e, _, a, _, w] => Same L s (.app (.app c.here.term e.here.term) a.here.term) w.here.term
    | _ => False),
  ("among", fun s => fun
    | [c, _, e, a, _, r] => Same L s e.here.term (.app (.app c.here.term a.here.term) r.here.term)
    | _ => False),
  ("taken", fun s => fun
    | [c, _, e, a, _, r] => Same L s e.here.term (.app (.app c.here.term a.here.term) r.here.term)
    | _ => False),
  ("minus", fun s => fun
    | [c, _, e, _, a, _, r] => Same L s e.here.term (.app (.app c.here.term a.here.term) r.here.term)
    | _ => False),
  ("equal", fun s => fun | [_, _, e, w] => Same L s e.here.term w.here.term | _ => False),
  ("divided", fun s => fun
    | [c, _, e, a, _, r] => Same L s e.here.term (.app (.app c.here.term a.here.term) r.here.term)
    | _ => False),
  ("some", fun s => fun
    | [c, _, e, a, _, r] => Same L s e.here.term (.app (.app c.here.term a.here.term) r.here.term)
    | _ => False),
  ("fits", fun s => fun
    | [c, _, e, _, q, a] => Same L s e.here.term
        (.app (.app c.here.term a.here.term) (subst0 a.here.term q.body.term))
    | _ => False),
  ("declared", fun s => fun | [t, A] => Typed L s t.here.term A.here.term | _ => False),
  ("type", fun s => fun | [_, u, A] => Typed L s u.here.term A.here.term | _ => False),
  ("sorted", fun s => fun | [_, u, S] => Typed L s u.here.term S.here.term | _ => False),
  ("product", fun s => fun | [_, u, A, B] => Typed L s u.here.term (.pi A.here.term B.body.term) | _ => False),
  ("checks", fun s => fun | [_, A, u] => Typed L s u.here.term A.here.term | _ => False),
  ("injective", fun _ => fun | [c] => ∃ n, static n ∧ c.here.term = .con n | _ => False),
  ("definable", free),
  ("variable", free),
  ("bound", fun _ => fun | [a] => ∃ i, a.here.term = .var i | _ => False),
  ("place", free),
  ("rigid", fun _ => fun | [t] => RigidHead static t.here.term | _ => False),
  ("loose", free),
  ("pattern", fun s => fun | [_, q, A, F] => Pattern L s q A F | _ => False),
  ("suits", fun s => fun | [_, A, q, F] => Suits L s A q F | _ => False),
  ("closes", fun s => fun | [D, F, G] => Closes L s D F G | _ => False),
  ("leaves", fun s => fun | [D, F, G] => Closes L s D F G | _ => False),
  ("splits", fun s => fun | [a, b, F] => Splits L s a b F | _ => False),
  ("parts", fun s => fun | [a, b, F] => Splits L s a b F | _ => False),
  ("known", free),
  ("expands", fun _ => fun
    | [k, v, w, u] => Expands L k.here.depth v.here.term w.here.term u.here.term
    | _ => False),
  ("under", fun s => fun
    | [F, S, W, g, r] => Under L s F.here.fact S.here.fact W.here.fact g.here.term r.here.term
    | _ => False),
  ("last", fun s => fun
    | [W, g, r] => W.here.fact.Holds L s.context → Typed L s r.here.term g.here.term
    | _ => False),
  ("held", free),
  ("keeps", fun s => fun | [_, S, _, Q] => Keeps L s S.here.fact Q.here.rule | _ => False),
  ("==", fun s => fun | [l, r] => Same L s l.here.term r.here.term | _ => False)]

/-- These are the judgments of the page and the equation. -/
theorem judgments_names : (judgments L).map (·.1) = judgmentNames ++ ["=="] := by rfl

/-- What a judgment says by its number. -/
def Said (s : Stage) (i : Nat) (vs : List Value) : Prop :=
  ((judgments L)[i]?.map (·.2)).getD (fun _ _ => False) s vs
end Judgments

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues
