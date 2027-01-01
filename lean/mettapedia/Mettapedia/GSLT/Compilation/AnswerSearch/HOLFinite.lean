module

public import Mettapedia.GSLT.Compilation.AnswerSearch.HOLReplacement
public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution
public import Mettapedia.Languages.HOLLight.ProofDataEncoding

/-!
# A bounded call site for each HOL request

A node supplies a rule request, a claimed theorem and its child requests.
The arity test precedes any proof calls. The local HOL primitive checks the
label and claimed theorem. Passing it leaves at most two recursive calls.
A child must produce the exact theorem in its own premise slot.

The PeTTa program below consumes trees prepared by this local test. Its
matcher and equations perform the remaining recursive checks. The public
observation includes the entire theorem and the final world. All claims
about the program concern inputs produced by the layout. A caller that
can supply arbitrary tags instead could circumvent the local rule check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.HOL

open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight

/-- All ten inferences have at most two input theorems. -/
theorem inference_arity (r : InferenceRequest) : r.premises.length ≤ 2 := by
  cases r <;> simp [InferenceRequest.premises]

theorem request_arity (r : RuleRequest) : r.premises.length ≤ 2 := by
  cases r with
  | inference r => exact inference_arity r
  | «axiom» => exact Nat.zero_le _

/-- A local instruction retains the children in their original positions.
Two slots can hold the very same proof. -/
inductive Instruction (Q : Type) where
  | reject
  | emit (out : Theorem)
  | unary (out expected : Theorem) (child : Q)
  | binary (out first second : Theorem) (left right : Q)

variable {Q : Type}

def ports (out : Theorem) : List Theorem → (n : Nat) → (Fin n → Q) → Instruction Q
  | [], 0, _ => .emit out
  | [a], 1, children => .unary out a (children 0)
  | [a,b], 2, children => .binary out a b (children 0) (children 1)
  | _, _, _ => .reject

/-- The only primitive computation on HOL syntax is local to this node.
In particular it never asks whether any child is valid. -/
def prepare (out : Theorem) (r : RuleRequest) (n : Nat) (children : Fin n → Q) :
    Instruction Q :=
  if n = r.premises.length then
    if r.check noAxioms = some out then ports out r.premises n children else .reject
  else .reject

def instruction : Article → Instruction Article
  | .node out r n children => prepare out r n children

def requireChild (child : Article) (expected : Theorem) (next : Code Article Theorem) :
    Code Article Theorem :=
  .letE (.call child) fun result => if result = expected then next else .empty

def Instruction.code : Instruction Article → Code Article Theorem
  | .reject => .empty
  | .emit out => .quote out
  | .unary out a p => requireChild p a (.quote out)
  | .binary out a b p q => requireChild p a (requireChild q b (.quote out))

def checked : Equations Article Theorem := fun p => (instruction p).code

theorem wrong_arity (out : Theorem) (r : RuleRequest) {n : Nat} (children : Fin n → Article)
    (bad : n ≠ r.premises.length) : checked (.node out r n children) = .empty := by
  simp [checked, instruction, prepare, bad, Instruction.code]

theorem excess_children (out : Theorem) (r : RuleRequest) {n : Nat}
    (children : Fin n → Article) (many : 2 < n) :
    checked (.node out r n children) = .empty :=
  wrong_arity out r children (Nat.ne_of_gt ((request_arity r).trans_lt many))

/-- A syntactic bound on calls in one equation, uniform over *all*
values that could come back to its continuations. -/
inductive CallsAtMost : Nat → Code Article Theorem → Prop where
  | reject {k} : CallsAtMost k .empty
  | emit {k t} : CallsAtMost k (.quote t)
  | check {k p body} (rest : ∀ t, CallsAtMost k (body t)) :
      CallsAtMost (k+1) (.letE (.call p) body)

theorem CallsAtMost.require {k : Nat} {e : Code Article Theorem}
    (h : CallsAtMost k e) (p : Article) (a : Theorem) :
    CallsAtMost (k+1) (requireChild p a e) := by
  apply CallsAtMost.check
  intro t
  split
  · exact h
  · exact .reject

theorem checked_bound (p : Article) : CallsAtMost 2 (checked p) := by
  unfold checked
  cases instruction p with
  | reject => exact .reject
  | emit => exact .emit
  | unary _ a t => exact CallsAtMost.require .emit t a
  | binary _ a b t u => exact CallsAtMost.require (.require .emit u b) t a

private theorem finishes_empty (o : Order) (ρ : Replies Article Theorem) :
    Search.Finishes (Code.eval o ρ .empty) [] := by
  intro ys
  simp [Code.eval, Search.start, Search.exactList]

private theorem finishes_emit (o : Order) (ρ : Replies Article Theorem) (out : Theorem) :
    Search.Finishes (Code.eval o ρ (.quote out)) [out] := by
  intro ys
  simp [Code.eval, Search.start, Search.exactList]

private theorem finishes_require {o : Order} {ρ : Replies Article Theorem}
    {p : Article} {e : Code Article Theorem} {xs : List Theorem}
    (a : Theorem) (child : Search.Finishes (ρ p) (fold p).toList)
    (rest : Search.Finishes (e.eval o ρ) xs) :
    Search.Finishes ((requireChild p a e).eval o ρ) (if fold p = some a then xs else []) := by
  rw [requireChild, Code.eval, Code.eval]
  cases h : fold p with
  | none =>
    rw [h] at child
    exact child.start.bind_nil
  | some t =>
    rw [h] at child
    apply child.start.bind_single
    by_cases same : t = a
    · simpa [same] using rest
    · simpa [same] using finishes_empty o ρ

private theorem finishes_ports (o : Order) (ρ : Replies Article Theorem) (result : Theorem)
    (ps : List Theorem) (small : ps.length ≤ 2) (children : Fin ps.length → Article)
    (ih : ∀ i, Search.Finishes (ρ (children i)) (fold (children i)).toList) :
    Search.Finishes ((ports result ps ps.length children).code.eval o ρ)
      (if List.ofFn (fun i => fold (children i)) = ps.map some then [result] else []) := by
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · simpa [ports, Instruction.code] using finishes_emit o ρ result
  · simpa [ports, Instruction.code, List.ofFn_succ] using
      finishes_require a (ih 0) (finishes_emit o ρ result)
  · simpa [ports, Instruction.code, List.ofFn_succ, ← ite_and] using
      finishes_require a (ih 0) (finishes_require b (ih 1) (finishes_emit o ρ result))
  · simp at small

/-- Termination and exactness for every finite input, including a failed
primitive, a misplaced child, a rejected subtree and a wrong arity. -/
theorem checked_finishes (o : Order) (p : Article) :
    Search.Finishes (checked.runs o p) (fold p).toList := by
  induction p with
  | node out r n children ih =>
    rw [Equations.unfold_at, fold]
    change RuleRequest at r
    change Search.Finishes ((prepare out r n children).code.eval o (checked.runs o)) _
    unfold prepare
    by_cases arity : n = r.premises.length
    · subst n
      by_cases good : r.check noAxioms = some out
      · simpa [good, apply_ite Option.toList] using
          finishes_ports o (Equations.runs checked o) out r.premises (request_arity r) children ih
      · simp only [↓reduceIte, good, and_false, Option.toList_none]
        exact finishes_empty o _
    · have bad : List.ofFn (fun i => fold (children i)) ≠ r.premises.map some := by
        intro h
        exact arity (by simpa using congrArg List.length h)
      simp only [arity, bad, false_and, ↓reduceIte, Option.toList_none]
      exact finishes_empty o _

private theorem folded_list (p : Article) :
    (fold p).toList = if p.valid (ruleWitness noAxioms) then [p.concl] else [] := by
  cases h : fold p with
  | none =>
    have bad : ¬ p.valid (ruleWitness noAxioms) = true :=
      fun good => by cases h.symm.trans ((fold_iff p p.concl).mpr ⟨good, rfl⟩)
    simp [bad]
  | some t =>
    obtain ⟨good, eq⟩ := (fold_iff p t).mp h
    simp [good, eq]

theorem checked_result (o : Order) (p : Article) (b : Multiset Theorem) :
    checked.Returns o p b ↔ equations.Returns o p b := by
  rw [article_result, Equations.Returns, (checked_finishes o p).ends_iff, folded_list]
  split <;> simp

theorem replace_with_checked {C : Type*} (client : C → Code (Article ⊕ C) Theorem)
    (c : C) (out : Multiset Theorem) :
    (equations.link id client).Returns .written (.inr c) out ↔
      (checked.link id client).Returns .written (.inr c) out := by
  apply Equations.replace_total
  intro p
  have original := (ProofInputs.finishes (ruleWitness noAxioms) .written p).gives
  rw [← compile_reports, ← folded_list] at original
  exact ⟨_, original, (checked_finishes .written p).gives⟩

namespace FiniteProgram

open Mettapedia.OSLF.Binding.WireCodec
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program Equation)
open Eval (Control clauses)
open CompletedEquations
open PeTTaExecution

def dataAtom : Data → Atom
  | .atom n => .grounded (.int n)
  | .pair a b => .expression [dataAtom a, dataAtom b]

theorem dataAtom_injective : Function.Injective dataAtom := by
  intro a
  induction a with
  | atom n => intro b h; cases b <;> simp [dataAtom] at h ⊢; exact h
  | pair a b ha hb =>
    intro c h
    cases c <;> simp [dataAtom] at h ⊢
    exact ⟨ha h.1, hb h.2⟩

def encode (t : Theorem) := dataAtom (SyntaxEncoding.theoremCodec.put t)
def request (r : RuleRequest) := dataAtom (ProofDataEncoding.requestCodec.put r)

theorem encode_injective : Function.Injective encode :=
  dataAtom_injective.comp SyntaxEncoding.theoremCodec.put_injective

theorem request_injective : Function.Injective request :=
  dataAtom_injective.comp ProofDataEncoding.requestCodec.put_injective

/-- Local test supplied to the finite equation table. The index is the
number of supplied children. Their labels and claims are inaccessible. -/
def tag (out : Theorem) (r : RuleRequest) (n : Nat) : String :=
  if n = r.premises.length then
    if r.check noAxioms = some out then "step" else "invalid"
  else "invalid"

/-- The data supplied to the rows retains even a rejected node with its
original children. Encoding a tree and asking a child are distinct. -/
def tree : Article → Atom
  | .node out r n children =>
    .expression [.symbol (tag out r n), encode out, request r,
      .expression (r.premises.map encode), .expression (List.ofFn fun i => tree (children i))]

theorem tree_injective : Function.Injective tree := by
  intro p
  induction p with
  | node out r n children ih =>
    rintro ⟨out', r', n', children'⟩ h
    simp only [tree, Atom.expression.injEq, List.cons.injEq] at h
    have claim := encode_injective h.2.1
    have rule := request_injective h.2.2.1
    have slots := h.2.2.2.2.1
    have arity : n = n' := by simpa using congrArg List.length slots
    subst n'
    have same := List.ofFn_injective slots
    have subtrees : children = children' := funext fun i => ih i (congrFun same i)
    rw [claim, rule, subtrees]

def layout : Layout Article Theorem where
  head := fun _ => "check"
  inputs := fun p => [tree p]
  encode := encode

def ask (slot child : String) (next : Atom) : Atom :=
  .expression [.symbol "let", .var slot, .expression [.symbol "check", .var child], next]

def row (premises children : List Atom) (body : Atom) : Equation :=
  ⟨"check", [.expression [.symbol "step", .var "result", .var "rule",
      .expression premises, .expression children]], body⟩

/-- Exactly three rows, independent of the submitted tree. A repeated
pattern variable checks equality with the theorem supplied at that port. -/
def program : Program where
  declarations := []
  equations :=
    [row [] [] (.var "result"),
     row [.var "a"] [.var "p"] (ask "a" "p" (.var "result")),
     row [.var "a", .var "b"] [.var "p", .var "q"]
       (ask "a" "p" (ask "b" "q" (.var "result")))]

private def rows (r : RuleRequest) : Instruction Article → List Control
  | .reject => []
  | .emit t =>
    [.evaluate [("rule", request r), ("result", encode t)] (.var "result")]
  | .unary t a p =>
    [.evaluate [("p", tree p), ("a", encode a), ("rule", request r), ("result", encode t)]
      (ask "a" "p" (.var "result"))]
  | .binary t a b p q =>
    [.evaluate [("q", tree q), ("p", tree p), ("b", encode b), ("a", encode a),
        ("rule", request r), ("result", encode t)]
      (ask "a" "p" (ask "b" "q" (.var "result")))]

private theorem rejected_rows (t r : Atom) (ps cs : List Atom) :
    clauses program "check" [.expression [.symbol "invalid", t, r, .expression ps, .expression cs]]
      = [] := by
  simp [program, row, clauses, SpaceSemantics.matchValue.matchValues,
    SpaceSemantics.matchValue, matchAtom]

private theorem accepted_rows (out : Theorem) (r : RuleRequest)
    (ps : List Theorem) (small : ps.length ≤ 2) (children : Fin ps.length → Article) :
    clauses program "check" [.expression [.symbol "step", encode out, request r,
        .expression (ps.map encode), .expression (List.ofFn fun i => tree (children i))]]
      = rows r (ports out ps ps.length children) := by
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  case cons.cons.cons => simp at small
  all_goals
    simp [ports, program, row, rows, clauses, List.ofFn_succ,
      SpaceSemantics.matchValue.matchValues, SpaceSemantics.matchValue,
      matchAtom, Subst.lookup, List.find?]

private theorem selected_rows (out : Theorem) (r : RuleRequest) (n : Nat)
    (children : Fin n → Article) :
    layout.rows program (.node out r n children) =
      rows r (instruction (.node out r n children)) := by
  simp only [Layout.rows, layout, tree, tag, instruction, prepare]
  split
  · subst n
    split
    · exact accepted_rows out r r.premises (request_arity r) children
    · exact rejected_rows _ _ _ _
  · exact rejected_rows _ _ _ _

/-- The retained data of any ill-sized submission has no matching row.
The evaluation therefore requests none of its children. -/
theorem wrong_arity_rows (out : Theorem) (r : RuleRequest) {n : Nat}
    (children : Fin n → Article) (bad : n ≠ r.premises.length) :
    layout.rows program (.node out r n children) = [] := by
  rw [selected_rows out r n children]
  simp [instruction, prepare, bad, rows]

private theorem ordinary (p : Article) :
    OrdinaryCall program (layout.head p) (layout.inputs p) :=
  ⟨rfl, rfl, rfl, List.mem_cons_self⟩

private theorem matching {env : Subst} {slot : String} {a : Theorem}
    (bound : env.lookup slot = some (encode a)) (v : Theorem) :
    SpaceSemantics.matchBinding env (.var slot) (layout.encode v) =
      if v = a then some env else none := by
  rw [SpaceSemantics.matchBinding_var, BetaInlining.matchValue_atomic _ _ _ (by simp)]
  simp [layout, matchAtom, bound, encode_injective.eq_iff]

private theorem ask_body {env : Subst} {slot name : String} {a : Theorem} {child : Article}
    {body : Atom} {next : Code Article Theorem}
    (bound : env.lookup slot = some (encode a)) (input : env.lookup name = some (tree child))
    (rest : Body layout program next env body) :
    Body layout program (requireChild child a next) env (ask slot name body) := by
  refine .pattern (.call ⟨ordinary child, rfl, .cons (.bound name _ input) (.nil _)⟩) ?_ ?_
  · intro v h
    rw [matching bound] at h
    split at h
    · contradiction
    · exact ite_eq_right ‹_›
  · intro v store h
    rw [matching bound] at h
    split at h
    · cases h
      rw [ite_eq_left ‹_›]
      exact rest
    · contradiction

/-- The rows are selected by PeTTa's ordinary pattern matcher. No assumption
about the answers of the recursive calls enters this proof. -/
theorem implements : Implements layout program checked := by
  have body (r : RuleRequest) (i : Instruction Article) :
      Selection layout program i.code (rows r i) := by
    cases i with
    | reject => exact .none
    | emit => exact .one (.bound rfl)
    | unary => exact .one (ask_body rfl rfl (.bound rfl))
    | binary => exact .one (ask_body rfl rfl (ask_body rfl rfl (.bound rfl)))
  refine ⟨ordinary, fun p => ?_⟩
  cases p with
  | node out r n children =>
    let node : Article := .node out r n children
    have same : layout.rows program node = rows r (instruction node) :=
      selected_rows out r n children
    change Selection layout program (instruction node).code (layout.rows program node)
    rw [same]
    exact body r _

theorem answers (p : Article) (w z : World) (m : Multiset Theorem) :
    ReturnsBag layout program p w m z ↔ equations.Returns .written p m ∧ w = z := by
  rw [implements.bag_iff encode_injective, checked_result]

/-- Inlining arbitrary child call sites preserves the public observation. -/
theorem answers_inline (which : Article → Article → Bool) (p : Article) (w z : World)
    (m : Multiset Theorem) :
    ReturnsBag layout program p w m z ↔
      (checked.inlineProgram which).Returns .written p m ∧ w = z := by
  rw [implements.bag_iff encode_injective, Equations.Returns, Equations.Returns,
    Equations.inline_correct]

theorem answers_fold (p : Article) (w z : World) (m : Multiset Theorem) :
    ReturnsBag layout program p w m z ↔
      ((fold p).toList : Multiset Theorem) = m ∧ w = z := by
  rw [implements.bag_iff encode_injective, Equations.Returns, (checked_finishes _ p).ends_iff]

/-- Occurrences count derivations of the original proof-directed page,
with the supplied article fixed. This is not a count over all proofs
of a sequent. -/
theorem occurrences (p : Article) (w z : World) (m : Multiset Theorem)
    (run : ReturnsBag layout program p w m z) (out : Theorem) :
    let proves := Derives (ProofInputs.page (ruleWitness noAxioms))
      (ProofInputs.page (ruleWitness noAxioms) p) out
    Finite {t // proves t} ∧ m.count out = Nat.card {t // proves t} := by
  have eq := ((answers_fold p w z m).mp run).1
  obtain ⟨finite, count⟩ := count_article p out
  refine ⟨finite, ?_⟩
  rw [← eq, count]
  cases fold p with
  | none => simp
  | some t =>
    by_cases same : t = out
    · simp [same]
    · simp [same, Ne.symm same]

/-- A sequent is attainable when there exists a supplied proof making the
finite program return exactly one theorem of that sequent. -/
def Attains (w : World) (hs : Finset CanonicalTerm) (a : CanonicalTerm) : Prop :=
  ∃ (p : Article) (out : Theorem), ReturnsBag layout program p w {out} w ∧
    out.sequent = ⟨hs,a⟩

theorem attains_iff (w : World) (hs : Finset CanonicalTerm) (a : CanonicalTerm) :
    Attains w hs a ↔ Answers .written hs a := by
  simp only [Attains, Answers, answers, and_true]

section Typed

open Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding

variable [DecidableEq AtomicTy] (S : Constants primitive)
    (C : GuardedPremises.Interpretation S.frame) {Γ : List (Srt primitive)} (names : Naming Γ)

theorem typed_theorem (w : World) (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool)
    (plain : ∀ q ∈ p :: hs, Plain S q) :
    FamilyFormation.Derives (signature primitive) S.frame C
      ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      Attains w (hs.map (names.term S)).toFinset (names.term S p) :=
  (theorem_iff S C names .written hs p plain).trans (attains_iff w _ _).symm

theorem typed_equality (w : World) (hs : List (T S.frame Γ bool)) {a : Srt primitive}
    (sort : PlainSort a) (s t : T S.frame Γ a)
    (plainS : Plain S s) (plainT : Plain S t) (plain : ∀ q ∈ hs, Plain S q) :
    FamilyFormation.Derives (signature primitive) S.frame C
      ⟨Γ, hs.map «theorem», equal s t⟩ ↔
      Attains w (hs.map (names.term S)).toFinset (names.term S (Comb (Comb (Equal a) s) t)) :=
  (equal_iff S C names .written hs sort s t plainS plainT plain).trans (attains_iff w _ _).symm

end Typed

def antisym (out left right : Theorem) (p q : Article) : Article :=
  .node out (.inference (.deductAntisym left right)) 2 (fun i => if i.val = 0 then p else q)

private theorem antisym_result (out left right : Theorem) (p q : Article)
    (ok : checkDeductAntisym left right = some out) :
    fold (antisym out left right p q) =
      if fold p = some left ∧ fold q = some right then some out else none := by
  simp [antisym, fold, RuleRequest.premises, InferenceRequest.premises, RuleRequest.check,
    InferenceRequest.check, ok, List.ofFn_succ]

/-- Even with the same stated premise twice, the second child still has to
establish it. An unauthorized citation cannot borrow the first child's success. -/
theorem second_child_matters (p : CanonicalTerm) (ok : p.IsBool) (w : World) :
    let t := Theorem.emptyResult {p} p
    let valid := leaf t (.inference (.assume p))
    let forged := leaf t (.axiom t.sequent)
    let out := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType p p rfl)
    ReturnsBag layout program (antisym out t t valid valid) w {out} w ∧
    ReturnsBag layout program (antisym out t t valid forged) w 0 w ∧
    tree (antisym out t t valid forged) ≠ tree (antisym out t t valid valid) := by
  let t := Theorem.emptyResult {p} p
  let out := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType p p rfl)
  have equal := (CanonicalTerm.mkEquality?_eq_some_iff p p _).mpr
    (CanonicalTerm.equalityOfSameType_semantics p p rfl)
  have step : checkDeductAntisym t t = some out := by
    simp [checkDeductAntisym, t, out, Theorem.emptyResult, Theorem.unionResult, equal]
  obtain ⟨good, bad⟩ := citation_matters p ok
  let valid := leaf t (.inference (.assume p))
  let forged := leaf t (.axiom t.sequent)
  have yes : fold (antisym out t t valid valid) = some out := by
    rw [antisym_result _ _ _ _ _ step]
    exact ite_eq_left ⟨good, good⟩
  have no : fold (antisym out t t valid forged) = none := by
    rw [antisym_result _ _ _ _ _ step]
    exact ite_eq_right (fun h => by cases bad.symm.trans h.2)
  refine ⟨(answers_fold _ _ _ _).mpr ⟨?_,rfl⟩, (answers_fold _ _ _ _).mpr ⟨?_,rfl⟩,?_⟩
  · rw [yes]; rfl
  · rw [no]; rfl
  · intro same
    cases no.symm.trans ((congrArg fold (tree_injective same)).trans yes)

/-- Both children can be valid in isolation and still be in the wrong
slots. Exchanging them changes neither the local rule nor its output
field, so the failure is detected by the recursive matches. -/
theorem order_matters (p q : CanonicalTerm) (hp : p.IsBool) (hq : q.IsBool)
    (ne : p ≠ q) (w : World) :
    let t := Theorem.emptyResult {p} p
    let u := Theorem.emptyResult {q} q
    let a := leaf t (.inference (.assume p))
    let b := leaf u (.inference (.assume q))
    ∃ out, ReturnsBag layout program (antisym out t u a b) w {out} w ∧
      ReturnsBag layout program (antisym out t u b a) w 0 w := by
  let t := Theorem.emptyResult {p} p
  let u := Theorem.emptyResult {q} q
  let a := leaf t (.inference (.assume p))
  let b := leaf u (.inference (.assume q))
  have same : p.ty = q.ty := Eq.trans hp (Eq.symm hq)
  let equality := CanonicalTerm.equalityOfSameType p q same
  let out := Theorem.unionResult t u
    (t.sequent.hyp.erase u.sequent.concl ∪ u.sequent.hyp.erase t.sequent.concl) equality
  have built : t.sequent.concl.mkEquality? u.sequent.concl = some equality :=
    (CanonicalTerm.mkEquality?_eq_some_iff p q _).mpr
      (CanonicalTerm.equalityOfSameType_semantics p q same)
  have step : checkDeductAntisym t u = some out := by
    simp [checkDeductAntisym, built, out]
  have distinct : u ≠ t := fun h =>
    ne (congrArg (fun x : Theorem => x.sequent.concl) h.symm)
  have first : fold a = some t := (citation_matters p hp).1
  have second : fold b = some u := (citation_matters q hq).1
  refine ⟨out, (answers_fold _ _ _ _).mpr ⟨?_,rfl⟩, (answers_fold _ _ _ _).mpr ⟨?_,rfl⟩⟩
  · rw [antisym_result _ _ _ _ _ step, ite_eq_left ⟨first, second⟩]
    rfl
  · rw [antisym_result _ _ _ _ _ step, ite_eq_right]
    · rfl
    · exact fun h => distinct (Option.some.inj (second.symm.trans h.1))

end FiniteProgram

end Mettapedia.GSLT.Compilation.AnswerSearch.HOL
