module

public import Mettapedia.GSLT.Compilation.Correctness.ModalReceipts
public import Mettapedia.OSLF.NativeTypes.Decision.Reference.EvidenceLaws

/-!
# Extracting signed trees from the native decision procedure

The reference evaluator already scans frontiers, short-circuits Boolean
tests and records the first decisive horizon. Here the retained evidence
extends through every required child. A later witness may settle a pending
search. The two exhaustive polarities require closure and a child proof
for every row.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModalReceipts.Search

open Mettapedia.OSLF.NativeTypes.Decision.Reference
open Core EvidenceLaws
open IndexedOperational (logic)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

universe u v

variable {Atom : Type u} {S : GSLT.{0}} {admitted : S.Term → Prop}

/-- Only the finite future vocabulary. The recursion visits both sides
of a binary formula even when one side will suffice for the receipt. -/
def question : Formula Atom → Option (Question Atom)
  | .atom a => some (.atom a)
  | .top => some .top
  | .bottom => some (.neg .top)
  | .neg p => (question p).map .neg
  | .conj p q => (question p).bind fun a => (question q).map (.conj a)
  | .disj p q => (question p).bind fun a => (question q).map (either a)
  | .possibility p => (question p).map (.dia ())
  | .outgoingUniversal p => (question p).map every
  | .imp .. | .separating .. => none

variable (B : Backend.{0,v} S admitted) (tests : Atom → Test S admitted)
  {φ : Formula Atom} {p : Question Atom} {x : S.Term} {k : Nat} {b : Bool}

/-- The reference native type and the corresponding Hennessy–Milner
question agree before making any finiteness assumption at the source. -/
theorem native_iff (ok : question φ = some p) (x : S.Term) :
    (gsltOSLF S).satisfies (S := ()) x (nativeType tests φ B.spatial.theory).pred ↔
      (logic (fun a => (tests a).predicate)).sat p x := by
  change denotation tests φ _ x ↔ _
  induction φ generalizing p x <;> simp only [question,Option.some.injEq,Option.bind_eq_some_iff,
    Option.map_eq_some_iff,reduceCtorEq] at ok
  case atom | top => subst p; rfl
  case bottom => subst p; simp [HennessyMilner.System.sat,denotation]
  case neg _ ih =>
    obtain ⟨_,h,rfl⟩ := ok
    exact not_congr (ih h x)
  case conj _ _ l r =>
    obtain ⟨_,a,_,d,rfl⟩ := ok
    exact and_congr (l a x) (r d x)
  case disj _ _ l r =>
    obtain ⟨_,a,_,d,rfl⟩ := ok
    exact (or_congr (l a x) (r d x)).trans (either_iff ..).symm
  case possibility _ ih =>
    obtain ⟨_,h,rfl⟩ := ok
    rw [denotation]
    exact (gsltDiamond_spec ..).trans (exists_congr fun y => and_congr_right (fun _ => ih h y))
  case outgoingUniversal _ ih =>
    obtain ⟨_,h,rfl⟩ := ok
    refine Iff.trans ?_ (every_iff (fun a => (tests a).predicate) _ x).symm
    exact forall_congr' fun y => imp_congr Iff.rfl (ih h y)

/-- Each physical row records the bound at which it was observed. -/
def recording : Readings.{u,v} S Atom where
  valuation a := (tests a).predicate
  Literal a x b := ULift.{v} {k : Nat // ((tests a).run k x).answer = some b}
  valid := by
    rintro a x (_|_) ⟨k,read⟩
    · exact iff_of_false (Outcome.negative _ read) (by decide)
    · exact iff_of_true (Outcome.positive _ read) rfl
  Edge x := Σ k, {r : B.Receipt x // r ∈ B.frontier k x}
  target e := B.target _ e.2.val
  checked e := B.sound _ _ _ e.2.property

def rows (k : Nat) (x : S.Term) : List ((recording B tests).Edge x) :=
  (B.frontier k x).attach.map fun r => ⟨k,r⟩

theorem rows_cover (closed : B.closed k x) : Covers (recording B tests) (rows B tests k x) := by
  intro y step
  obtain ⟨r,hit,same⟩ := B.coverage k x closed y step
  exact ⟨⟨k,r,hit⟩,List.mem_map.mpr ⟨⟨r,hit⟩,List.mem_attach ..,rfl⟩,same⟩

section Outcomes

variable {P Q : Prop} (l : Outcome P) (r : Outcome Q)

theorem and_yes : (l.conjunction r).answer = some true ↔
    l.answer = some true ∧ r.answer = some true := by
  cases l <;> cases r <;> simp [Outcome.conjunction,Outcome.answer]

theorem and_no : (l.conjunction r).answer = some false ↔
    l.answer = some false ∨ r.answer = some false := by
  cases l <;> cases r <;> simp [Outcome.conjunction,Outcome.answer]

theorem or_yes : (l.disjunction r).answer = some true ↔
    l.answer = some true ∨ r.answer = some true := by
  cases l <;> cases r <;> simp [Outcome.disjunction,Outcome.answer]

theorem or_no : (l.disjunction r).answer = some false ↔
    l.answer = some false ∧ r.answer = some false := by
  cases l <;> cases r <;> simp [Outcome.disjunction,Outcome.answer]

theorem negated : l.negation.answer = some b ↔ l.answer = some (!b) := by
  cases l <;> cases b <;> simp [Outcome.negation,Outcome.answer]

variable {I : Type v} (pred : I → Prop) (read : ∀ i, Outcome (pred i)) (items : List I)

theorem exists_no : (Outcome.existsIn pred read items).answer = some false ↔
    ∀ i ∈ items, (read i).answer = some false := by
  induction items with
  | nil => simp [Outcome.existsIn,Outcome.answer]
  | cons i tail ih =>
    rw [Outcome.existsIn,map_answer,Outcome.lazyDisjunction_eq,or_no,ih,List.forall_mem_cons]

theorem forall_yes : (Outcome.forallIn pred read items).answer = some true ↔
    ∀ i ∈ items, (read i).answer = some true := by
  induction items with
  | nil => simp [Outcome.forallIn,Outcome.answer]
  | cons i tail ih =>
    rw [Outcome.forallIn,map_answer,Outcome.lazyConjunction_eq,and_yes,ih,List.forall_mem_cons]

end Outcomes

section Frontier

variable (P : EquationPredicate S) (k : Nat) (x : S.Term)
  (read : ∀ r : B.Receipt x, Outcome (P (B.target x r)))

theorem witness_iff :
    (possibilityOutcome B P k x read).answer = some true ↔
      ∃ r ∈ B.frontier k x, (read r).answer = some true := by
  rw [← exists_answer_true (fun r => P (B.target x r))]
  unfold possibilityOutcome
  cases Outcome.existsIn (fun r => P (B.target x r)) read (B.frontier k x) <;>
    by_cases h : B.closed k x = true <;> simp [h,Outcome.answer]

theorem counterexample_iff :
    (universalOutcome B P k x read).answer = some false ↔
      ∃ r ∈ B.frontier k x, (read r).answer = some false := by
  rw [← forall_answer_false (fun r => P (B.target x r))]
  unfold universalOutcome
  cases Outcome.forallIn (fun r => P (B.target x r)) read (B.frontier k x) <;>
    by_cases h : B.closed k x = true <;> simp [h,Outcome.answer]

theorem absence_iff :
    (possibilityOutcome B P k x read).answer = some false ↔
      B.closed k x ∧ ∀ r ∈ B.frontier k x, (read r).answer = some false := by
  rw [← exists_no (fun r => P (B.target x r))]
  unfold possibilityOutcome
  cases Outcome.existsIn (fun r => P (B.target x r)) read (B.frontier k x) <;>
    by_cases h : B.closed k x = true <;> simp [h,Outcome.answer]

theorem universal_iff :
    (universalOutcome B P k x read).answer = some true ↔
      B.closed k x ∧ ∀ r ∈ B.frontier k x, (read r).answer = some true := by
  rw [← forall_yes (fun r => P (B.target x r))]
  unfold universalOutcome
  cases Outcome.forallIn (fun r => P (B.target x r)) read (B.frontier k x) <;>
    by_cases h : B.closed k x = true <;> simp [h,Outcome.answer]

end Frontier

private theorem row_children {k : Nat}
    (lift : ∀ {y : S.Term}, (raw B tests k φ y).answer = some b →
      Nonempty (Receipt (recording B tests) p y b))
    (all : ∀ r ∈ B.frontier (k+1) x, (raw B tests k φ (B.target x r)).answer = some b) :
    ∀ e ∈ rows B tests (k+1) x, Nonempty (Receipt (recording B tests) p
      ((recording B tests).target e) b) := by
  intro e hit
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hit
  exact lift (all _ r.property)

/-- Extract a complete tree of evidence from the sign actually returned.
No completeness hypothesis on the initial state is needed here. -/
theorem of_raw (ok : question φ = some p)
    (read : (raw B tests k φ x).answer = some b) :
    Nonempty (Receipt (recording B tests) p x b) := by
  induction φ generalizing k p x b <;>
    simp only [question,Option.some.injEq,Option.bind_eq_some_iff,
      Option.map_eq_some_iff,reduceCtorEq] at ok <;>
    cases k <;> try solve | simp [raw,Outcome.answer] at read
  all_goals rw [raw] at read
  case atom.succ a k =>
    subst p
    exact ⟨.atom ⟨k+1,read⟩⟩
  case top.succ | bottom.succ =>
    subst p
    simp only [Outcome.answer,Option.some.injEq] at read
    subst b
    first | exact ⟨.top⟩ | exact ⟨.flip .top⟩
  case conj.succ l r ihl ihr k =>
    obtain ⟨_,a,_,d,rfl⟩ := ok
    rw [Outcome.lazyConjunction_eq] at read
    cases b
    · rcases (and_no ..).mp read with h|h
      · obtain ⟨t⟩ := ihl a h
        exact ⟨.left t⟩
      · obtain ⟨t⟩ := ihr d h
        exact ⟨.right t⟩
    · obtain ⟨left,right⟩ := (and_yes ..).mp read
      obtain ⟨l⟩ := ihl a left
      obtain ⟨r⟩ := ihr d right
      exact ⟨.both l r⟩
  case disj.succ l r ihl ihr k =>
    obtain ⟨_,a,_,d,rfl⟩ := ok
    rw [Outcome.lazyDisjunction_eq] at read
    cases b
    · obtain ⟨left,right⟩ := (or_no ..).mp read
      obtain ⟨l⟩ := ihl a left
      obtain ⟨r⟩ := ihr d right
      exact ⟨Receipt.neither l r⟩
    · rcases (or_yes ..).mp read with h|h
      · obtain ⟨t⟩ := ihl a h
        exact ⟨Receipt.fromLeft t⟩
      · obtain ⟨t⟩ := ihr d h
        exact ⟨Receipt.fromRight t⟩
  case neg.succ f ih k =>
    obtain ⟨_,a,rfl⟩ := ok
    obtain ⟨r⟩ := ih a ((negated _).mp read)
    exact ⟨by simpa using Receipt.flip r⟩
  case possibility.succ f ih k =>
    obtain ⟨_,a,rfl⟩ := ok
    cases b
    · obtain ⟨closed,children⟩ := (absence_iff ..).mp read
      exact ⟨.coverage _ (rows_cover B tests closed)
        (fun e hit => Classical.choice (row_children B tests (ih a) children e hit))⟩
    · obtain ⟨r,hit,yes⟩ := (witness_iff ..).mp read
      obtain ⟨child⟩ := ih a yes
      exact ⟨.witness ⟨k+1,r,hit⟩ child⟩
  case outgoingUniversal.succ f ih k =>
    obtain ⟨_,a,rfl⟩ := ok
    cases b
    · obtain ⟨r,hit,no⟩ := (counterexample_iff ..).mp read
      obtain ⟨child⟩ := ih a no
      exact ⟨Receipt.counterexample ⟨k+1,r,hit⟩ child⟩
    · obtain ⟨closed,children⟩ := (universal_iff ..).mp read
      exact ⟨Receipt.all _ (rows_cover B tests closed)
        (fun e hit => Classical.choice (row_children B tests (ih a) children e hit))⟩

/-- The selected horizon supplies the entire tree. -/
theorem of_check (ok : question φ = some p)
    (read : (check B tests φ x k).answer = some b) :
    Nonempty (Receipt (recording B tests) p x b) :=
  of_raw B tests ok (Recorded.run_stopped_at_answer B tests φ x k b
    (by rw [Recorded.run_outcome]; exact read))

/-- Once a complete finite frontier and all needed atomic decisions
are available, checking is complete even for independently submitted
evidence. The proof never compares a receipt to the producer's choice. -/
theorem check_iff (ok : question φ = some p) (inside : admitted x)
    (enough : workBound B tests φ x ≤ k) :
    (check B tests φ x k).answer = some b ↔ Nonempty (Receipt (recording B tests) p x b) := by
  refine ⟨of_check B tests ok,?_⟩
  rintro ⟨tree⟩
  obtain ⟨a,read⟩ := checked_complete B tests φ x inside k enough
  obtain ⟨generated⟩ := of_check B tests ok read
  have same := generated.sound.symm.trans tree.sound
  have eq : a = b := by cases a <;> cases b <;> simp_all
  exact eq ▸ read

#print axioms native_iff
#print axioms of_check
#print axioms check_iff

end Mettapedia.GSLT.Compilation.Correctness.ModalReceipts.Search
