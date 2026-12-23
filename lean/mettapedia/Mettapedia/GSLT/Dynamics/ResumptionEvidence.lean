module

public import Mettapedia.GSLT.Dynamics.WeightedResumption

/-!
# Evidence for an adaptive request program

A reply has the type specified by its own request. The program and its
record determine the final answer independently of any handler. A handler
can change whether the record is available. It cannot change which answer
the same record justifies. A new search may issue other requests.

The list interpretation below retains every reported occurrence before
projecting to the existing weighted handler. This identifies the
information needed to carry a single successful execution, as distinct
from preserving the entire collection of available alternatives.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w w' z
variable {Q : Type u} {R : Q → Type v} {A : Type w} {B : Type w'} {V : Type z}

abbrev Transcript (R : Q → Type v) := List (Sigma R)

/-- An ordered record that follows exactly the continuation chosen by each
reply. The empty record can finish only at a return. -/
inductive Records : Computation Q R A → Transcript R → A → Prop
  | done (a : A) : Records (pure a) [] a
  | ask {q : Q} {k : R q → Computation Q R A} {a : A} {xs : Transcript R}
      (r : R q) : Records (k r) xs a → Records (perform q k) (⟨q,r⟩ :: xs) a

def Available (allow : ∀ q, R q → Prop) (xs : Transcript R) : Prop :=
  ∀ e ∈ xs, allow e.1 e.2

def Authorized (allow : ∀ q, R q → Prop) (p : Computation Q R A)
    (xs : Transcript R) (a : A) : Prop :=
  Records p xs a ∧ Available allow xs

theorem records_pure (a b : A) (xs : Transcript R) :
    Records (pure a) xs b ↔ xs = [] ∧ a = b := by
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done _

theorem records_perform (q : Q) (k : R q → Computation Q R A) (xs : Transcript R) (a : A) :
    Records (perform q k) xs a ↔
      ∃ (r : R q) (ys : Transcript R), xs = ⟨q,r⟩ :: ys ∧ Records (k r) ys a := by
  constructor
  · intro run; cases run with
    | ask r tail => exact ⟨r,_,rfl,tail⟩
  · rintro ⟨r,ys,rfl,h⟩; exact .ask r h

theorem Records.determined {p : Computation Q R A} {xs : Transcript R} {a b : A}
    (first : Records p xs a) (second : Records p xs b) : a = b := by
  induction first with
  | done => exact ((records_pure ..).mp second).2
  | @ask q k a xs r tail ih =>
    obtain ⟨t,us,e,h⟩ := (records_perform ..).mp second
    simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ih h

/-- Only responses on this record matter for carrying its result. -/
theorem carry_iff {p : Computation Q R A} {xs : Transcript R} {a b : A}
    {old live : ∀ q, R q → Prop} (saved : Authorized old p xs a) :
    Authorized live p xs b ↔ a = b ∧ Available live xs := by
  constructor
  · intro h; exact ⟨saved.1.determined h.1,h.2⟩
  · rintro ⟨rfl,h⟩; exact ⟨saved.1,h⟩

theorem Records.thenDo {p : Computation Q R A} {k : A → Computation Q R B}
    {xs ys : Transcript R} {a : A} {b : B}
    (first : Records p xs a) (rest : Records (k a) ys b) :
    Records (bind p k) (xs ++ ys) b := by
  induction first with
  | done => exact rest
  | ask r _ ih => exact .ask r (ih rest)

theorem records_bind (p : Computation Q R A) (k : A → Computation Q R B)
    (xs : Transcript R) (b : B) :
    Records (bind p k) xs b ↔
      ∃ a us vs, Records p us a ∧ Records (k a) vs b ∧ xs = us ++ vs := by
  constructor
  · induction p generalizing xs with
    | mk shape next ih =>
      cases shape with
      | inl a =>
        have empty : next = PEmpty.elim := by funext r; exact r.elim
        subst next
        intro h
        exact ⟨a,[],xs,.done _,h,rfl⟩
      | inr q =>
        change Records (perform q (fun r => bind (next r) k)) xs b → _
        intro h
        obtain ⟨r,ts,rfl,tail⟩ := (records_perform ..).mp h
        obtain ⟨a,us,vs,head,last,rfl⟩ := ih r ts tail
        exact ⟨a,_,vs,.ask r head,last,rfl⟩
  · rintro ⟨a,us,vs,h,g,rfl⟩; exact h.thenDo g

theorem available_cons (allow : ∀ q, R q → Prop) {q : Q} (r : R q) (xs : Transcript R) :
    Available allow (⟨q,r⟩ :: xs) ↔ allow q r ∧ Available allow xs := by
  simp [Available]

theorem available_append (allow : ∀ q, R q → Prop) (xs ys : Transcript R) :
    Available allow (xs ++ ys) ↔ Available allow xs ∧ Available allow ys := by
  simp [Available, or_imp, forall_and]

theorem authorized_bind (allow : ∀ q, R q → Prop)
    (p : Computation Q R A) (k : A → Computation Q R B)
    (xs : Transcript R) (b : B) :
    Authorized allow (bind p k) xs b ↔
      ∃ a us vs, Authorized allow p us a ∧ Authorized allow (k a) vs b ∧ xs = us ++ vs := by
  constructor
  · rintro ⟨h,admit⟩
    obtain ⟨a,us,vs,f,g,rfl⟩ := (records_bind ..).mp h
    obtain ⟨l,r⟩ := (available_append ..).mp admit
    exact ⟨a,us,vs,⟨f,l⟩,⟨g,r⟩,rfl⟩
  · rintro ⟨a,us,vs,⟨f,l⟩,⟨g,r⟩,rfl⟩
    exact ⟨f.thenDo g,(available_append ..).mpr ⟨l,r⟩⟩


/-- Instrument the program inside the same request language. There is no
additional request for recording. -/
def recorded (p : Computation Q R A) : Computation Q R (Transcript R × A) :=
  fold (fun a => pure ([],a)) (fun q follow =>
    perform q fun r => bind (follow r) fun x => pure (⟨q,r⟩ :: x.1,x.2)) p

theorem forget_record (p : Computation Q R A) :
    bind (recorded p) (fun y => pure y.2) = p := by
  induction p with
  | mk shape next ih =>
    cases shape with
    | inl a =>
      have empty : next = PEmpty.elim := by funext r; exact r.elim
      subst next
      rfl
    | inr q =>
      change perform q (fun r => bind (bind (recorded (next r))
        (fun pair => pure (⟨q,r⟩ :: pair.1,pair.2))) (fun y => pure y.2)) = perform q next
      congr 1
      funext r
      rw [bind_assoc]
      exact ih r

open WeightedResumption

abbrev Offers (R : Q → Type v) (V : Type z) := ∀ q, Contributions (R q) V

section Weighted

variable [Monoid V] (give : Offers R V)

def journal (p : Computation Q R A) := interpret give (recorded p)

/-- Forgetting the record commutes with the weighted evaluator, including
the order, repeats, and coefficients of the output list. -/
theorem erasure (p : Computation Q R A) :
    (journal give p).map (fun row => (row.1.2,row.2)) = interpret give p := by
  have h := interpret_map give (recorded p) Prod.snd
  rw [forget_record] at h
  exact h.symm

def Account : Transcript R → V → Prop
  | [],d => d = 1
  | ⟨q,r⟩ :: xs,d => ∃ a b, (r,a) ∈ give q ∧ Account xs b ∧ d = a * b

theorem account_append (xs ys : Transcript R) (d : V) :
    Account give (xs ++ ys) d ↔
      ∃ a b, Account give xs a ∧ Account give ys b ∧ d = a * b := by
  induction xs generalizing d with
  | nil => simp [Account]
  | cons e xs ih =>
    obtain ⟨q,r⟩ := e
    simp only [List.cons_append,Account]
    constructor
    · rintro ⟨a,b,rq,rest,rfl⟩
      obtain ⟨u,v,x,y,rfl⟩ := (ih b).mp rest
      exact ⟨a*u,v,⟨a,u,rq,x,rfl⟩,y,(mul_assoc ..).symm⟩
    · rintro ⟨_,v,⟨a,u,rq,x,rfl⟩,y,rfl⟩
      exact ⟨a,u*v,rq,(ih _).mpr ⟨u,v,x,y,rfl⟩,mul_assoc ..⟩

theorem journal_perform (q : Q) (next : R q → Computation Q R A) :
    journal give (perform q next) =
    (give q).flatMap (fun x => (journal give (next x.1)).map fun y =>
      ((⟨q,x.1⟩ :: y.1.1,y.1.2), x.2 * y.2)) := by
  change sequence (give q) (fun r =>
    interpret give (bind (recorded (next r)) (fun pair => pure (⟨q,r⟩ :: pair.1,pair.2)))) = _
  simp only [WeightedResumption.sequence,interpret_map,List.map_map,Function.comp_def,journal]

theorem journal_iff (p : Computation Q R A) (xs : Transcript R) (a : A) (d : V) :
    ((xs,a),d) ∈ journal give p ↔ Records p xs a ∧ Account give xs d := by
  induction p generalizing xs d with
  | mk shape next ih =>
    cases shape with
    | inl b =>
      have empty : next = PEmpty.elim := by funext r; exact r.elim
      subst next
      change ((xs,a),d) ∈ [(([],b), (1 : V))] ↔ Records (pure b) xs a ∧ _
      rw [records_pure]
      simp only [List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl,rfl⟩,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl⟩
      · rintro ⟨⟨rfl,rfl⟩,h⟩; exact ⟨⟨rfl,rfl⟩,h⟩
    | inr q =>
      change ((xs,a),d) ∈ journal give (perform q next) ↔ Records (perform q next) xs a ∧ _
      rw [journal_perform give q next,records_perform q next,List.mem_flatMap]
      constructor
      · rintro ⟨⟨r,u⟩,hr,hm⟩
        obtain ⟨⟨⟨ts,b⟩,v⟩,h,e⟩ := List.mem_map.mp hm
        change ((⟨q,r⟩ :: ts,b),u*v) = ((xs,a),d) at e
        cases e
        obtain ⟨run,cost⟩ := (ih r ts v).mp h
        exact ⟨⟨r,ts,rfl,run⟩,u,v,hr,cost,rfl⟩
      · rintro ⟨⟨r,ts,rfl,run⟩,u,v,hr,cost,rfl⟩
        exact ⟨(r,u),hr,List.mem_map.mpr ⟨((ts,a),v),(ih r ts v).mpr ⟨run,cost⟩,rfl⟩⟩

theorem journal_bind (p : Computation Q R A) (k : A → Computation Q R B)
    (xs : Transcript R) (b : B) (d : V) :
    ((xs,b),d) ∈ journal give (bind p k) ↔
      ∃ a us vs u v, ((us,a),u) ∈ journal give p ∧ ((vs,b),v) ∈ journal give (k a) ∧
        xs = us ++ vs ∧ d = u * v := by
  simp only [journal_iff, records_bind]
  constructor
  · rintro ⟨⟨a,us,vs,h,g,rfl⟩,acc⟩
    obtain ⟨u,v,l,r,rfl⟩ := (account_append ..).mp acc
    exact ⟨a,us,vs,u,v,⟨h,l⟩,⟨g,r⟩,rfl,rfl⟩
  · rintro ⟨a,us,vs,u,v,⟨h,l⟩,⟨g,r⟩,rfl,rfl⟩
    exact ⟨⟨a,us,vs,h,g,rfl⟩,(account_append ..).mpr ⟨u,v,l,r,rfl⟩⟩

end Weighted


variable [Monoid V]

/-- An annotation on each actual answer, including its request. Products
are in chronological order. Priority may also be read separately. -/
def score (price : ∀ q, R q → V) (xs : Transcript R) : V :=
  (xs.map (fun x => price x.1 x.2)).prod

theorem score_append (price : ∀ q, R q → V) (xs ys : Transcript R) :
    score price (xs ++ ys) = score price xs * score price ys := by
  simp [score]

theorem price_local {old live : ∀ q, R q → V} (xs : Transcript R)
    (same : ∀ e ∈ xs, old e.1 e.2 = live e.1 e.2) : score old xs = score live xs :=
  congrArg List.prod (List.map_congr_left same)

/-- Finite providers are exact at an answer observation if they supply
the authorized replies with the declared price. Repeats are allowed. -/
theorem account_iff (allow : ∀ q, R q → Prop) (price : ∀ q, R q → V) (give : Offers R V)
    (exact : ∀ q r d, (r,d) ∈ give q ↔ allow q r ∧ d = price q r)
    (xs : Transcript R) (d : V) :
    Account give xs d ↔ Available allow xs ∧ d = score price xs := by
  induction xs generalizing d with
  | nil => simp [Account,Available,score]
  | cons e xs ih =>
    obtain ⟨q,r⟩ := e
    rw [Account, available_cons]
    simp only [exact,ih]
    constructor
    · rintro ⟨u,v,⟨h,rfl⟩,⟨g,rfl⟩,rfl⟩
      exact ⟨⟨h,g⟩, by simp [score]⟩
    · rintro ⟨⟨h,g⟩,rfl⟩
      exact ⟨_,_,⟨h,rfl⟩,⟨g,rfl⟩,by simp [score]⟩

theorem finite_exact (allow : ∀ q, R q → Prop) (price : ∀ q, R q → V) (give : Offers R V)
    (exact : ∀ q r d, (r,d) ∈ give q ↔ allow q r ∧ d = price q r)
    (p : Computation Q R A) (xs : Transcript R) (a : A) (d : V) :
    ((xs,a),d) ∈ journal give p ↔ Authorized allow p xs a ∧ d = score price xs := by
  rw [journal_iff,account_iff allow price give exact]
  simp only [Authorized, and_assoc]

end Mettapedia.GSLT.Dynamics.ResumptionAlgebra
