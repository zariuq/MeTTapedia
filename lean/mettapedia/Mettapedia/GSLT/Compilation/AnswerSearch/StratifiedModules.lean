module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedRuns
public import Mettapedia.GSLT.Compilation.AnswerSearch.Regions

/-!
# Joining locally stratified rule modules

Each input question has a finite list of applicable rule occurrences.
This is the representation used after matching an inference head.
There need be no finite bound on the set of questions. An extension
can import old judgments, even through negative guards. Protecting a
query requires closing its footprint under both kinds of dependency.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified

open Hosting.Premises.CallReturn (Answers)

universe u
variable {Q V : Type u} {D E : Definition Q V} {s t : Q → Prop}
    {level other : Q → Nat}

theorem Reads.within {c : Clause Q V} (h : Reads s s c) : (translate c).Within s := by
  induction h with
  | fail | give => exact True.intro
  | alt _ _ a b => exact ⟨a,b⟩
  | use allowed _ k => exact ⟨allowed,k⟩
  | absent allowed _ body =>
    refine ⟨allowed,fun b => ?_⟩
    dsimp only
    split
    · exact body
    · exact True.intro

theorem Reads.inter {p n p' n' : Q → Prop} {c : Clause Q V}
    (a : Reads p n c) (b : Reads p' n' c) :
    Reads (fun q => p q ∧ p' q) (fun q => n q ∧ n' q) c := by
  induction a with
  | fail => exact .fail
  | give => exact .give
  | alt _ _ l r => cases b with | alt x y => exact .alt (l x) (r y)
  | use h _ k => cases b with | use h' f => exact .use ⟨h,h'⟩ fun x => k x (f x)
  | absent h _ a => cases b with | absent h' g => exact .absent ⟨h,h'⟩ (a g)

/-- Exact equality, including unfinished prefixes and repeated replies. -/
theorem ClosedOn.reports (closed : ClosedOn D s) (same : ∀ i, s i → D i = E i)
    (o : Order) (q : Q) (mem : s q) :
    (compile D).runs o q = (compile E).runs o q :=
  Equations.replace_within _ _ _ s (fun i hi => (closed i hi).within)
    (by intro i hi ρ; simp only [compile,same i hi]) q mem

/-- Agreement also holds where search never completes. The implementation
outside the region may use a different local ranking. -/
theorem ClosedOn.models (closed : ClosedOn D s) (same : ∀ i, s i → D i = E i)
    (left : Ranked D level) (right : Ranked E other) (q : Q) (mem : s q) :
    model D level q = model E other q := by
  suffices all : ∀ k, ∀ i, s i → level i = k → model D level i = model E other i from
    all _ _ mem rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi li
    rw [show model D level = reduct D (model D level) from left.stable,
      show model E other = reduct E (model E other) from right.stable]
    apply reduct_congr (inside := fun j => s j ∧ level j ≤ k)
      (lower := fun j => s j ∧ level j < k) _ (fun j hj => same j hj.1)
      (fun j hj => ih _ hj.2 _ hj.1 rfl) i ⟨hi,li.le⟩
    intro j hj
    exact (closed _ hj.1).inter ((left j).weaken
      (fun _ p => le_trans p hj.2) (fun _ p => lt_of_lt_of_le p hj.2))

/-- The input and answer invariants at every port. They may express
groundness, availability of selected fields, or a more precise type. -/
structure Ports (Q V : Type u) where
  supplied : Q → Prop
  produced : Q → V → Prop

/-- A negative premise binds nothing. A positive premise can pass a
new binding to its continuation under the producer's output invariant. -/
inductive Restricted (ports : Ports Q V) (out : V → Prop) : Clause Q V → Prop where
  | fail : Restricted ports out .fail
  | give {v} : out v → Restricted ports out (.give v)
  | alt {a b} : Restricted ports out a → Restricted ports out b →
      Restricted ports out (.alt a b)
  | use {q k} : ports.supplied q →
      (∀ v, ports.produced q v → Restricted ports out (k v)) →
      Restricted ports out (.use q k)
  | absent {q a} : ports.supplied q → Restricted ports out a →
      Restricted ports out (.absent q a)

variable {ports : Ports Q V}

theorem Restricted.sound {out : V → Prop} {c : Clause Q V}
    (h : Restricted ports out c) {N : Answers Q V} {v : V}
    (proof : fires (fun q a => ports.supplied q → ports.produced q a) N c v) :
    out v := by
  induction h with
  | fail => cases proof
  | give ok => exact proof ▸ ok
  | alt _ _ a b => exact Or.elim proof a b
  | use known _ k =>
    obtain ⟨x,yes,next⟩ := proof
    exact k x (yes known) next
  | absent _ _ body => exact body proof.2

structure Block (Q V : Type u) where
  rows : Q → List (Clause Q V)

namespace Block

def join (L R : Block Q V) : Block Q V := ⟨fun q => L.rows q ++ R.rows q⟩

def definition (L : Block Q V) : Definition Q V :=
  fun q => (L.rows q).foldr Clause.alt .fail

def Safe (L : Block Q V) (ports : Ports Q V) :=
  ∀ q, ports.supplied q → ∀ c ∈ L.rows q, Restricted ports (ports.produced q) c

/-- No clause of the extension has a head in this region. A region can
be specified by a whole predicate, a constructor, or a full input. -/
def Avoids (R : Block Q V) (s : Q → Prop) :=
  ∀ q, s q → R.rows q = []

variable {L R : Block Q V}

theorem join_assoc (A B C : Block Q V) : (A.join B).join C = A.join (B.join C) := by
  simp [join,List.append_assoc]

theorem safe_join : (L.join R).Safe ports ↔ L.Safe ports ∧ R.Safe ports := by
  simp only [Safe,join,List.forall_mem_append,forall_and]

theorem avoids_join : (L.join R).Avoids s ↔ L.Avoids s ∧ R.Avoids s := by
  simp only [Avoids,join,List.append_eq_nil_iff,forall_and]

theorem Safe.result (safe : L.Safe ports) (ranked : Ranked L.definition level)
    {q : Q} {v : V} (input : ports.supplied q) (answer : model L.definition level q v) :
    ports.produced q v := by
  have invariant : reduct L.definition (model L.definition level) ≤
      fun x y => ports.supplied x → ports.produced x y := by
    apply reduct_le
    intro x y proof given
    have rows : Restricted ports (ports.produced x) (L.definition x) := by
      have each := safe x given
      unfold definition
      generalize L.rows x = rs at each ⊢
      induction rs with
      | nil => exact .fail
      | cons c cs ih =>
        exact .alt (each c (.head _)) (ih fun d hd => each d (.tail _ hd))
    exact rows.sound proof
  rw [show model L.definition level = reduct L.definition (model L.definition level)
      from ranked.stable] at answer
  exact invariant q v answer input

theorem reads_rows (p n : Q → Prop) (xs : List (Clause Q V)) :
    Reads p n (xs.foldr Clause.alt .fail) ↔ ∀ c ∈ xs, Reads p n c := by
  induction xs with
  | nil => exact ⟨by simp,fun _ => .fail⟩
  | cons c cs ih =>
    rw [List.foldr_cons,List.forall_mem_cons,← ih]
    constructor
    · intro h
      cases h with | alt a b => exact ⟨a,b⟩
    · exact fun h => .alt h.1 h.2

theorem ranked_join :
    Ranked (L.join R).definition level ↔ Ranked L.definition level ∧ Ranked R.definition level := by
  simp only [Ranked,definition,join,reads_rows,List.forall_mem_append,forall_and]

theorem closed_join :
    ClosedOn (L.join R).definition s ↔ ClosedOn L.definition s ∧ ClosedOn R.definition s := by
  simp only [ClosedOn,definition,join,reads_rows,List.forall_mem_append,forall_and]

theorem Avoids.same (disjoint : R.Avoids s) (q : Q) (inside : s q) :
    L.definition q = (L.join R).definition q := by
  simp [definition,join,disjoint q inside]

/-- Modules need not arrive with matching levels. If the library is
closed and each of its levels lies below the client's, the client can
make arbitrary positive and negative calls into the library. -/
theorem ranked_overlay [DecidablePred s]
    (library : L.Avoids (fun q => ¬s q)) (client : R.Avoids s)
    (closed : ClosedOn L.definition s) (left : Ranked L.definition level)
    (right : Ranked R.definition other)
    (ordered : ∀ i q, s i → ¬s q → level i < other q) :
    Ranked (L.join R).definition (fun q => if s q then level q else other q) := by
  intro q
  by_cases here : s q
  · rw [← client.same q here]
    apply ((closed q here).inter (left q)).weaken
    · intro i ok
      simp only [ok.1,here,↓reduceIte]
      exact ok.2
    · intro i ok
      simp only [ok.1,here,↓reduceIte]
      exact ok.2
  · have eq : (L.join R).definition q = R.definition q := by
      simp [definition,join,library q here]
    rw [eq]
    apply (right q).weaken
    · intro i ok
      by_cases inside : s i
      · simpa only [inside,here,↓reduceIte] using (ordered i q inside here).le
      · simpa only [inside,here,↓reduceIte] using ok
    · intro i ok
      by_cases inside : s i
      · simpa only [inside,here,↓reduceIte] using ordered i q inside here
      · simpa only [inside,here,↓reduceIte] using ok

theorem conservative (disjoint : R.Avoids s) (closed : ClosedOn L.definition s)
    (joined : Ranked (L.join R).definition other) (left : Ranked L.definition level)
    (q : Q) (inside : s q) :
    model L.definition level q = model (L.join R).definition other q ∧
    ∀ o, (compile L.definition).runs o q = (compile (L.join R).definition).runs o q := by
  have eq := disjoint.same (L := L)
  exact ⟨closed.models eq left joined q inside,fun o => closed.reports eq o q inside⟩

end Block

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified
