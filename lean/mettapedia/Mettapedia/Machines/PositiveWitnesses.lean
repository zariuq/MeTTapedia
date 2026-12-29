module

public import Mettapedia.Machines.ScopedFactReads
public import Mettapedia.Machines.ReadOnlyAlternatives

/-!
# Positive witnesses for recursive alternatives

A selected proof records the facts consumed on its own branch.
Calls and continuations can add local assumptions. On return only
the facts needed outside that scope are retained. Even cyclic
programs use finite witnesses for an inductive judgment.

The observable contract here is existence of a result. An absence
test and a request for the first result in a particular order have
different dependencies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PositiveWitnesses

open ReadOnlyAlternatives
open ScopedFactReads (Query read visible)

variable {F Q V O : Type*} [DecidableEq F]

/-- Queries can observe some component of a matching fact or the
reply to a subquestion with extra assumptions. -/
inductive Ask (F Q V : Type*) where
  | facts (q : Query F) (project : F → V)
  | call (q : Q) (added : Finset F)

abbrev Choice (F Q V : Type*) := Layer (Ask F Q V) V
abbrev Theory (F Q V : Type*) := Q → Choice F Q V
abbrev Relation (F Q V : Type*) := Finset F → Q → V → Prop

def Replies (R : Relation F Q V) (world : Finset F) : Ask F Q V → V → Prop
  | .facts q project, answer => ∃ f ∈ read world q, project f = answer
  | .call q added, answer => R (world ∪ added) q answer

def Closed (body : Theory F Q V) (R : Relation F Q V) :=
  ∀ world q v, (body q).Yields (Replies R world) v → R world q v

def Provable (body : Theory F Q V) (world : Finset F) (q : Q) (v : V) :=
  ∀ R, Closed body R → R world q v

/-- A witness chooses an alternative and an occurrence at each
positive read. A recursive call must produce its own witness. -/
inductive Uses (body : Theory F Q V) : Choice F Q V → V → Finset F → Prop where
  | give (v) : Uses body (.give v) v ∅
  | left {l r v xs} : Uses body l v xs → Uses body (.either l r) v xs
  | right {l r v xs} : Uses body r v xs → Uses body (.either l r) v xs
  | fact {q : Query F} {f : F} {project : F → V} {next : V → Choice F Q V} {v xs} :
      q.selects f = true → Uses body (next (project f)) v xs →
      Uses body (.ask (.facts q project) next) v (({f} \ q.added) ∪ xs)
  | call {q : Q} {added : Finset F} {answer v xs ys} {next : V → Choice F Q V} :
      Uses body (body q) answer xs → Uses body (next answer) v ys →
      Uses body (.ask (.call q added) next) v ((xs \ added) ∪ ys)

variable {body : Theory F Q V} {layer : Choice F Q V} {R : Relation F Q V}
    {x y : Finset F} {q : Q} {v : V} {xs ys : Finset F}

theorem discharge {added : Finset F} :
    (xs \ added) ∪ ys ⊆ x ↔ xs ⊆ x ∪ added ∧ ys ⊆ x := by
  constructor
  · intro all
    refine ⟨?_,fun _ h => all (Finset.mem_union.mpr (.inr h))⟩
    intro f m
    by_cases localFact : f ∈ added
    · exact Finset.mem_union.mpr (.inr localFact)
    · exact Finset.mem_union.mpr (.inl
        (all (Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨m,localFact⟩)))))
  · rintro ⟨sub,tail⟩ f m
    rcases Finset.mem_union.mp m with used | used
    · exact (Finset.mem_union.mp (sub (Finset.mem_sdiff.mp used).1)).resolve_right
        (Finset.mem_sdiff.mp used).2
    · exact tail used

theorem Uses.sound (proof : Uses body layer v xs) (rules : Closed body R) (kept : xs ⊆ x) :
    layer.Yields (Replies R x) v := by
  induction proof generalizing x with
  | give => rfl
  | left _ a => exact .inl (a kept)
  | right _ b => exact .inr (b kept)
  | @fact req f project next v xs hit _ ih =>
    obtain ⟨need,rest⟩ := discharge.mp kept
    have mem : f ∈ x ∪ req.added := need (Finset.mem_singleton_self f)
    exact ⟨project f,⟨f,visible.mpr ⟨Finset.mem_union.mp mem,hit⟩,rfl⟩,ih rest⟩
  | @call sub added answer v xs ys next _ _ before after =>
    obtain ⟨need,rest⟩ := discharge.mp kept
    exact ⟨answer,rules _ _ _ (before need),after rest⟩

def Supported (body : Theory F Q V) : Relation F Q V :=
  fun facts q v => ∃ used ⊆ facts, Uses body (body q) v used

theorem collect (found : layer.Yields (Replies (Supported body) x) v) :
    ∃ used ⊆ x, Uses body layer v used := by
  induction layer with
  | reject => cases found
  | give z =>
    change v = z at found
    subst z
    exact ⟨∅,Finset.empty_subset _,.give _⟩
  | either l r first second =>
    rcases found with h | h
    · obtain ⟨used,available,proof⟩ := first h
      exact ⟨used,available,.left proof⟩
    · obtain ⟨used,available,proof⟩ := second h
      exact ⟨used,available,.right proof⟩
  | ask req next ih =>
    obtain ⟨z,seen,tail⟩ := found
    obtain ⟨ys,available,after⟩ := ih z tail
    cases req with
    | facts req proj =>
      obtain ⟨f,matchFact,rfl⟩ := seen
      obtain ⟨present,active⟩ := visible.mp matchFact
      exact ⟨_,discharge.mpr ⟨Finset.singleton_subset_iff.mpr (Finset.mem_union.mpr present),available⟩,
        .fact active after⟩
    | call sub added =>
      obtain ⟨xs,need,before⟩ := seen
      exact ⟨_,discharge.mpr ⟨need,available⟩,.call before after⟩

theorem least :
    Provable body x q v ↔ ∃ used ⊆ x, Uses body (body q) v used := by
  constructor
  · intro proof
    exact proof (Supported body) (fun _ _ _ h => collect h)
  · rintro ⟨used,ok,evidence⟩ R rules
    exact rules _ _ _ (evidence.sound rules ok)

theorem reuse (proof : Uses body (body q) v xs) (kept : xs ⊆ y) :
    Provable body y q v :=
  least.mpr ⟨xs,kept,proof⟩

theorem monotone (before : Provable body x q v) (more : x ⊆ y) : Provable body y q v := by
  obtain ⟨_,kept,proof⟩ := least.mp before
  exact reuse proof (Finset.Subset.trans kept more)


theorem supported_closed : Closed body (Supported body) :=
  fun _ _ _ h => collect h

theorem unfolding : Provable body x q v ↔ (body q).Yields (Replies (Provable body) x) v := by
  have eq : Supported body = Provable body := by
    funext a b c
    exact propext least.symm
  rw [← eq]
  exact ⟨fun ⟨_,ok,step⟩ => step.sound supported_closed ok,collect⟩

/-- A branch can use a result without completely enumerating its
siblings. This says nothing about a branch which found no result. -/
theorem finite_reads (store : Ask F Q V → List V)
    (right : ∀ k v, v ∈ store k → Replies (Provable body) x k v)
    (found : v ∈ (ReadOnlyQuery.run store (body q).lower).answer) :
    ∃ deps ⊆ x, Uses body (body q) v deps := by
  exact least.mp (unfolding.mpr ((body q).monotone right ((Layer.mem_lower ..).mp found)))

theorem exhaustive_reads (store : Ask F Q V → List V)
    (complete : ∀ k v, v ∈ store k ↔ Replies (Provable body) x k v) :
    v ∈ (ReadOnlyQuery.run store (body q).lower).answer ↔ Provable body x q v := by
  rw [Layer.mem_lower,unfolding]
  exact ⟨(body q).monotone (fun k a => (complete k a).mp),
    (body q).monotone (fun k a => (complete k a).mpr)⟩

theorem continuation (test : V → Prop) (proof : Uses body (body q) v xs)
    (kept : xs ⊆ y) (success : test v) :
    ∃ z, Provable body y q z ∧ test z :=
  ⟨v,reuse proof kept,success⟩

/-- An empty list licenses refusal only under the coverage
hypothesis. There can be several witnesses for the same answer. -/
theorem refusal (answers : List V) (covered : ∀ z, Provable body y q z → z ∈ answers)
    (test : V → Prop) (no : ∀ z ∈ answers, ¬ test z) :
    ¬ ∃ z, Provable body y q z ∧ test z :=
  fun ⟨z,ok,yes⟩ => no z (covered z ok) yes

/-- Exact condition for replacing a first answer by a specified
witness independently of the order of the enumeration. Reordering
preserves the number of copies of every answer. -/
theorem first_iff (answers : List V) (exactly : ∀ z, z ∈ answers ↔ Provable body x q z)
    (witness : Provable body x q v) (observe : V → O) :
    (∀ choices, answers.Perm choices → choices.head?.map observe = some (observe v)) ↔
      ∀ z, Provable body x q z → observe z = observe v := by
  constructor
  · intro order z ok
    obtain ⟨front,back,eq⟩ := List.mem_iff_append.mp ((exactly z).mpr ok)
    have shift : answers.Perm (z :: (front ++ back)) := by
      rw [eq]
      exact List.perm_middle
    exact Option.some.inj (order _ shift)
  · intro uniform choices same
    have present := same.mem_iff.mp ((exactly _).mpr witness)
    cases choices with
    | nil => cases present
    | cons z rest =>
      exact congrArg some (uniform _ ((exactly _).mp (same.mem_iff.mpr List.mem_cons_self)))

theorem unit_answer (answers : List V) (exactly : ∀ z, z ∈ answers ↔ Provable body x q z)
    (proof : Uses body (body q) v xs) (kept : xs ⊆ x) :
    answers.head?.isSome = true := by
  have present := (exactly _).mpr (reuse proof kept)
  cases answers with
  | nil => cases present
  | cons => rfl

end Mettapedia.Machines.PositiveWitnesses
