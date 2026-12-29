module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Resolution

/-!
# Exact occurrence counts with nondeterministic first success

Both directions hold with the same occurrence addresses. A completed
answer has a resolution, and a resolution is realizable by a completed
search. The latter direction prevents a family with gratuitously
missing or additional proofs from justifying a compilation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v
variable {Q : Type u} {V : Type v} {D : Definition Q V} {o : Order}

namespace Resolution

private theorem empty_iff (p : Search V) : Search.ends p 0 ↔ p (.done []) := by
  constructor
  · rintro ⟨xs,h,e⟩
    obtain rfl : xs = [] := by simpa using e
    exact h
  · exact fun h => ⟨[],h,rfl⟩

/-- Reading a resolution gives a completed computation of exactly
its proofs. We choose a left-first order at unconstrained alternatives.
The first-answer witnesses include their own scheduling decisions. -/
theorem realizes {c : Clause Q V} {A : Family V} (h : Resolution D o c A) :
    ∃ xs, c.read o (Reported (D.step o)) (.done xs) ∧ Lists A xs := by
  induction h with
  | fail => exact ⟨[],Or.inr rfl,Family.none⟩
  | give x => exact ⟨[x],Or.inr rfl,Family.one x⟩
  | alt _ _ left right =>
    obtain ⟨xs,a,t⟩ := left
    obtain ⟨ys,b,u⟩ := right
    exact ⟨_,Or.inl ⟨xs,ys,a,b,rfl⟩,(Family.joined t u).1⟩
  | @use q k A B _ _ child next =>
    obtain ⟨xs,h,proofs⟩ := child
    obtain ⟨ys,exec,ts⟩ := Family.follow (B := B) proofs
      (fun x => (k x).read o (Reported (D.step o))) next
    have answer : Reported (D.step o) q (.done xs) := by
      rwa [Definition.unfold_at D o q]
    exact ⟨ys,Search.bind_done.mpr ⟨_,Or.inr answer,exec⟩,ts⟩
  | absent empty _ later =>
    obtain ⟨xs,g,ts⟩ := later
    exact ⟨xs,Or.inl ⟨Or.inr ((empty_iff _).mp empty),g⟩,ts⟩
  | present nonempty ne =>
    obtain ⟨(_|⟨x,xs⟩),h,rfl⟩ := nonempty
    · exact (ne rfl).elim
    · exact ⟨[],Or.inr (Or.inl ⟨x,xs,Or.inr h,rfl⟩),Family.none⟩
  | noWinner empty =>
    exact ⟨[],Search.bind_done.mpr
      ⟨[],(Search.once_empty _).mpr (Or.inr ((empty_iff _).mp empty)),rfl⟩,Family.none⟩
  | @winner q k x A first _ later =>
    obtain ⟨xs,g,ts⟩ := later
    obtain ⟨r,h,e⟩ := first
    exact ⟨xs,Search.bind_done.mpr ⟨[x],⟨_,Or.inr h,e⟩,xs,[],g,rfl,by simp⟩,ts⟩
  | collect done _ later =>
    obtain ⟨xs,g,ts⟩ := later
    obtain ⟨vs,h,rfl⟩ := done
    exact ⟨xs,Or.inl ⟨vs,Or.inr h,g⟩,ts⟩

private theorem resolveClause {ρ : Replies Q V} (le : ρ ≤ Reported (D.step o))
    (children : ∀ q vs, ρ q (.done vs) → ∃ A, Resolution D o (D q) A ∧ Lists A vs)
    (c : Clause Q V) {xs} (run : c.read o ρ (.done xs)) :
    ∃ A, Resolution D o c A ∧ Lists A xs := by
  have observed : ∀ q, Search.start (ρ q) ≤ Reported (D.step o) q := by
    rintro q _ (rfl | h)
    · exact .stop q
    · exact le q _ h
  induction c generalizing xs with
  | fail =>
    obtain rfl : xs = [] := Report.done.inj (run.resolve_left (by simp))
    exact ⟨_,.fail,Family.none⟩
  | give x =>
    obtain rfl : xs = [x] := Report.done.inj (run.resolve_left (by simp))
    exact ⟨_,.give x,Family.one x⟩
  | alt a b left right =>
    rcases run with ⟨_,_,l,r,rfl⟩ | ⟨_,_,_,r,l,rfl⟩
    · obtain ⟨_,g,s⟩ := left l
      obtain ⟨_,h,t⟩ := right r
      exact ⟨_,.alt g h,(Family.joined s t).1⟩
    · obtain ⟨_,g,s⟩ := left l
      obtain ⟨_,h,t⟩ := right r
      exact ⟨_,.alt g h,(Family.joined s t).2⟩
  | use q k each =>
    obtain ⟨ys,called,rest⟩ := Search.bind_done.mp run
    obtain ⟨A,h,t⟩ := children q ys (called.resolve_left (by simp))
    obtain ⟨B,hB,g⟩ := Family.separate t (fun x => (k x).read o ρ)
      (fun x => Resolution D o (k x)) (fun x _ e => each x e) rest
    exact ⟨_,.use (B := B) h hB,g⟩
  | absent q k more =>
    rcases run with ⟨h,next⟩ | ⟨v,vs,h,e⟩ | ⟨_,e⟩
    · obtain ⟨_,g,t⟩ := more next
      exact ⟨_,.absent ⟨[],observed _ _ h,rfl⟩ g,t⟩
    · cases e
      exact ⟨_,.present ⟨v::vs,observed _ _ h,rfl⟩ (by simp),Family.none⟩
    · cases e
  | one q k more =>
    obtain ⟨ys,⟨r,h,e⟩,next⟩ := Search.bind_done.mp run
    rcases Search.first_ending r e.symm with ⟨rfl,rfl⟩ | ⟨x,rfl,_⟩
    · obtain rfl : xs = [] := Report.done.inj next
      exact ⟨_,.noWinner ⟨[],observed _ _ h,rfl⟩,Family.none⟩
    · obtain ⟨out,tail,continued,last,rfl⟩ := next
      obtain rfl : tail = [] := Report.done.inj last
      obtain ⟨_,g,t⟩ := more x continued
      rw [List.append_nil]
      exact ⟨_,.winner ⟨_,observed _ _ h,e⟩ g,t⟩
  | collect q k more =>
    rcases run with ⟨vs,h,next⟩ | ⟨_,e⟩
    · obtain ⟨_,g,t⟩ := more vs next
      exact ⟨_,.collect ⟨vs,observed _ _ h,rfl⟩ g,t⟩
    · cases e

theorem resolve {q : Q} {xs : List V} (run : Reported (D.step o) q (.done xs)) :
    ∃ A, Resolution D o (D q) A ∧ Lists A xs := by
  let Good : Replies Q V := fun x r => Reported (D.step o) x r ∧
    ∀ ys, r = .done ys → ∃ A, Resolution D o (D x) A ∧ Lists A ys
  have all : Reported (D.step o) ≤ Good := by
    refine Reported.least (fun x => ⟨.stop x,fun _ e => by cases e⟩) ?_
    intro ρ children x r step
    have le : ρ ≤ Reported (D.step o) := fun p s h => (children p _ h).1
    refine ⟨.step le step,?_⟩
    rintro ys rfl
    exact resolveClause le (fun p vs h => (children p _ h).2 vs rfl) _ step
  exact (all _ _ run).2 _ rfl

/-- A proof family is finite because its producer returns. -/
theorem finite [DecidableEq V] {q : Q} {A : Family V} (h : Resolution D o (D q) A) (v : V) :
    Finite {t // A v t} := by
  obtain ⟨_,_,listed⟩ := h.realizes
  exact (listed.fibre v).1

end Resolution

/-- Every possible answer bag and only such a bag is obtained by
counting all proofs after the local observations have been fixed.
The theorem includes duplicate replies, negative recursion, nested
collections and repeated first-answer requests. -/
theorem possible_counts [DecidableEq V] (D : Definition Q V) (o : Order) (q : Q) (b : Multiset V) :
    (compile D).Returns o q b ↔
      ∃ A, Resolution D o (D q) A ∧ ∀ v, Finite {t // A v t} ∧
        b.count v = Nat.card {t // A v t} ∧ (v ∈ b ↔ ∃ t, A v t) := by
  rw [compile_iff]
  constructor
  · rintro ⟨xs,h,rfl⟩
    obtain ⟨A,ok,listed⟩ := Resolution.resolve h
    refine ⟨A,ok,?_⟩
    intro v
    exact ⟨(listed.fibre v).1,by rw [Multiset.coe_count];exact (listed.fibre v).2,
      by rw [Multiset.mem_coe];exact listed.support v⟩
  · rintro ⟨A,ok,h⟩
    obtain ⟨xs,done,listed⟩ := ok.realizes
    refine ⟨xs,?_,?_⟩
    · rwa [Definition.unfold_at D o q]
    · apply Multiset.ext.mpr
      intro v
      rw [Multiset.coe_count,(listed.fibre v).2,(h v).2.1]

end Mettapedia.GSLT.Compilation.AnswerSearch
