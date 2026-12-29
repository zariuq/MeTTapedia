module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ProtectedRegions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.NameRenaming

/-!
# Fresh choice, relative to a retained interface

Two stores can have different issuance histories. A correspondence need
only match the live atoms and fix retained handles. At every step it can
be extended on the live part to pair *any* two available lists of the
requested arity. The old correspondence outside live support can change.

The relation on undecorated states can ignore labels at absent addresses.
A port declaration ties the ordered list to the firing that actually
introduces it. The choice of available representatives is separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep

universe uO uT uH uOcc uS uF uN

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Interface.Frames Tm Hom} {O : Type uOcc} [DecidableEq O]
  {State : Type uS} {Firing : State → Type uF} {N : Type uN}
  {P : Interface.Step X O State Firing} {M : Mentions P N}

/-- A permutation may be changed away from the live and retained
handles, even if those handles form an infinite set. -/
theorem align_issues (π : Equiv.Perm N) (live : Set N) {xs ys : List N}
    (nodup : xs.Nodup) (distinct : ys.Nodup) (arity : xs.length = ys.length)
    (new : ∀ n ∈ xs, n ∉ live) (fresh : ∀ n ∈ ys, n ∉ π '' live) :
    ∃ ρ : Equiv.Perm N, (∀ n ∈ live, ρ n = π n) ∧ xs.map ρ = ys := by
  classical
  let w (n : N) : Option N := if n ∈ π '' live then some n else none
  have first : (xs.map π).map w = xs.map (fun _ => (none : Option N)) := by
    rw [List.map_map]
    refine List.map_congr_left fun n h => ?_
    have outside : π n ∉ π '' live := fun ⟨m, hm, eq⟩ => new n h (π.injective eq ▸ hm)
    exact ite_eq_right outside
  have second : ys.map w = ys.map (fun _ => (none : Option N)) :=
    List.map_congr_left fun n h => ite_eq_right (fresh n h)
  have eq : (xs.map π).map w = ys.map w := by
    rw [first, second]
    simp only [List.map_const', arity]
  obtain ⟨τ, pairs, fixed⟩ :=
    RuleSyntax.Equivalence.NameRenaming.exists_perm_map_eq w _ _ (nodup.map π.injective) distinct eq
  refine ⟨π.trans τ, ?_, by rw [List.map_map] at pairs; exact pairs⟩
  intro n hn
  have h := fixed (π n)
  have mem : π n ∈ π '' live := ⟨n, hn, rfl⟩
  unfold w at h
  rw [ite_eq_left mem] at h
  split at h
  · exact Option.some.inj h
  · contradiction

/-- The order and meaning of declared allocation ports belong to the guest. -/
abbrev Ports (Firing : State → Type uF) (N : Type uN) :=
  {s : State} → Firing s → List N → Prop

/-- Equivariance of the underlying step. No ledger, supply or freshness
test occurs in this condition. -/
structure Renames (M : Mentions P N) (ports : Ports Firing N) where
  rel : Equiv.Perm N → State → State → Prop
  refl : ∀ s, rel (Equiv.refl N) s s
  symm : ∀ {π s t}, rel π s t → rel π.symm t s
  names : ∀ {π s t}, rel π s t → M.state t = π '' M.state s
  agree : ∀ {π ρ s t}, rel π s t → (∀ n ∈ M.state s, ρ n = π n) → rel ρ s t
  move : ∀ {π s t}, rel π s t → ∀ (f : Firing s) (a : P.Admits f) (xs : List N), ports f xs →
    ∃ (g : Firing t) (b : P.Admits g), ports g (xs.map π) ∧ P.selection g = P.selection f ∧
      M.firing g ⊆ π '' M.firing f ∧ rel π (P.result f a) (P.result g b)

/-- A supply can depend on the target store and ledger. Its only
obligation is to offer a fresh list whenever the ledger has room. -/
structure Supply (State : Type uS) (N : Type uN) where
  offers : State → Set N → List N → Prop
  enough : ∀ s L, Lᶜ.Infinite → ∀ k : ℕ, ∃ ys : List N, offers s L ys ∧
    ys.Nodup ∧ (∀ n ∈ ys, n ∉ L) ∧ ys.length = k

/-- This predicate leaves every representative available. -/
def Supply.all (State : Type uS) (N : Type uN) : Supply State N where
  offers _ L ys := ∀ n ∈ ys, n ∉ L
  enough := by
    intro _ L room k
    obtain ⟨t, disjoint, card⟩ := room.exists_subset_card_eq k
    have away : ∀ n ∈ t.toList, n ∉ L := fun n hn => disjoint (Finset.mem_toList.mp hn)
    exact ⟨t.toList, away, Finset.nodup_toList _, away, by rw [Finset.length_toList, card]⟩

def issuing (M : Mentions P N) (ports : Ports Firing N) (keep : Set N) (supply : Supply State N) :
    Discipline State Firing N :=
  fun s L f xs => WritesHeld M keep s L f xs ∧ ports f xs ∧ supply.offers s L xs

variable {ports : Ports Firing N} {keep : Set N}
  {left right : Supply State N} {σ τ : State × Set N}

abbrev issuedStep (M : Mentions P N) (ports : Ports Firing N) (keep : Set N)
    (supply : Supply State N) := withLedger P (issuing M ports keep supply)

structure Prepared (M : Mentions P N) (keep : Set N) (σ : State × Set N) : Prop where
  known : Reserved M keep σ
  room : σ.2ᶜ.Infinite

theorem prepared_result (known : Prepared M keep σ) (f : Firing σ.1 × List N)
    (ok : (issuedStep M ports keep left).Admits (s := σ) f) :
    Prepared M keep ((issuedStep M ports keep left).result f ok) := by
  refine ⟨reserved_result known.known f ⟨ok.1, ok.2.1⟩, ?_⟩
  change (σ.2 ∪ {n | n ∈ f.2})ᶜ.Infinite
  simpa only [Set.sdiff_eq, Set.compl_union] using known.room.sdiff f.2.finite_toSet

namespace Renames

variable (A : Renames M ports)

def Same (keep : Set N) (s t : State) : Prop :=
  ∃ π : Equiv.Perm N, A.rel π s t ∧ ∀ n ∈ keep, π n = n

theorem same_symm {s t : State} (h : A.Same keep s t) : A.Same keep t s := by
  obtain ⟨π, h, fix⟩ := h
  exact ⟨π.symm, A.symm h, fun n hn => π.symm_apply_eq.mpr (fix n hn).symm⟩

/-- Replay a particular firing with the specified tuple on the other side. -/
theorem same_up_to_names {π : Equiv.Perm N} (rel : A.rel π σ.1 τ.1)
    (fixed : ∀ n ∈ keep, π n = n) (known : Reserved M keep σ) (known' : Reserved M keep τ)
    (f : Firing σ.1 × List N) (a : (issuedStep M ports keep left).Admits (s := σ) f)
    (ys : List N) (offer : right.offers τ.1 τ.2 ys) (distinct : ys.Nodup)
    (fresh : ∀ n ∈ ys, n ∉ τ.2) (arity : ys.length = f.2.length) :
    ∃ (ρ : Equiv.Perm N) (g : Firing τ.1)
      (b : (issuedStep M ports keep right).Admits (s := τ) (g, ys)),
      (∀ n ∈ M.state σ.1 ∪ keep, ρ n = π n) ∧ f.2.map ρ = ys ∧
      P.selection g = P.selection f.1 ∧
      A.rel ρ ((issuedStep M ports keep left).result f a).1
        ((issuedStep M ports keep right).result (g, ys) b).1 := by
  have old : π '' (M.state σ.1 ∪ keep) ⊆ τ.2 := by
    rintro _ ⟨n, (h | h), rfl⟩
    · exact known' (Or.inl ((A.names rel).symm ▸ Set.mem_image_of_mem π h))
    · rw [fixed n h]
      exact known' (Or.inr h)
  obtain ⟨ρ, agree, aligned⟩ := align_issues π (M.state σ.1 ∪ keep) a.2.1.1 distinct arity.symm
    (fun n hn h => a.2.1.2.1 n hn (known h)) (fun n hn h => fresh n hn (old h))
  have related := A.agree rel (fun n h => agree n (Or.inl h))
  obtain ⟨g, b, declared, selection, writes, results⟩ := A.move related f.1 a.1 f.2 a.2.2.1
  rw [aligned] at declared
  have held : WritesHeld M keep τ.1 τ.2 g ys := by
    refine ⟨distinct, fresh, ?_⟩
    rintro n hn
    obtain ⟨x, written, rfl⟩ := writes hn
    rcases a.2.1.2.2 written with (fromState | kept) | issued
    · exact Or.inl (Or.inl ((A.names related).symm ▸ Set.mem_image_of_mem ρ fromState))
    · rw [agree x (Or.inr kept), fixed x kept]
      exact Or.inl (Or.inr kept)
    · exact Or.inr (show ρ x ∈ ys by rw [← aligned]; exact List.mem_map_of_mem issued)
  exact ⟨ρ, g, ⟨b, held, declared, offer⟩, agree, aligned, selection, results⟩


/-- A history comparison need only hold at the start. Replay chooses an
offered tuple independently at each reached state. -/
theorem step (related : A.Same keep σ.1 τ.1)
    (start : Prepared M keep σ) (target : Prepared M keep τ)
    (f : Firing σ.1 × List N) (a : (issuedStep M ports keep left).Admits (s := σ) f)
    (right : Supply State N) :
    ∃ (g : Firing τ.1 × List N) (b : (issuedStep M ports keep right).Admits (s := τ) g),
      P.selection g.1 = P.selection f.1 ∧ g.2.length = f.2.length ∧
      A.Same keep ((issuedStep M ports keep left).result f a).1
        ((issuedStep M ports keep right).result g b).1 := by
  obtain ⟨π, rel, fixed⟩ := related
  obtain ⟨ys, offer, distinct, fresh, arity⟩ := right.enough τ.1 τ.2 target.room f.2.length
  obtain ⟨ρ, g, b, agree, _, selection, results⟩ :=
    A.same_up_to_names rel fixed start.known target.known f a ys offer distinct fresh arity
  exact ⟨(g, ys), b, selection, arity, ρ, results,
    fun n hn => (agree n (Or.inr hn)).trans (fixed n hn)⟩

/-- The order of occurrence selections and the number of new handles
issued in each firing. -/
def choices (r : (issuedStep M ports keep left).Run σ) : List (Selection O × ℕ) :=
  r.word.map fun x => (P.selection x.2.1, x.2.2.length)

theorem replay (right : Supply State N) (r : (issuedStep M ports keep left).Run σ)
    (related : A.Same keep σ.1 τ.1) (start : Prepared M keep σ) (target : Prepared M keep τ) :
    ∃ q : (issuedStep M ports keep right).Run τ,
      choices q = choices r ∧ A.Same keep r.last.1 q.last.1 := by
  induction r generalizing τ with
  | nil => exact ⟨.nil _, rfl, related⟩
  | cons f a r ih =>
    obtain ⟨g, b, selected, arity, next⟩ := A.step related start target f a right
    obtain ⟨q, labels, last⟩ :=
      ih next (prepared_result start f a) (prepared_result target g b)
    refine ⟨.cons g b q, ?_, last⟩
    exact congrArg₂ List.cons (Prod.ext selected arity) labels

theorem prepared_last (r : (issuedStep M ports keep left).Run σ)
    (start : Prepared M keep σ) : Prepared M keep r.last := by
  induction r with
  | nil => exact start
  | cons f a _ ih => exact ih (prepared_result start f a)

def Terminal (M : Mentions P N) (ports : Ports Firing N) (keep : Set N)
    (supply : Supply State N) (σ : State × Set N) : Prop :=
  ∀ f, ¬ (issuedStep M ports keep supply).Admits (s := σ) f

theorem terminal_iff (related : A.Same keep σ.1 τ.1)
    (start : Prepared M keep σ) (target : Prepared M keep τ) :
    Terminal M ports keep left σ ↔ Terminal M ports keep right τ := by
  constructor
  · intro terminal g b
    obtain ⟨f, a, _⟩ := A.step (A.same_symm related) target start g b left
    exact terminal f a
  · intro terminal f a
    obtain ⟨g, b, _⟩ := A.step related start target f a right
    exact terminal g b

/-- All terminal outcomes correspond, including after dropping any
ledger entries other than the live and retained names. -/
theorem outcomes (right : Supply State N) (r : (issuedStep M ports keep left).Run σ)
    (related : A.Same keep σ.1 τ.1) (start : Prepared M keep σ) (target : Prepared M keep τ)
    (done : Terminal M ports keep left r.last) :
    ∃ q : (issuedStep M ports keep right).Run τ, choices q = choices r ∧
      A.Same keep r.last.1 q.last.1 ∧ Terminal M ports keep right q.last := by
  obtain ⟨q, labels, last⟩ := A.replay right r related start target
  exact ⟨q, labels, last,
    (A.terminal_iff last (prepared_last r start) (prepared_last q target)).mp done⟩

theorem forget_dead (r : (issuedStep M ports keep left).Run σ)
    (start : Prepared M keep σ) (L : Set N) (enough : M.state σ.1 ∪ keep ⊆ L)
    (smaller : L ⊆ σ.2) :
    ∃ q : (issuedStep M ports keep left).Run (σ.1, L),
      choices q = choices r ∧ A.Same keep r.last.1 q.last.1 :=
  A.replay left r ⟨Equiv.refl _, A.refl _, fun _ _ => rfl⟩ start
    ⟨enough, start.room.mono (Set.compl_subset_compl.mpr smaller)⟩

end Renames

#print axioms align_issues
#print axioms Renames.same_up_to_names
#print axioms Renames.replay
#print axioms Renames.outcomes
#print axioms Renames.forget_dead

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
