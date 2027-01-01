module

public import Mettapedia.GSLT.Coordination.ReplySlot
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Card

/-!
# When an old reply looks current

A worker may outlive several edits. A reader checks a view of the
revision, for example the text itself or a small counter. The observation
that needs protection can be different. A computation may depend only on
the text while permission to act can depend on the exact revision.

The parameter `d` is a bound on intervening edits while a reply is
eligible. The owner enforces this bound independently of the view, for
example by retiring jobs at a barrier. A wrapping counter cannot establish
the bound by itself. The unbounded revision in the journal lets us state
the safety question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.ReplySlot.Views

variable {A T O : Type*}

def allowed (tag : ℕ → T) (d : ℕ) (e : Entry A) : Prop :=
  e.committedAt - e.readAt ≤ d ∧ tag e.readAt = tag e.committedAt

/-- Retain the single right across edits. Change only the condition on a
new publication. Both tests take effect at the same instant. -/
def Move (tag : ℕ → T) (d : ℕ) (s t : Room A) : Prop :=
  Step ⟨false,false⟩ s t ∧
  ∀ e, t.journal = e :: s.journal → allowed tag d e

abbrev Path (tag : ℕ → T) (d : ℕ) := Relation.ReflTransGen (@Move A T tag d)

variable {tag : ℕ → T} {d k : ℕ} {s t : Room A}

theorem forget (path : Path tag d s t) : Run ⟨false,false⟩ s t :=
  Relation.ReflTransGen.mono (r := @Move A T tag d) (fun _ _ h => h.1) s t path

theorem once {jobs : Multiset A} (path : Path tag d (begin jobs k) t) :
    t.journal.length ≤ 1 :=
  single rfl (forget path)

theorem edited (n k : ℕ) (w : Multiset A) (r : Multiset (A × ℕ)) :
    Move tag d ⟨n,k+1,true,w,r,[]⟩ ⟨n+1,k,true,w,r,[]⟩ :=
  ⟨.revise,by simp⟩

theorem advance (n i j : ℕ) (w : Multiset A) (r : Multiset (A × ℕ)) :
    Path tag d ⟨n,i+j,true,w,r,[]⟩ ⟨n+i,j,true,w,r,[]⟩ := by
  induction i generalizing j with
  | zero => rw [Nat.zero_add, Nat.add_zero]
  | succ i ih =>
    rw [Nat.succ_add, Nat.add_succ]
    exact (ih (j+1)).tail (edited _ _ _ _)

/-- Every pair of compatible revisions really occurs. Start one worker
at the first revision, perform the remaining edits up to the second,
then accept its reply. -/
theorem witness (a : A) (m n : ℕ) (mn : m ≤ n) (nk : n ≤ k)
    (delay : n-m ≤ d) (same : tag m = tag n) :
    Path tag d (begin {a} k)
      ⟨n,k-n,false,0,0,[⟨a,m,n⟩]⟩ := by
  have wait : Path tag d (begin {a} k) ⟨m,k-m,true,{a},0,[]⟩ := by
    simpa [begin,Nat.add_sub_of_le (mn.trans nk)] using
      (advance (tag := tag) (d := d) 0 m (k-m) {a} 0)
  have read : Move tag d ⟨m,k-m,true,{a},0,[]⟩ ⟨m,k-m,true,0,{(a,m)},[]⟩ :=
    ⟨.start,by simp⟩
  have later : Path tag d ⟨m,k-m,true,0,{(a,m)},[]⟩ ⟨n,k-n,true,0,{(a,m)},[]⟩ := by
    simpa [show n-m+(k-n) = k-m by omega,Nat.add_sub_of_le mn] using
      (advance (tag := tag) (d := d) m (n-m) (k-n) 0 {(a,m)})
  apply ((wait.tail read).trans later).tail
  refine ⟨.publish (by simp),?_⟩
  intro e h
  have := (List.cons.inj h).1
  subst e
  exact ⟨delay,same⟩

structure Valid (tag : ℕ → T) (d k : ℕ) (s : Room A) : Prop where
  within : s.current + s.changes = k
  begun : ∀ x ∈ s.ready, x.2 ≤ s.current
  published : ∀ e ∈ s.journal,
    e.readAt ≤ e.committedAt ∧ e.committedAt ≤ k ∧ allowed tag d e

theorem valid {jobs : Multiset A} (path : Path tag d (begin jobs k) t) :
    Valid tag d k t := by
  induction path with
  | refl => exact ⟨by simp [begin], by simp [begin], by simp [begin]⟩
  | tail _ step ih =>
    obtain ⟨within,begun,published⟩ := ih
    obtain ⟨legal,check⟩ := step
    cases legal with
    | start =>
      exact ⟨within,by simpa using begun,published⟩
    | revise =>
      refine ⟨?_,?_,published⟩
      · simp only at within ⊢
        omega
      · exact fun x hx => Nat.le_succ_of_le (begun x hx)
    | @publish n c w r j a m _ =>
      have old : m ≤ n := begun (a,m) (Multiset.mem_cons_self _ _)
      refine ⟨within, fun x hx => begun x (Multiset.mem_cons_of_mem hx), ?_⟩
      intro e he
      rcases List.mem_cons.mp he with h | h
      · subst e
        exact ⟨old, by simp only at within ⊢; omega, check _ rfl⟩
      · exact published e h

/-- The result could be a pure answer, a decision or a permission.
Quantifying over all competing workers here makes the criterion independent
of a particular completion order. -/
def Protects (tag : ℕ → T) (obs : ℕ → O) (d k : ℕ) : Prop :=
  ∀ (workers : Multiset Bool) (out : Room Bool), Path tag d (begin workers k) out →
    ∀ e ∈ out.journal, obs e.readAt = obs e.committedAt

theorem protects_iff {obs : ℕ → O} :
    Protects tag obs d k ↔
      ∀ m n : ℕ, m ≤ n → n ≤ k → n-m ≤ d → tag m = tag n → obs m = obs n := by
  constructor
  · intro guard m n mn nk delay same
    exact guard _ _ (witness true m n mn nk delay same) ⟨true,m,n⟩ (by simp)
  · intro sound _ _ path e he
    obtain ⟨mn,nk,delay,same⟩ := (valid path).published e he
    exact sound _ _ mn nk delay same

theorem by_value (tag : ℕ → T) (f : T → O) (d k : ℕ) :
    Protects tag (f ∘ tag) d k :=
  protects_iff.mpr fun _ _ _ _ _ h => congrArg f h

/-- At a publication permitting d intervening edits a cyclic tag of
period p works precisely while the delay or the total number of edits
stays below p. -/
theorem period_iff {p : ℕ} (hp : 0 < p) :
    Protects (fun n => n % p) id d k ↔ min d k < p := by
  rw [protects_iff]
  constructor
  · intro safe
    by_contra! h
    have eq : 0 = p := safe 0 p (by omega) (by omega) (by omega) (by simp)
    omega
  · intro lim m n mn nk delay same
    have divides := (Nat.modEq_iff_dvd' (n := p) mn).mp same
    change m = n
    by_contra different
    have := Nat.le_of_dvd (by omega) divides
    omega

/-- The bound is sharp even if the labels can be assigned arbitrarily.
The first min d k + 1 revisions are pairwise confusable in time. -/
theorem lower_bound [Fintype T] (safe : Protects tag id d k) :
    min d k + 1 ≤ Fintype.card T := by
  let code : Fin (min d k + 1) → T := fun i => tag i
  have inj : Function.Injective code := by
    intro x y same
    apply Fin.ext
    have h := protects_iff.mp safe
    rcases Nat.le_total x.val y.val with a|a
    · exact h x y a (by omega) (by omega) same
    · exact (h y x a (by omega) (by omega) same.symm).symm
  simpa using Fintype.card_le_of_injective code inj

theorem codes_iff (p d k : ℕ) :
    (∃ code : ℕ → Fin p, Protects code id d k) ↔ min d k < p := by
  constructor
  · rintro ⟨code,safe⟩
    have bound := lower_bound safe
    rw [Fintype.card_fin] at bound
    omega
  · intro enough
    have hp : 0 < p := by omega
    refine ⟨fun n => ⟨n % p,Nat.mod_lt n hp⟩,protects_iff.mpr ?_⟩
    intro m n mn nk delay equal
    exact protects_iff.mp ((period_iff hp).mpr enough) m n mn nk delay
      (congrArg Fin.val equal)

/-- With no bound on either side, every finite alphabet eventually
aliases. The counterexample uses only one worker. -/
theorem finite_collision [Fintype T] (code : ℕ → T) :
    ¬ Protects code id (Fintype.card T) (Fintype.card T) := by
  intro safe
  have := lower_bound safe
  omega

/-- At least one full period must pass between the two recorded
revisions of any stale publication with a cyclic tag. -/
theorem first_wrap {p : ℕ} {jobs : Multiset A}
    (path : Path (fun n => n % p) d (begin jobs k) t)
    {e : Entry A} (inLog : e ∈ t.journal) (stale : e.readAt ≠ e.committedAt) :
    p ≤ e.committedAt - e.readAt := by
  obtain ⟨le,_,_,same⟩ := (valid path).published e inLog
  exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' le).mp same)

theorem restore :
    Protects id id 2 1 ∧ Protects id id 2 2 ∧
    Protects (fun n => n % 2) id 2 1 ∧ ¬ Protects (fun n => n % 2) id 2 2 ∧
    Protects (fun n => n % 2) (fun n => n % 2) 2 2 :=
  ⟨by_value id id _ _, by_value id id _ _, (period_iff (by decide)).mpr (by decide),
   mt (period_iff (by decide)).mp (by decide), by_value _ id _ _⟩

end Mettapedia.GSLT.Coordination.ReplySlot.Views
