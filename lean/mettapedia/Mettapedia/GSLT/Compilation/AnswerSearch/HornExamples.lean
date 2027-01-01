module

public import Mettapedia.GSLT.Compilation.AnswerSearch.HornCounts

/-!
# Ranked definitions terminate. A fixed count can also hide divergence.

The rank is local to dependencies. Its range need not be bounded.
The last example has no finite search for a particular request although
the count is already fixed at zero at every Kleene stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Horn

open Mettapedia.GSLT.Core.AnnotatedHorn
open Mettapedia.GSLT.Core.AnnotatedHornLeastModel
open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

universe u
variable {A : Type u}

private def Ends (s : Search Unit) := ∃ xs, s (.done xs)

private theorem add_ends {s t : Search Unit} (l : Ends s) (r : Ends t) (o : Order) :
    Ends (Search.choice o s t) := by
  obtain ⟨xs,h⟩ := l
  obtain ⟨ys,g⟩ := r
  exact ⟨_,Or.inl ⟨xs,ys,h,g,rfl⟩⟩

private theorem each_ends {t : Search Unit} (h : Ends t) (xs : List Unit) :
    Ends (Search.series (fun _ => t) (Search.exactList []) xs) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons _ xs ih =>
    obtain ⟨u,l⟩ := h
    obtain ⟨v,r⟩ := ih
    exact ⟨_,u,v,l,r,rfl⟩

private theorem facts_end (ρ : Replies A Unit) (o : Order) (n : Nat) :
    Ends ((facts n).read o ρ) := by
  induction n with
  | zero => exact ⟨[],Or.inr rfl⟩
  | succ n ih =>
    exact add_ends (s := (Clause.give ()).read o ρ) ⟨[()],Or.inr rfl⟩ ih o

private theorem body_ends (ρ : Replies A Unit) (o : Order) (as : List A)
    (all : ∀ a ∈ as, Ends (ρ a)) : Ends ((premises as).read o ρ) := by
  induction as with
  | nil => exact ⟨[()],Or.inr rfl⟩
  | cons a rest ih =>
    obtain ⟨xs,h⟩ := all a (.head _)
    obtain ⟨ys,g⟩ := each_ends (ih fun x m => all x (.tail _ m)) xs
    exact ⟨ys,Search.bind_done.mpr ⟨xs,Or.inr h,g⟩⟩

private theorem clauses_end (ρ : Replies A Unit) (o : Order) (rs : List (DefiniteRule A))
    (all : ∀ r ∈ rs, ∀ a ∈ r.body, Ends (ρ a)) : Ends ((clauses rs).read o ρ) := by
  induction rs with
  | nil => exact ⟨[],Or.inr rfl⟩
  | cons r rs ih =>
    exact add_ends (body_ends _ _ _ (all r (.head _)))
      (ih fun c m => all c (.tail _ m)) _

variable [DecidableEq A] {rules : List (DefiniteRule A)} {rank : A → Nat}

theorem ranked_completion (ranking : IsRanking rules rank) (base : A → Nat)
    (o : Order) (q : A) : ∃ b, (compile (page rules base)).Returns o q b := by
  let D := page rules base
  let replies := Reported (D.step o)
  have byRank : ∀ n a, rank a < n → Ends (replies a) := by
    intro n
    induction n with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro a lt
      have openRow : replies a = (D a).read o replies := D.unfold_at o a
      rw [openRow]
      refine add_ends (facts_end replies o (base a))
        (clauses_end replies o (rules.filter fun r => decide (r.head = a)) ?_) o
      intro r hr b hb
      obtain ⟨mem,head⟩ := List.mem_filter.mp hr
      have smaller := ranking r mem b hb
      rw [of_decide_eq_true head] at smaller
      exact ih b (lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt))
  obtain ⟨xs,h⟩ := byRank (rank q+1) q (Nat.lt_succ_self _)
  exact ⟨_,(compile_iff ..).mpr ⟨xs,h,rfl⟩⟩

theorem ranked_count (ranking : IsRanking rules rank) (base : A → Nat) (o : Order)
    (q : A) (b : Multiset Unit) :
    (compile (page rules base)).Returns o q b ↔
      b.card = rankedModel rules base rank q := by
  have count (xs : Multiset Unit) (done : (compile (page rules base)).Returns o q xs) :
      xs.card = rankedModel rules base rank q := by
    obtain ⟨n,h⟩ := eventual_count rules base done
    rw [rankedModel_apply_eq_stage ranking base
      (show rank q < max n (rank q + 1) from lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..))]
    exact (h _ (le_max_left ..)).symm
  refine ⟨count b,?_⟩
  intro card
  obtain ⟨xs,complete⟩ := ranked_completion ranking base o q
  have same : b = xs := by
    apply Multiset.ext.mpr
    intro v
    rw [Multiset.count_eq_card.mpr (fun _ _ => Subsingleton.elim ..),
      Multiset.count_eq_card.mpr (fun _ _ => Subsingleton.elim ..),card,count _ complete]
  exact same.symm ▸ complete

theorem two_paths (o : Order) (m n : Nat) (b : Multiset Unit) :
    (compile (page twoPath (twoPathBase m n))).Returns o .joined b ↔ b.card = m+n := by
  rw [ranked_count isRanking_twoPath,rankedModel_twoPath]

namespace Cycle

def recursion : List (DefiniteRule Unit) := [⟨[()],()⟩]

theorem fixed_zero (n : Nat) : stage recursion (fun _ => 0 : Unit → Nat) n () = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stage_succ]
    unfold step
    change 0 + (stage recursion (fun _ => 0 : Unit → Nat) n () * 1 + 0) = 0
    rw [ih]

def program := page recursion (fun _ => 0)

theorem stopped (n : Nat) : run (compile program) n () = .stop := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Producer.append (Producer.flatMap _ (run (compile program) n ())) _ = _
    rw [ih]
    rfl

theorem unfinished (b : Multiset Unit) : ¬program.Ends .written () b := by
  intro wrong
  obtain ⟨xs,n,h,_⟩ := (compiled_iff ..).mp wrong
  rw [stopped] at h
  cases h

end Cycle

end Mettapedia.GSLT.Compilation.AnswerSearch.Horn
