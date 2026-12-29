module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy
public import Mettapedia.GSLT.Core.AnnotatedHornLeastModel

/-!
# Completed search and the annotated Horn least model

On the definite propositional fragment, an answer is a unit. Independent
proofs of a premise multiply and alternative proofs add. Completion of
one question implies stabilization of the Kleene stages **at that
question**. The rest of the program can be cyclic. In particular a
failed premise need not run the remaining premises of its rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Horn

open Mettapedia.GSLT.Core.AnnotatedHorn
open Mettapedia.GSLT.Core.AnnotatedHornLeastModel
open Mettapedia.GSLT.Compilation.AnswerSearch.Stream
open OmegaCompletePartialOrder

universe u v
variable {A : Type u}

def facts : Nat → Clause A Unit
  | 0 => .fail
  | n + 1 => .alt (.give ()) (facts n)

def premises : List A → Clause A Unit
  | [] => .give ()
  | a :: as => .use a fun _ => premises as

def clauses : List (DefiniteRule A) → Clause A Unit
  | [] => .fail
  | r :: rs => .alt (premises r.body) (clauses rs)

def page [DecidableEq A] (rules : List (DefiniteRule A)) (base : A → Nat) : Definition A Unit :=
  fun a => .alt (facts (base a)) (clauses (rules.filter fun r => decide (r.head = a)))

private def Settles (s : Search Unit) (amount : Nat → Nat) :=
  ∀ xs, s (.done xs) → Eventually fun n => amount n = xs.length

variable {o : Order} {ρ : Replies A Unit}

private theorem zero (o : Order) (ρ : Replies A Unit) :
    Settles (Clause.fail.read o ρ) (fun _ => 0) := by
  intro xs h
  obtain rfl : xs = [] := Report.done.inj (h.resolve_left (by simp))
  exact .always fun _ => rfl

private theorem unit (o : Order) (ρ : Replies A Unit) :
    Settles ((Clause.give ()).read o ρ) (fun _ => 1) := by
  intro xs h
  obtain rfl : xs = [()] := Report.done.inj (h.resolve_left (by simp))
  exact .always fun _ => rfl

private theorem addition {p q : Search Unit} {x y : Nat → Nat}
    (l : Settles p x) (r : Settles q y) (o : Order) :
    Settles (Search.choice o p q) (fun i => x i + y i) := by
  rintro _ (⟨xs,ys,h,g,rfl⟩|⟨_,ys,xs,g,h,rfl⟩)
  · exact ((l xs h).both (r ys g)).mono fun _ ⟨a,b⟩ => by simp only [a,b,List.length_append]
  · exact ((l xs h).both (r ys g)).mono fun _ ⟨a,b⟩ => by simp only [a,b,List.length_append,add_comm]

private theorem product {p : Search Unit} {y : Nat → Nat} (later : Settles p y)
    (xs ys : List Unit)
    (run : Search.series (fun _ => p) (Search.exactList []) xs (.done ys)) :
    Eventually fun i => xs.length * y i = ys.length := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := Report.done.inj run
    exact .always fun _ => by simp
  | cons _ rest ih =>
    obtain ⟨l,r,h,g,rfl⟩ := run
    exact ((later l h).both (ih r g)).mono fun i ⟨a,b⟩ => by
      rw [List.length_cons,List.length_append,Nat.succ_mul,b,a,add_comm]

private theorem facts_count (ρ : Replies A Unit) (o : Order) (n : Nat) :
    Settles ((facts n).read o ρ) (fun _ => n) := by
  induction n with
  | zero => exact zero o ρ
  | succ n ih =>
    have h := addition (unit o ρ) ih o
    simp only [Nat.add_comm 1 n] at h
    exact h

private theorem body_count {stages : Nat → A → Nat}
    (children : ∀ a, Settles (ρ a) fun n => stages n a) (as : List A) :
    Settles ((premises as).read o ρ) fun n => (as.map (stages n)).prod := by
  induction as with
  | nil => exact unit o ρ
  | cons a rest ih =>
    intro xs run
    obtain ⟨ys,called,more⟩ := Search.bind_done.mp run
    have h := children a ys (called.resolve_left (by simp))
    exact (h.both (product ih ys xs more)).mono fun i ⟨l,r⟩ => by
      change stages i a = ys.length at l
      simp only [List.map_cons,List.prod_cons,l,r]

private theorem rules_count {stages : Nat → A → Nat}
    (children : ∀ a, Settles (ρ a) fun n => stages n a) (rules : List (DefiniteRule A)) :
    Settles ((clauses rules).read o ρ)
      fun n => (rules.map fun r => (r.body.map (stages n)).prod).sum := by
  induction rules with
  | nil => exact zero o ρ
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact addition (body_count children r.body) ih o

variable [DecidableEq A] (rules : List (DefiniteRule A)) (base : A → Nat)

theorem eventual_count {q : A} {b : Multiset Unit}
    (done : (compile (page rules base)).Returns o q b) :
    Eventually fun n => stage rules base n q = b.card := by
  let Good : Replies A Unit := fun a r =>
    ∀ xs, r = .done xs → Eventually fun n => stage rules base n a = xs.length
  have all : Reported ((page rules base).step o) ≤ Good := by
    refine Reported.least (fun _ _ h => by cases h) ?_
    intro σ children a r stepReport xs eq
    subst r
    have prior : ∀ x, Settles (σ x) fun n => stage rules base n x :=
      fun x ys h => children x _ h ys rfl
    obtain ⟨n,h⟩ := addition (facts_count σ o (base a))
      (rules_count (o := o) (stages := stage rules base) prior
        (rules.filter fun r => decide (r.head = a))) o xs stepReport
    refine ⟨n+1,?_⟩
    rintro (_|m) lt
    · exact (Nat.not_succ_le_zero _ lt).elim
    · rw [stage_succ]
      exact h m (Nat.le_of_succ_le_succ lt)
  obtain ⟨xs,h,rfl⟩ := (compile_iff ..).mp done
  rw [Multiset.coe_card]
  exact all _ _ h xs rfl

/-- Count in any continuous semiring using unit weight for each
source occurrence. No assumption of a ranking or finite universe
is needed for agreement at a completed query. -/
theorem least_at_completion {K : Type v} [CommSemiring K] [OmegaCompletePartialOrder K]
    [OmegaContinuousSemiring K] {q : A} {b : Multiset Unit}
    (done : (compile (page rules base)).Returns o q b) :
    leastModel rules (fun a => (base a : K)) q = (b.card : K) := by
  let start := fun a => (base a : K)
  obtain ⟨i,hi⟩ := eventual_count rules base done
  have later (n : Nat) (hn : i ≤ n) : stage rules start n q = (b.card : K) := by
    have e := congrFun (map_stage (Nat.castRingHom K) rules base n) q
    change (stage (K := Nat) rules base n q : K) = stage rules start n q at e
    rw [← e,hi n hn]
  have lub := isLUB_stage_leastModel rules start
  apply le_antisymm
  · let top := fun a => if a = q then (b.card : K) else leastModel rules start a
    have bound : leastModel rules start ≤ top := by
      apply lub.2
      rintro _ ⟨n,rfl⟩ a
      unfold top
      split
      · subst a
        rw [← later (max n i) (le_max_right ..)]
        exact (stageChain rules start).monotone (le_max_left n i) q
      · exact lub.1 (Set.mem_range_self n) a
    simpa [top,start] using bound q
  · rw [← later i le_rfl]
    exact lub.1 (Set.mem_range_self i) q

end Mettapedia.GSLT.Compilation.AnswerSearch.Horn
