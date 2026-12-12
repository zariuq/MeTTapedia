module

public import Mettapedia.GSLT.Compilation.DeterministicSegments
public import Mettapedia.GSLT.Core.InevitableObservation

/-! # Complete finite branching before a service reply

The successor oracle distinguishes a closed table from a pending table.
An internal node requires at least one successor, complete child results,
and permission to pass it silently. Each child occurrence contributes its
own replies in order. A stuck branch, an unexpected publication, or an
unfinished branch prevents certification.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteServiceReplies
open DeterministicSegments (firstReply)
variable {X A B : Type*}

def collect (next : X → Option (List X)) (read : X → Option A) (pass : X → Bool) : Nat → X → Option (List A)
  | fuel,x =>
    match read x with
    | some a => some [a]
    | none => match fuel with
      | 0 => none
      | n+1 =>
        if pass x then match next x with
          | some (y::ys) => ((y::ys).mapM (collect next read pass n)).map List.flatten
          | _ => none
        else none

theorem mapM_related (f : X → Option B) (xs : List X) {ys : List B} (h : xs.mapM f = some ys) :
    List.Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => obtain rfl := Option.some.inj h; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases head : f x with
    | none => simp [head,bind,Option.bind] at h
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [head,tail,bind,Option.bind] at h
      | some zs =>
        have same : y::zs = ys := by simpa [head,tail,bind,Option.bind,pure] using h
        exact same ▸ List.Forall₂.cons head (ih tail)

theorem related_left {R : X → B → Prop} {xs : List X} {ys : List B} (h : List.Forall₂ R xs ys)
    {x : X} (mem : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,List.mem_cons_self,head⟩
    · obtain ⟨v,hv,r⟩ := ih later
      exact ⟨v,List.mem_cons_of_mem _ hv,r⟩

theorem related_right {R : X → B → Prop} {xs : List X} {ys : List B} (h : List.Forall₂ R xs ys)
    {y : B} (mem : y ∈ ys) : ∃ x ∈ xs, R x y := by
  obtain ⟨x,hx,r⟩ := related_left h.flip mem
  exact ⟨x,hx,r⟩

private theorem already {read : X → Option A} {step : X → X → Prop} {x : X} {a : A}
    (seen : read x = some a) (b : A) : firstReply step read x b ↔ b = a := by
  constructor
  · rintro ⟨y,path,result⟩
    rcases path.cases_head with rfl | ⟨_,first,_⟩
    · exact Option.some.inj (result.symm.trans seen)
    · simp [seen] at first
  · rintro rfl; exact ⟨x,.refl,seen⟩

private theorem later {read : X → Option A} {step : X → X → Prop} {x : X} (silent : read x = none)
    (b : A) : firstReply step read x b ↔ ∃ y, step x y ∧ firstReply step read y b := by
  constructor
  · rintro ⟨z,path,result⟩
    rcases path.cases_head with rfl | ⟨y,first,tail⟩
    · simp [silent] at result
    · exact ⟨y,first.2,z,tail,result⟩
  · rintro ⟨y,first,z,tail,result⟩
    exact ⟨z,Relation.ReflTransGen.head ⟨by simp [silent],first⟩ tail,result⟩

/-- Decompose a checked silent node without consulting a proof about its
final answers. An unresolved child propagates to the caller. -/
theorem children {next : X → Option (List X)} {read : X → Option A} {pass : X → Bool}
    {n : Nat} {x : X} {answers : List A} (silent : read x = none)
    (ok : collect next read pass (n+1) x = some answers) :
    ∃ xs ys, pass x = true ∧ next x = some xs ∧ xs ≠ [] ∧
      List.Forall₂ (fun y as => collect next read pass n y = some as) xs ys ∧ ys.flatten = answers := by
  rw [collect,silent] at ok
  cases approved : pass x with
  | false => simp [approved] at ok
  | true =>
    cases table : next x with
    | none => simp [approved,table] at ok
    | some xs =>
      cases xs with
      | nil => simp [approved,table] at ok
      | cons h t =>
        simp only [approved,table,↓reduceIte] at ok
        obtain ⟨ys,parts,flatten⟩ := Option.map_eq_some_iff.mp ok
        exact ⟨_,ys,rfl,rfl,List.cons_ne_nil _ _,mapM_related _ _ parts,flatten⟩

theorem answers_exact {next : X → Option (List X)} {step : X → X → Prop}
    (exactTable : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (pass : X → Bool) {n : Nat} {x : X} {answers : List A}
    (ok : collect next read pass n x = some answers) (a : A) :
    firstReply step read x a ↔ a ∈ answers := by
  induction n generalizing x answers with
  | zero =>
    cases val : read x with
    | none => simp [collect,val] at ok
    | some r =>
      have same : [r] = answers := by simpa [collect,val] using ok
      simpa [← same] using already (step := step) val a
  | succ n ih =>
    cases val : read x with
    | some r =>
      have same : [r] = answers := by simpa [collect,val] using ok
      simpa [← same] using already (step := step) val a
    | none =>
      obtain ⟨xs,ys,_,table,_,paired,rfl⟩ := children val ok
      rw [later val,List.mem_flatten]
      constructor
      · rintro ⟨child,one,reply⟩
        obtain ⟨as,mem,sub⟩ := related_left paired ((exactTable _ _ table _).mp one)
        exact ⟨as,mem,(ih sub).mp reply⟩
      · rintro ⟨as,mem,hit⟩
        obtain ⟨child,inside,sub⟩ := related_right paired mem
        exact ⟨_,(exactTable _ _ table _).mpr inside,(ih sub).mpr hit⟩

/-- Every infinite execution consistent with a checked finite reply tree
has met a reply by the stated deadline. -/
theorem run_hits {next : X → Option (List X)} {step : X → X → Prop}
    (exactTable : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (pass : X → Bool) {n : Nat} (run : Nat → X)
    (moves : ∀ j, step (run j) (run (j+1))) {answers : List A}
    (ok : collect next read pass n (run 0) = some answers) :
    ∃ j ≤ n, (read (run j)).isSome = true := by
  induction n generalizing run answers with
  | zero =>
    cases val : read (run 0) with
    | none => simp [collect,val] at ok
    | some r => exact ⟨0,le_rfl,by simp [val]⟩
  | succ n ih =>
    cases val : read (run 0) with
    | some r => exact ⟨0,Nat.zero_le _,by simp [val]⟩
    | none =>
      obtain ⟨xs,ys,_,table,_,paired,_⟩ := children val ok
      obtain ⟨as,_,nextOK⟩ := related_left paired ((exactTable _ _ table _).mp (moves 0))
      obtain ⟨j,bound,seen⟩ := ih (fun i => run (i+1)) (fun i => moves (i+1)) nextOK
      exact ⟨j+1,Nat.succ_le_succ bound,seen⟩

def recognize [DecidableEq X] (points : List X) (x : X) : Option X := if x ∈ points then some x else none

/-- Only the next legal checkpoints may be published by an interval. An
unexpected published state or a second derivation of the same checkpoint
changes the test. -/
def block [DecidableEq X] (next : X → Option (List X)) (visible : X → Bool) (bound : Nat)
    (start : X) (ends : List X) : Bool :=
  (collect next (recognize ends) (fun x => !visible x) bound start == some ends) && decide (start ∉ ends)

theorem block_path [DecidableEq X] {next : X → Option (List X)} {step : X → X → Prop}
    (exactTable : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (visible : X → Bool) {bound : Nat} {start : X} {ends : List X}
    (ok : block next visible bound start ends = true) {goal : X} (seen : visible goal = true) :
    Relation.ReflTransGen step start goal ↔ ∃ last ∈ ends, Relation.ReflTransGen step last goal := by
  obtain ⟨hit,_⟩ := Bool.and_eq_true_iff.mp ok
  have computed := eq_of_beq hit
  constructor
  · intro path
    suffices ∀ fuel x (as : List X), collect next (recognize ends) (fun t => !visible t) fuel x = some as →
        Relation.ReflTransGen step x goal → ∃ last ∈ ends, Relation.ReflTransGen step last goal from
      this bound start ends computed path
    intro fuel
    induction fuel with
    | zero =>
      intro x as reply run
      by_cases boundary : x ∈ ends
      · exact ⟨_,boundary,run⟩
      · simp [collect,recognize,boundary] at reply
    | succ n ih =>
      intro x as reply run
      by_cases boundary : x ∈ ends
      · exact ⟨_,boundary,run⟩
      · have open_ : recognize ends x = none := by simp [recognize,boundary]
        obtain ⟨xs,ys,quiet,table,_,paired,_⟩ := children open_ reply
        rcases run.cases_head with rfl | ⟨y,move,tail⟩
        · simp [seen] at quiet
        · obtain ⟨rest,_,sub⟩ := related_left paired ((exactTable _ _ table _).mp move)
          exact ih _ _ sub tail
  · rintro ⟨last,member,tail⟩
    obtain ⟨t,path,read⟩ := (answers_exact exactTable (recognize ends) _ computed last).mpr member
    have same : t = last := by
      unfold recognize at read
      split at read <;> simp_all
    subst t
    exact (Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ path).trans tail

open Mettapedia.GSLT.InevitableObservation (Inevitable)

/-- A complete local reply tree supports backward propagation of any
universal goal whose value is known at each first reply. -/
theorem collect_must {next : X → Option (List X)} {step : X → X → Prop}
    (read : X → Option A) (pass : X → Bool) (goal : X → Prop) (accept : A → Prop)
    (tables : ∀ x, read x = none → ∀ ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (atReply : ∀ x a, read x = some a → (Inevitable step goal x ↔ accept a))
    (quiet : ∀ x, read x = none → pass x = true → ¬goal x)
    {fuel : Nat} {x : X} {as : List A} (ok : collect next read pass fuel x = some as) :
    Inevitable step goal x ↔ ∀ a ∈ as, accept a := by
  induction fuel generalizing x as with
  | zero =>
    cases seen : read x with
    | none => simp [collect,seen] at ok
    | some a =>
      have eq : [a] = as := by simpa [collect,seen] using ok
      simpa [← eq] using atReply x a seen
  | succ n ih =>
    cases seen : read x with
    | some a =>
      have eq : [a] = as := by simpa [collect,seen] using ok
      simpa [← eq] using atReply x a seen
    | none =>
      obtain ⟨xs,ys,passes,table,nonempty,paired,rfl⟩ := children seen ok
      have miss := quiet x seen passes
      constructor
      · intro must a hit
        obtain ⟨sub,mem,there⟩ := List.mem_flatten.mp hit
        obtain ⟨child,hchild,found⟩ := related_right paired mem
        exact (ih found).mp (Mettapedia.GSLT.InevitableObservation.next must
          ⟨miss,(tables _ seen _ table _).mpr hchild⟩) a there
      · intro all
        obtain ⟨child,inside⟩ := List.exists_mem_of_ne_nil xs nonempty
        refine .progress ⟨child,(tables _ seen _ table _).mpr inside⟩ (fun y move => ?_)
        obtain ⟨rs,mem,found⟩ := related_left paired ((tables _ seen _ table _).mp move)
        exact (ih found).mpr (fun z hz => all z (List.mem_flatten.mpr ⟨rs,mem,hz⟩))

/-- A service ends at its first recognizable reply, including a rejected
one. Every maximal service run meets the acceptance criterion precisely
when all returned alternatives meet it. -/
def EveryReply (step : X → X → Prop) (read : X → Option A) (x : X) (accept : A → Prop) :=
  Inevitable (fun u v => read u = none ∧ step u v) (fun u => ∃ a, read u = some a ∧ accept a) x

theorem every_reply_iff {next : X → Option (List X)} {step : X → X → Prop}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (pass : X → Bool) {n : Nat} {x : X} {as : List A}
    (ok : collect next read pass n x = some as) (accept : A → Prop) :
    EveryReply step read x accept ↔ ∀ a ∈ as, accept a := by
  apply collect_must read pass _ accept _ _ _ ok
  · intro y silent ys found z; simp [silent,tables _ _ found z]
  · intro y a reply
    constructor
    · intro must
      cases must with
      | hit success => simpa [reply] using success
      | progress enabled _ => obtain ⟨z,open_,_⟩ := enabled; simp [reply] at open_
    · intro success
      exact .hit ⟨a,reply,success⟩
  · intro y silent _
    simp [silent]

theorem block_must [DecidableEq X] {next : X → Option (List X)} {step : X → X → Prop}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (visible : X → Bool) {bound : Nat} {start : X} {ends : List X}
    (ok : block next visible bound start ends = true) (goal : X → Prop)
    (observable : ∀ x, goal x → visible x = true) :
    Inevitable step goal start ↔ ∀ z ∈ ends, Inevitable step goal z := by
  obtain ⟨hit,_⟩ := Bool.and_eq_true_iff.mp ok
  apply collect_must (recognize ends) (fun t => !visible t) goal _ _ _ _ (eq_of_beq hit)
  · intro x _; exact tables x
  · intro x a reply
    unfold recognize at reply
    split at reply
    · obtain rfl := Option.some.inj reply; rfl
    · contradiction
  · intro x _ invisible h
    simp [observable x h] at invisible

end Mettapedia.GSLT.Compilation.FiniteServiceReplies
