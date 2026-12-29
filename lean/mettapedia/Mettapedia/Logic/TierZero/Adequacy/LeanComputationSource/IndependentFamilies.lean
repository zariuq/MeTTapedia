module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicationOrder

/-!
# Ordering a batch of independent or dependent declarations

The public names include all the constructors, recursors, members of a simultaneous definition and quotient primitives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource


namespace IndependentFamilies

open Mettapedia.Languages.Lean.Spec
open Revision
open Core (Event result)
open LeanDeclarations.Revised
open _root_.Lean (Name)

variable {p : AxiomPolicy} {t u : Theory} {e f : Event}
    {xs ys : List Event} {lib : Library} {c : ConstInfo}

inductive Sequence (p : AxiomPolicy) : Theory → List Event → Prop
  | empty {t : Theory} : Sequence p t []
  | next {t : Theory} {e : Event} {es : List Event} : Admits p t e → Sequence p (e.commit t) es → Sequence p t (e::es)

theorem Sequence.split :
    Sequence p t (xs ++ ys) ↔ Sequence p t xs ∧ Sequence p (result t xs) ys := by
  induction xs generalizing t with
  | nil => exact ⟨fun h => ⟨.empty,h⟩,fun h => h.2⟩
  | cons e xs ih =>
    have step : result t (e::xs) = result (e.commit t) xs := by
      rw [result,List.foldl_cons,Event.next_eq]
      rfl
    rw [step]
    constructor
    · intro h
      cases h with
      | next head tail =>
        obtain ⟨left,right⟩ := ih.mp tail
        exact ⟨.next head left,right⟩
    · rintro ⟨part,rest⟩
      cases part with
      | next head tail => exact .next head (ih.mpr ⟨tail,rest⟩)

theorem Sequence.builds (accepted : Sequence p t xs) (start : Builds p t lib) :
    Builds p (result t xs) (collect t lib xs) := by
  induction accepted generalizing lib with
  | empty => exact start
  | next head _ ih =>
    rw [result,List.foldl_cons,collect,Event.next_eq]
    exact ih (start.add head)

theorem Sequence.grows (accepted : Sequence p t xs) (ok : t.Valid) :
    Grows t (result t xs) ∧ (result t xs).Valid := by
  induction accepted with
  | empty => exact ⟨Grows.refl _,ok⟩
  | next head _ ih =>
    obtain ⟨more,next⟩ := head.step.preserves ok
    obtain ⟨after,valid⟩ := ih next
    rw [result,List.foldl_cons,Event.next_eq]
    exact ⟨more.trans after,valid⟩

def names (t : Theory) (es : List Event) := (es.flatMap (records t)).map ConstInfo.name

theorem cons (t : Theory) (e : Event) (es : List Event) :
    names t (e::es) = (records t e).map ConstInfo.name ++ names t es := by
  rw [names,List.flatMap_cons,List.map_append]
  rfl

theorem kept (more : Grows t u) (xs : List Event) : names u xs = names t xs := by
  unfold names
  rw [funext (PublicationOrder.same_records more)]

theorem quotient_name (t : Theory) :
    quotName ∈ (records t .quotient).map ConstInfo.name := List.mem_cons_self

theorem flag (e : Event) (t : Theory) :
    (e.commit t).env.quotInit = true ↔ e = .quotient ∨ t.env.quotInit = true := by
  cases e <;> simp [Event.commit,Theory.append,addQuotient,Theory.register,Theory.contribute,
    quotientSignature,install,addFamily,signature,Layout.Request.after,Env.quotInit_foldl_extend]
  rfl

theorem unoccupied (apart : List.Disjoint ((records t e).map ConstInfo.name) ((records t f).map ConstInfo.name))
    (fresh : PublicationOrder.Vacant t f) : PublicationOrder.Vacant (e.commit t) f := by
  constructor
  · intro ci hit
    have same : records (e.commit t) f = records t f := by cases e <;> cases f <;> rfl
    rw [same] at hit
    rw [LeanDeclarations.Revised.lookup,Env.lookup_foldl_extend_of_not_mem]
    · exact fresh.1 ci hit
    · intro used
      exact apart used (List.mem_map_of_mem hit)
  · intro isQuot
    subst f
    apply Bool.eq_false_iff.mpr
    intro initialized
    rcases (flag _ _).mp initialized with rfl | old
    · exact apart (quotient_name t) (quotient_name t)
    · exact Bool.false_ne_true ((fresh.2 rfl).symm.trans old)

theorem Sequence.distinct (accepted : Sequence p t xs) (ok : t.Valid) :
    (names t xs).Nodup ∧ ∀ e ∈ xs, PublicationOrder.Vacant t e := by
  induction accepted with
  | empty => exact ⟨List.nodup_nil,by intro _ m; cases m⟩
  | @next t e es first _ ih =>
    obtain ⟨more,valid⟩ := first.step.preserves ok
    obtain ⟨unique,free⟩ := ih valid
    rw [kept more] at unique
    have aside (f) (m : f ∈ es) (ci) (atC : ci ∈ records t f) :
        (e.commit t).env.lookup ci.name = none :=
      (free f m).1 ci (by rw [PublicationOrder.same_records more]; exact atC)
    rw [cons,List.nodup_append]
    refine ⟨⟨first.names.2,unique,?_⟩,?_⟩
    · intro n here n₂ later agree
      subst n₂
      obtain ⟨c,hit,rfl⟩ := List.mem_map.mp here
      obtain ⟨ci,used,same⟩ := List.mem_map.mp later
      obtain ⟨f,inList,atC⟩ := List.mem_flatMap.mp used
      have present := first.lookup_iff.mpr (Or.inl ⟨hit,same.symm⟩)
      rw [aside f inList ci atC] at present
      cases present
    · intro f m
      rcases List.mem_cons.mp m with rfl | later
      · exact PublicationOrder.vacant first
      · refine ⟨fun ci hit => ?_,fun q => ?_⟩
        · rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists]
          rintro ⟨_,read⟩
          have seen := more.names.lookup read
          rw [aside _ later ci hit] at seen
          cases seen
        · exact Bool.eq_false_iff.mpr fun h =>
            Bool.false_ne_true (((free f later).2 q).symm.trans (more.names.quotInit h))


theorem apart (unique : (names t (e::xs)).Nodup) (used : f ∈ xs) :
    List.Disjoint ((records t e).map ConstInfo.name) ((records t f).map ConstInfo.name) := by
  rw [cons,List.nodup_append] at unique
  intro n left right
  obtain ⟨ci,inside,rfl⟩ := List.mem_map.mp right
  have found : ci ∈ xs.flatMap (records t) := List.mem_flatMap.mpr ⟨f,used,inside⟩
  exact unique.2.2 _ left _ (List.mem_map_of_mem found) rfl

theorem Sequence.rebase (accepted : Sequence p t xs) (valid : t.Valid)
    (more : Grows t u) (ok : u.Valid) :
    Sequence p u xs ↔ ∀ e ∈ xs, PublicationOrder.Vacant u e := by
  refine ⟨fun h => (h.distinct ok).2,?_⟩
  intro free
  induction accepted generalizing u with
  | empty => exact .empty
  | @next t e es first tail ih =>
    have yes := (PublicationOrder.reuse more ok first).mpr (free e List.mem_cons_self)
    have unique := ((Sequence.next first tail).distinct valid).1
    rw [← kept more] at unique
    refine .next yes (ih (first.step.preserves valid).2 (PublicationOrder.commit more first)
      (yes.step.preserves ok).2 ?_)
    exact fun f m => unoccupied (apart unique m) (free f (List.mem_cons_of_mem _ m))

theorem Sequence.commit (accepted : Sequence p t xs) (valid : t.Valid)
    (more : Grows t u) : Grows (result t xs) (result u xs) := by
  induction accepted generalizing u with
  | empty => exact more
  | next head _ ih =>
    unfold result
    rw [List.foldl_cons,List.foldl_cons,Event.next_eq,Event.next_eq]
    exact ih (head.step.preserves valid).2 (PublicationOrder.commit more head)

/-- Independent workers see the same start. An earlier declaration
in the batch cannot be an unrecorded dependency of a later one. -/
def IndependentAt (p : AxiomPolicy) (t : Theory) (xs : List Event) :=
  (names t xs).Nodup ∧ ∀ e ∈ xs, Admits p t e

theorem serial (valid : t.Valid) (ready : IndependentAt p t xs) : Sequence p t xs := by
  induction xs generalizing t with
  | nil => exact .empty
  | cons e xs ih =>
    obtain ⟨unique,typed⟩ := ready
    have first := typed e List.mem_cons_self
    obtain ⟨more,ok⟩ := first.step.preserves valid
    refine .next first (ih ok ⟨?_,?_⟩)
    · rw [kept more]
      rw [cons,List.nodup_append] at unique
      exact unique.2.1
    · intro f m
      have h := typed f (List.mem_cons_of_mem _ m)
      exact (PublicationOrder.reuse more ok h).mpr (unoccupied (apart unique m) (PublicationOrder.vacant h))

theorem IndependentAt.permute (ready : IndependentAt p t xs) (perm : xs.Perm ys) :
    IndependentAt p t ys := by
  have order := (perm.flatMap_right (records t)).map ConstInfo.name
  exact ⟨order.nodup_iff.mp ready.1,fun e m => ready.2 e (perm.mem_iff.mpr m)⟩

theorem all_orders (valid : t.Valid) :
    (∀ ys, xs.Perm ys → Sequence p t ys) ↔ IndependentAt p t xs := by
  constructor
  · intro all
    refine ⟨((all _ (.refl _)).distinct valid).1,?_⟩
    intro e mem
    obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
    cases all _ List.perm_middle with | next first => exact first
  · exact fun ready _ perm => serial valid (ready.permute perm)

end IndependentFamilies
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
