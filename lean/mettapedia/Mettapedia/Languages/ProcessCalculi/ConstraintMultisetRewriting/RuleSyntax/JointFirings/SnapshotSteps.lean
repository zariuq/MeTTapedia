module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SnapshotResources

/-!
# Maximal firing over an enumerated family at a fixed cut

Keep the solver's actual match identity, including alternatives when
a single pattern can select more than one inner occurrence. The input
list consists of independently admitted matches. It must enumerate the
region in question completely. The result below compares genuine bag
admission with the conflict graph relative to that list.

The graph contains the empty choice on an empty family. A firing must
have a member, so this is not a transition on an empty state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Cut

open OneFrame (Terms frames ext)
open Mettapedia.Machines.Cursor.JointChoices (Plan)

universe u v w z

variable {T : Type u} {S : Type v} {O : Type w} {I : Type z}
    {A : SubstitutionAction T S} {P : Program (Terms T)}
    {s : State (Terms T) O} {atKey : I → OneMember A O P}
    {ids : List I}

theorem fresh_sublist {l k : List (OneMember A O P)}
    (fresh : (bagOf A l).Fresh (frames A) s) (sub : k.Sublist l) :
    (bagOf A k).Fresh (frames A) s := by
  intro b g
  have large := fresh b g
  let Q : S → Prop := fun u => ∀ t, s.Mentions t →
    A.E (A.apply u (A.apply A.identity t)) (A.apply g t)
  change Realized (frames A) b l Q at large
  change Realized (frames A) b k Q
  clear fresh
  generalize Q = requirement at large ⊢
  induction sub generalizing requirement with
  | slnil => exact large
  | cons m _ ih => exact ih requirement (Realized.mono (frames A) _ (fun _ both => both.1) (large A.identity))
  | cons_cons m _ ih => exact fun opening => ih _ (large opening)

variable [DecidableEq O] [DecidableEq I]

structure Catalogue (s : State (Terms T) O) (atKey : I → OneMember A O P)
    (ids : List I) : Prop where
  fixed : ∀ t, s.Mentions t → ∀ σ : S, A.E (A.apply σ t) t
  distinct : ids.Nodup
  fresh : (bagOf A (ids.map atKey)).Fresh (frames A) s
  allocated : (bagOf A (ids.map atKey)).selection.made.Nodup
  accepted : ∀ i ∈ ids, (atKey i).firing.Admits (frames A) s

def chosen (ids : List I) (t : Finset I) := ids.filter (· ∈ t)

theorem members_of_chosen {t : Finset I} (le : t ⊆ ids.toFinset) :
    (chosen ids t).toFinset = t := by
  ext i
  simp only [chosen,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun mem => ⟨List.mem_toFinset.mp (le mem),mem⟩⟩

def Step (s : State (Terms T) O) (atKey : I → OneMember A O P)
    (ids : List I) (t : Finset I) :=
  t.Nonempty ∧ t ⊆ ids.toFinset ∧
    (bagOf A ((chosen ids t).map atKey)).Admits (frames A) s

def Maximal (s : State (Terms T) O) (atKey : I → OneMember A O P)
    (ids : List I) (t : Finset I) :=
  Step s atKey ids t ∧ ∀ u, t ⊆ u → Step s atKey ids u → u ⊆ t

theorem Catalogue.step (c : Catalogue s atKey ids) (t : Finset I) :
    Step s atKey ids t ↔ t.Nonempty ∧ t ⊆ ids.toFinset ∧ (plan atKey).Feasible t := by
  refine and_congr_right (fun active => and_congr_right (fun le => ?_))
  have sub : (chosen ids t).Sublist ids := List.filter_sublist
  have physical := sub.map atKey
  have live : chosen ids t ≠ [] := by
    intro empty
    have := members_of_chosen le
    rw [empty,List.toFinset_nil] at this
    exact active.ne_empty this.symm
  have made : (bagOf A ((chosen ids t).map atKey)).selection.made.Nodup :=
    List.Nodup.sublist (physical.flatMap fun m => m.selection.made) c.allocated
  rw [admitted_iff atKey c.fixed live (c.distinct.sublist sub)
    (fresh_sublist c.fresh physical) made,members_of_chosen le]
  exact and_iff_right (fun i inside => c.accepted i (sub.subset inside))

theorem Catalogue.maximal (c : Catalogue s atKey ids) (t : Finset I) :
    Maximal s atKey ids t ↔ t.Nonempty ∧ t ∈ (plan atKey).search ids.toFinset ∅ := by
  rw [Maximal,c.step,Plan.search_exact,Plan.maximal_iff]
  constructor
  · rintro ⟨⟨live,le,ok⟩,most⟩
    exact ⟨live,le,ok,fun u inc sub fit => most u inc
      ((c.step u).mpr ⟨live.mono inc,sub,fit⟩)⟩
  · rintro ⟨live,le,ok,most⟩
    refine ⟨⟨live,le,ok⟩,fun u inc step => ?_⟩
    obtain ⟨_,sub,fit⟩ := (c.step u).mp step
    exact most u inc sub fit

theorem Catalogue.every (c : Catalogue s atKey ids)
    (ok : (plan atKey).Feasible ids.toFinset) (t : Finset I) :
    Maximal s atKey ids t ↔ t.Nonempty ∧ t = ids.toFinset := by
  rw [c.maximal,Plan.search_exact,((plan atKey).independent ok).2]

theorem Catalogue.product {B : Type*} [DecidableEq B] (c : Catalogue s atKey ids)
    {key : I → B} (apart : (plan atKey).Separates ids.toFinset key) (t : Finset I) :
    Maximal s atKey ids t ↔ t.Nonempty ∧
      ∀ k, Plan.part key t k ∈ (plan atKey).search (Plan.part key ids.toFinset k) ∅ := by
  rw [c.maximal,Plan.split_maximal _ apart]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Cut
