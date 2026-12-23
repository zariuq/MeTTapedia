module

public import Mettapedia.Machines.BinderImages
public import Mettapedia.Machines.BindingTreeOpening

/-!
# Image comparison on signature-indexed Transform binding trees

One call to the observer reads an operator and the binder count on
each of its fields. The comparison machine can inspect its two images
without interning either. Replacing an index opens its argument under
the accumulated binders. Any remaining outer indices move inwards.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Images

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Machines.ImageAgreement
open Mettapedia.Machines.ImageAgreement.Binders

variable {H : Type}

private theorem field_induction {motive : Fields H → Prop}
    (nil : motive .nil)
    (cons : ∀ k t tail, motive tail → motive (.cons k t tail)) : ∀ xs, motive xs
  | .nil => nil
  | .cons k t tail => cons k t tail (field_induction nil cons tail)

def fields : Fields H → List (Nat × Term H)
  | .nil => []
  | .cons k t rest => (k,t) :: fields rest

def look : Term H → Form H (Term H)
  | .idx i => .index i
  | .node h fs => .op h (fields fs)

theorem fields_injective : Function.Injective (fields (H := H)) := by
  intro xs ys
  induction xs using field_induction generalizing ys with
  | nil => cases ys <;> simp [fields]
  | cons k t more ih =>
    cases ys with
    | nil => simp [fields]
    | cons l s rest =>
      simp only [fields,List.cons.injEq,Prod.mk.injEq]
      rintro ⟨⟨rfl,rfl⟩,eq⟩
      rw [ih eq]

theorem distinct : Function.Injective (look (H := H)) := by
  intro x y
  cases x <;> cases y <;> simp [look,fields_injective.eq_iff]

mutual
  def count : Term H → Nat
    | .idx _ => 1
    | .node _ fs => countFields fs + 1
  def countFields : Fields H → Nat
    | .nil => 0
    | .cons _ t rest => count t + countFields rest
end

theorem smaller (x : Term H) : ((look x).outer.children.map count).sum < count x := by
  have sum (xs : Fields H) : ((fields xs).map Prod.snd |>.map count).sum = countFields xs := by
    induction xs using field_induction with
    | nil => rfl
    | cons k t rest ih =>
      rw [fields,List.map_cons,List.map_cons,List.sum_cons,ih,countFields]
  cases x with
  | idx => exact Nat.zero_lt_succ _
  | node h fs =>
    change ((fields fs).map Prod.snd |>.map count).sum < countFields fs + 1
    rw [sum]
    exact Nat.lt_succ_self _

def read : Binders.View (Term H) → Term H
  | ⟨.apply args,d,t⟩ => fill args d t
  | ⟨.lift k,d,t⟩ => Term.lift d k t

private theorem next (how : Action (Term H)) (d : Nat) (h : H) (fs : Fields H) :
    (descend how d h (fields fs)).read read =
      (look (read ⟨how,d,.node h fs⟩)).outer := by
  have rise (k : Nat) : fields (Term.Fields.lift d k fs) =
      (fields fs).map (fun (n,t) => (n,Term.lift (d+n) k t)) := by
    induction fs using field_induction with
    | nil => rfl
    | cons n t more ih => simp only [Term.Fields.lift,fields,ih,List.map_cons]
  have put (args : List (Term H)) :
      fields (substituteFields (underBinders d (slots args)) fs) =
      (fields fs).map (fun (n,t) => (n,fill args (d+n) t)) := by
    clear rise
    induction fs using field_induction with
    | nil => rfl
    | cons n t more ih =>
      rw [substitute_fields_cons,Abstraction.under_add,fields,ih,fields,List.map_cons]
      rfl
  cases how with
  | lift k =>
    simp [descend,Layer.read,read,Term.lift,look,Form.outer,rise,Function.comp_def]
  | apply args =>
    simp [descend,Layer.read,read,fill,substitute_node,look,Form.outer,put,Function.comp_def]

theorem shifted_read (e : Term H) (n d : Nat) :
    (shifted n d (look e)).read read = (look (Term.lift d n e)).outer := by
  cases e with
  | idx i =>
    by_cases small : i < d <;> simp [look,shifted,Layer.read,Term.lift,Form.outer,small]
  | node h fs => exact next (.lift n) d h fs

theorem exposed (v : Binders.View (Term H)) :
    (expose look v).read read = (look (read v)).outer := by
  obtain ⟨how,d,e⟩ := v
  cases how with
  | lift n => exact shifted_read e n d
  | apply args =>
    cases e with
    | node h fs => exact next (.apply args) d h fs
    | idx i =>
      simp only [expose,read,fill,Term.substituteMany_idx,underBinders_eq,look]
      split
      · rfl
      · rename_i outer
        rw [slots]
        cases selected : args[i-d]? with
        | some a => exact shifted_read a d 0
        | none =>
          have past := List.getElem?_eq_none_iff.mp selected
          simp [Term.lift,Layer.read,Form.outer]
          omega

mutual
  theorem lift_id (d : Nat) : ∀ t : Term H, Term.lift d 0 t = t
    | .idx i => by simp [Term.lift]
    | .node _ fs => by rw [Term.lift,liftFields_id]
  theorem liftFields_id (d : Nat) : ∀ fs : Fields H, Term.Fields.lift d 0 fs = fs
    | .nil => rfl
    | .cons _ _ _ => by rw [Term.Fields.lift,lift_id,liftFields_id]
end

def fixed : Binders.View (Term H) → Bool
  | ⟨.apply args,d,t⟩ => args.isEmpty || Term.supportedAt d t
  | ⟨.lift k,d,t⟩ => k == 0 || Term.supportedAt d t

theorem unchanged (v : Binders.View (Term H)) (ok : fixed v = true) : read v = v.term := by
  obtain ⟨how,d,e⟩ := v
  cases how with
  | lift k =>
    rcases (by simpa [fixed] using ok : k = 0 ∨ Term.supportedAt d e = true) with rfl | yes
    · exact lift_id _ _
    · exact Term.lift_of_supported _ _ _ yes
  | apply args =>
    rcases (by simpa [fixed] using ok : args = [] ∨ Term.supportedAt d e = true) with rfl | yes
    · have eq : underBinders d (slots ([] : List (Term H))) = Term.idx := by
        funext i
        rw [underBinders_eq]
        split
        · rfl
        · rename_i outside
          simp [slots,Term.lift,Nat.sub_add_cancel (Nat.le_of_not_gt outside)]
      rw [read,fill,eq,Term.substituteMany_ids]
    · rw [read,fill,Term.substituteMany_congr_scoped (τ := Term.idx)
        (by intro i lt; rw [underBinders_eq,ite_eq_left lt]) _ yes,Term.substituteMany_ids]

variable [DecidableEq H]

def description : Presentation (Term H) H :=
  ⟨look,distinct,read,exposed,count,smaller,(fun a b => decide (a = b)),
    (by intros; simp),fixed,unchanged⟩

def same (a b : Term H) := decide (SingleSort.encode a = SingleSort.encode b)

theorem same_iff (a b : Term H) : same a b = true ↔ a = b := by
  simp [same,SingleSort.encode_injective.eq_iff]

def machine := (description (H := H)).machine same (fun a b h => (same_iff a b).mp h)

theorem decision (x y : Term H) (σ τ : Array (Term H)) (limit : Nat) :
    machine.compareWith same limit (Binders.start x σ) (Binders.start y τ) = true ↔
      fill σ.toList.reverse 0 x = fill τ.toList.reverse 0 y := by
  rw [Machine.compareWith_eq _ _ (fun t => (same_iff t t).mpr rfl),same_iff]
  rfl

end Mettapedia.Machines.Delayed.BindingTrees.Images
