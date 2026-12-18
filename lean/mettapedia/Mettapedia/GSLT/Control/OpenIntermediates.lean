module

public import Mettapedia.GSLT.Control.OperatorTemplates

/-!
# Opening and reclosing intermediate terms of a finite path

Opening a binder vacates a block of indices. A term taken part way
through a path can be put back under the binder if that block is
still vacant. Indices above the block may refer to an arbitrary
ambient context. Successful lowering detects exactly the required
property.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax Substitution
open LanguageDef.NamedFreeContext (closeNames openNames)

def Vacant (d n : Nat) (x : Pattern) := (lowerBVars? d n x).isSome = true

namespace Vacant

variable {x : Pattern} {d n : Nat}

theorem zero (x : Pattern) : Vacant d 0 x := by
  unfold Vacant
  have none := lowerBVars?_liftBVars d 0 x
  rw [liftBVars_zero] at none
  exact Option.isSome_iff_exists.mpr ⟨_,none⟩

theorem image (h : Vacant d n x) (f : Action) : Vacant d n (term f x) := by
  obtain ⟨y,read⟩ := Option.isSome_iff_exists.mp h
  rw [← liftBVars_of_lowerBVars? read,shift]
  exact Option.isSome_iff_exists.mpr ⟨_,lowerBVars?_liftBVars _ _ _⟩

theorem list (xs : List Pattern) :
    (lowerBVarsList? d n xs).isSome ↔ ∀ x ∈ xs, Vacant d n x := by
  induction xs with
  | nil => simp [lowerBVarsList?]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih,lowerBVarsList?]
    unfold Vacant
    cases lowerBVars? d n x <;> simp

@[simp] theorem apply_iff (c : String) (xs : List Pattern) :
    Vacant d n (.apply c xs) ↔ ∀ x ∈ xs, Vacant d n x := by
  rw [← list]
  simp only [Vacant,lowerBVars?,Option.isSome_map]

@[simp] theorem collection_iff (k : CollType) (xs : List Pattern) (tail : Option String) :
    Vacant d n (.collection k xs tail) ↔ ∀ x ∈ xs, Vacant d n x := by
  rw [← list]
  simp only [Vacant,lowerBVars?,Option.isSome_map]

@[simp] theorem lambda_iff (nm : Option String) (t : Pattern) :
    Vacant d n (.lambda nm t) ↔ Vacant (d+1) n t := by simp [Vacant,lowerBVars?]

@[simp] theorem multi_iff (m : Nat) (ns : List String) (t : Pattern) :
    Vacant d n (.multiLambda m ns t) ↔ Vacant (d+m) n t := by simp [Vacant,lowerBVars?]

@[simp] theorem subst_iff (t u : Pattern) :
    Vacant d n (.subst t u) ↔ Vacant (d+1) n t ∧ Vacant d n u := by
  unfold Vacant
  rw [lowerBVars?]
  cases lowerBVars? (d+1) n t <;> simp

@[simp] theorem var_iff (i : Nat) :
    Vacant d n (.bvar i) ↔ i < d ∨ d+n ≤ i := by
  unfold Vacant
  rw [lowerBVars?]
  split <;> (try split) <;> simp <;> omega

theorem opened (name : String) (h : Vacant (d+1) n x) :
    Vacant d (n+1) (openBVar d (.fvar name) x) := by
  induction x using Pattern.inductionOn generalizing d with
  | hbvar i =>
    rw [openBVar]
    split
    · rfl
    · rename_i ne
      rw [var_iff] at h ⊢
      simp only [beq_iff_eq] at ne
      omega
  | hfvar => rw [openBVar];rfl
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [openBVar,apply_iff,collection_iff,List.forall_mem_map] at h ⊢
    exact fun x mem => ih x mem (h x mem)
  | hlambda _ _ ih => simpa only [openBVar,lambda_iff] using ih (d := d+1) (lambda_iff _ _ |>.mp h)
  | hmultiLambda k ns u ih =>
    simp only [openBVar,multi_iff] at h ⊢
    apply ih
    simpa only [Nat.add_right_comm d k 1] using h
  | hsubst _ _ a b =>
    simp only [openBVar,subst_iff] at h ⊢
    exact ⟨a h.1,b h.2⟩

theorem closed (name : String) (h : Vacant d (n+1) x) :
    Vacant (d+1) n (closeFVar d name x) ∧ openBVar d (.fvar name) (closeFVar d name x) = x := by
  induction x using Pattern.inductionOn generalizing d with
  | hbvar i =>
    rw [var_iff] at h
    simp [openBVar,closeFVar,var_iff,show i ≠ d by omega]
    omega
  | hfvar v =>
    simp only [closeFVar]
    split
    · rename_i equal
      obtain rfl := beq_iff_eq.mp equal
      simp [openBVar]
    · rw [openBVar]; exact ⟨rfl,rfl⟩
  | happly c xs ih | hcollection c xs _ ih =>
    simp only [openBVar,closeFVar,apply_iff,collection_iff,List.forall_mem_map,List.map_map] at h ⊢
    have same : xs.map (openBVar d (.fvar name) ∘ closeFVar d name) = xs := by
      exact (List.map_congr_left (g := id) fun x mem => (ih x mem (h x mem)).2).trans
        (List.map_id _)
    rw [same]
    exact ⟨fun x mem => (ih x mem (h x mem)).1,rfl⟩
  | hlambda _ _ ih =>
    obtain ⟨ok,same⟩ := ih (d := d+1) ((lambda_iff _ _).mp h)
    simp only [closeFVar,openBVar,lambda_iff,ok,same,and_self]
  | hmultiLambda k _ _ ih =>
    obtain ⟨ok,same⟩ := ih (d := d+k) ((multi_iff _ _ _).mp h)
    rw [Nat.add_right_comm] at ok
    simp only [closeFVar,openBVar,multi_iff,ok,same,and_self]
  | hsubst _ _ a b =>
    obtain ⟨s,t⟩ := (subst_iff _ _).mp h
    obtain ⟨left,hl⟩ := a s
    obtain ⟨right,hr⟩ := b t
    simp only [closeFVar,openBVar,subst_iff,left,right,hl,hr,and_self]

theorem opening (names : List String) (h : Vacant (d+names.length) n x) :
    Vacant d (n+names.length) (openNames d names x) := by
  induction names generalizing d with
  | nil => exact h
  | cons name xs ih =>
    simp only [List.length_cons] at h ⊢
    rw [openNames]
    apply opened
    apply ih
    simpa only [Nat.add_assoc,Nat.add_comm 1] using h

theorem closing (names : List String) (h : Vacant d (n+names.length) x) :
    Vacant (d+names.length) n (closeNames d names x) ∧ openNames d names (closeNames d names x) = x := by
  induction names generalizing x d with
  | nil => exact ⟨h,rfl⟩
  | cons name xs ih =>
    obtain ⟨ok,same⟩ := closed (n := n+xs.length) name (by simpa [Nat.add_assoc] using h)
    obtain ⟨here,back⟩ := ih ok
    rw [Nat.add_right_comm] at here
    simp only [closeNames,openNames,back,same,List.length_cons,← Nat.add_assoc,here,and_self]

#print axioms opening
#print axioms closing

end Vacant
end Mettapedia.GSLT.Control.OperatorTemplates
