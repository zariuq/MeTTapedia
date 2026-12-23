module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedBoundedUniversality
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptRanks

/-!
# Exact receipts for the bounded witness

The primitive witness retains the hidden argument as well as both
visible inputs. Verifying one bound cannot license the receipt for
another bound, even if both evaluations have already succeeded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded

open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ScopedSearch.Parameter (proof)
open Nat.Partrec (Code)

def condition :=
  Condition.mk [] (.holds .step) T T
    (triple (.fvar "x") (.fvar "y") (.fvar "t")) yes

def answer (x y : Pattern) := Answer.mk "accepted" [x,y]

variable (ws : List Witness)

def checking := installedSystem.supplied (ws,[],[])

def first : Fin (checking ws).rules.length := ⟨0,by change 0 < 1; decide⟩

theorem permitted (x y t : Pattern) :
    (checking ws).permitted (Family.assign (values x y t)) condition ↔
      Valid accepts x y t ∧ proof (triple x y t) ∈ ws := by
  let a := Family.assign (values x y t)
  have read : (checking ws).object.read condition.input (names condition.scope) a
      condition.left = some (triple x y t) :=
    (source_eq accepts _).trans (by rw [source,read_x,read_y,read_t]; rfl)
  have right : (checking ws).object.read condition.output (names condition.scope) a
      condition.right = some yes := rfl
  change (checking ws).permitted a condition ↔ _
  rw [Family.permitted,read,right]
  change (ws.any (fun w => (triple x y t).isWellScopedAt 0 && yes.isWellScopedAt 0 &&
      decide (checkStep (ScopedSearch.Parameter.accept accepts) stage.definition (triple x y t) w =
        some yes))) ↔ _
  simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    checkStep_eq_some_iff,primitive,show yes.isWellScopedAt 0 from rfl, and_true]
  simp [Valid,and_left_comm,and_comm]

theorem activated (x y t : Pattern) :
    ((checking ws).activate (question accepts x y) (first ws) (values x y t)).isSome ↔
      Valid accepts x y t ∧ proof (triple x y t) ∈ ws := by
  constructor
  · intro h
    obtain ⟨d,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,_,eq,holds⟩ := ((checking ws).activate_iff _ d).mp h
    rw [eq] at holds
    exact (permitted ws x y t).mp (holds condition List.mem_cons_self)
  · rintro ⟨ok,mem⟩
    refine Option.isSome_iff_exists.mpr ⟨instanceAt accepts ok,
      ((checking ws).activate_iff _ _).mpr ⟨rfl,?_,rfl,?_⟩⟩
    · obtain ⟨hx,hy,ht⟩ := (closed ..).mp ok.1
      exact List.forall_mem_cons.mpr ⟨hx,List.forall_mem_cons.mpr
        ⟨hy,List.forall_mem_singleton.mpr ht⟩⟩
    · intro c member
      change c ∈ [condition] at member
      obtain rfl := List.mem_singleton.mp member
      exact (permitted ws x y t).mpr ⟨ok,mem⟩

theorem can_replay (x y t : Pattern) :
    ((checking ws).replay (question accepts x y) (receipt x y t)).isSome ↔
      Valid accepts x y t ∧ proof (triple x y t) ∈ ws := by
  rw [← activated,receipt]
  erw [Family.replay]
  have yes : 0 < (checking ws).rules.length := (first ws).isLt
  rw [dite_eq_left yes]
  dsimp only [first]
  cases (checking ws).activate (question accepts x y) ⟨0,yes⟩ (values x y t) <;> rfl

theorem check_iff (x y t : Pattern) :
    (checking ws).check (receipt x y t) = some (answer x y) ↔
      Valid accepts x y t ∧ proof (triple x y t) ∈ ws := by
  rw [← can_replay]
  constructor
  · intro hit
    obtain ⟨i,idx,ok⟩ := (checking ws).lookup_label _ hit
    change some (⟨1,by change 1 < 2; decide⟩ : Fin (checking ws).headers.length) =
      some i at idx
    obtain rfl := Option.some.inj idx
    exact ok
  · intro hit
    exact (checking ws).discovered (j := ⟨⟨1,by change 1 < 2; decide⟩,[x,y]⟩) hit

def proposal (c x k : Nat) := receipt (numeral c) (numeral x) (numeral k)
def witness (c x k : Nat) := proof (triple (numeral c) (numeral x) (numeral k))
def reply (c x : Nat) := answer (numeral c) (numeral x)

theorem check_bound (c x k : Nat) :
    (checking ws).check (proposal c x k) = some (reply c x) ↔
      ((Denumerable.ofNat Code c).evaln k x).isSome ∧ witness c x k ∈ ws := by
  rw [proposal,reply,check_iff,valid]
  rfl

theorem witness_eq (c x i j : Nat) : witness c x i = witness c x j ↔ i = j := by
  constructor
  · intro h
    simp [witness,proof,ScopedSearch.Parameter.records,triple] at h
    simpa [height_numeral] using congrArg height h
  · rintro rfl
    rfl

theorem proposal_eq (c x i j : Nat) : proposal c x i = proposal c x j ↔ i = j := by
  constructor
  · intro h
    simp [proposal,receipt,values] at h
    simpa [height_numeral] using congrArg height h
  · rintro rfl
    rfl

theorem exact_bound (c x i j : Nat) :
    (checking [witness c x i]).check (proposal c x j) = some (reply c x) ↔
      ((Denumerable.ofNat Code c).evaln j x).isSome ∧ j = i := by
  rw [check_bound,List.mem_singleton,witness_eq]

theorem all_later (c x : Nat) :
    acceptsInput c x ↔ ∃ k, ∀ n ≥ k,
      (checking [witness c x n]).check (proposal c x n) = some (reply c x) := by
  rw [accepted_iff]
  constructor
  · intro h
    obtain ⟨v,seen⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k,done⟩ := Code.evaln_complete.mp seen
    exact ⟨k,fun n le => (exact_bound ..).mpr
      ⟨Option.isSome_iff_exists.mpr ⟨v,Code.evaln_mono le done⟩,rfl⟩⟩
  · rintro ⟨k,done⟩
    obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp ((exact_bound ..).mp (done k le_rfl)).1
    exact (Code.evaln_sound (x := v) hit).1

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded
