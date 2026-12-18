module

public import Mettapedia.GSLT.Compilation.Correctness.RelativeReplay
public import Mettapedia.GSLT.Compilation.Correctness.DependentInference

/-!
# Replay of dependent sequents relative to other sequents

The external premises are entire requests including their own local
assumptions. All premises are checked for formation, even if a proof
never cites them. A local hypothesis remains a separate inference
inside its own scope. The replay algorithm uses the same book and
instructions as in a closed proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public

open Hosting.Premises
open ReturnReplay (Results relative)

section Raw

variable (L : Language) (hs : List (Request L.judgments))

def inputs : Results (Request L.judgments) Unit :=
  (hs.map fun q => (q,())).toArray

theorem member (q : Request L.judgments) :
    (∃ i : Nat, (inputs L hs)[i]? = some (q,())) ↔ q ∈ hs := by
  simp [inputs, List.getElem?_eq_some_iff, List.mem_iff_getElem]

abbrev consequence := relative (machine L) (inputs L hs)

theorem derivation (well : ∀ q ∈ hs, Valid L.entry q.guards) (q : Request L.judgments) :
    (consequence L hs).leastModel q () ↔ OpenProof L (· ∈ hs) q := by
  constructor
  · intro h
    let ready : Inputs L.judgments := fun goal _ => OpenProof L (· ∈ hs) goal
    refine (consequence L hs).leastModel_le (answers := ready) ?_ q () h
    rintro goal ⟨⟩ ⟨opt,b,entry,ok⟩
    cases opt with
    | none =>
      obtain ⟨i,⟨⟩,seen,_⟩ := entry
      have m := (member L hs goal).mp ⟨i,seen⟩
      exact OpenProof.premise goal m (well goal m)
    | some id =>
      obtain ⟨rfl,cert,rfl⟩ := entry
      obtain ⟨ok,children⟩ := (instructions_iff L.entry ready (activate L id).obligations).mp
        ⟨cert,ok⟩
      cases id with
      | hypothesis Γ us i => exact OpenProof.hypothesis Γ us _ (List.get_mem us i) ok
      | rule i Γ us σ => exact OpenProof.rule i Γ us σ ok children
  · let answers := (consequence L hs).leastModel
    have one (id : Citation L) (valid : Valid L.entry (activate L id).obligations.checks)
        (children : ∀ q ∈ (activate L id).obligations.children, answers q ()) :
        (consequence L hs).leastModel (activate L id).result () := by
      obtain ⟨cert,ok⟩ := (instructions_iff L.entry answers
        (activate L id).obligations).mpr ⟨valid,children⟩
      rw [← CallReturn.Program.consequence_leastModel]
      exact ⟨some id,_,⟨rfl,cert,rfl⟩,ok⟩
    intro h
    induction h with
    | premise x m _ =>
      obtain ⟨i,present⟩ := (member L hs x).mpr m
      exact ((consequence L hs).leastModel_iff_derivable x ()).mpr
        (ReturnReplay.assumed (machine L) (inputs L hs) present)
    | hypothesis Γ us j m ok =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
      exact one (.hypothesis Γ us i) ok (fun _ m => by cases m)
    | rule i Γ us σ ok _ ih => exact one (.rule i Γ us σ) ok ih

theorem review_open (well : ∀ q ∈ hs, Valid L.entry q.guards) (q : Request L.judgments) :
    (∃ log, review L (inputs L hs) q log) ↔ OpenProof L (· ∈ hs) q := by
  rw [← derivation L hs well]
  refine Iff.trans ?_ ((complete L).relative_answer (inputs L hs)
    (fun _ _ h => of_decide_eq_true h) (fun _ _ => 1) q ())
  apply exists_congr
  intro log
  constructor
  · intro ok
    unfold review at ok
    split at ok
    · rename_i result
      exact ⟨_,result⟩
    · contradiction
  · rintro ⟨t,h⟩
    simp [review,h]

def requirements := L.declarations ++ hs.flatMap Request.guards

theorem required :
    Valid L.entry (requirements L hs) ↔ Formed L ∧ ∀ q ∈ hs, Valid L.entry q.guards := by
  rw [requirements,valid_append,← verified,replay_iff]
  simp only [Valid,List.forall_mem_flatMap]

abbrev Witness := Receipts (requirements L hs) × Record L

def relativeCheck (q : Request L.judgments) (w : Witness L hs) :=
  replay L.entry (requirements L hs) w.1 && review L (inputs L hs) q w.2

theorem relativeCheck_iff (q : Request L.judgments) :
    (∃ w, relativeCheck L hs q w) ↔ Formed L ∧
      (∀ j ∈ hs, Valid L.entry j.guards) ∧ OpenProof L (· ∈ hs) q := by
  constructor
  · rintro ⟨⟨p,r⟩,ok⟩
    obtain ⟨seen,checked⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨formed,well⟩ := (required L hs).mp ((replay_iff _ _).mp ⟨p,seen⟩)
    exact ⟨formed,well,(review_open L hs well q).mp ⟨r,checked⟩⟩
  · rintro ⟨formed,well,proof⟩
    obtain ⟨p,seen⟩ := (replay_iff _ _).mpr ((required L hs).mpr ⟨formed,well⟩)
    obtain ⟨r,checked⟩ := (review_open L hs well q).mpr proof
    exact ⟨(p,r),Bool.and_eq_true_iff.mpr ⟨seen,checked⟩⟩

end Raw

theorem relative_iff (A : Stage) (hs : List (Fact A.language)) (x : Fact A.language) :
    (∃ w, relativeCheck A.language (hs.map Subtype.val) x.val w) ↔
      (systems.obj A).Derives (· ∈ hs) x := by
  have well : ∀ j ∈ hs.map Subtype.val, Valid A.language.entry j.guards := by
    intro j m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact y.property
  have same : leaves A.language (· ∈ hs) = (· ∈ hs.map Subtype.val) := by
    funext j
    apply propext
    constructor
    · rintro ⟨h,m⟩
      exact List.mem_map.mpr ⟨_,m,rfl⟩
    · intro m
      obtain ⟨⟨_,ok⟩,mem,rfl⟩ := List.mem_map.mp m
      exact ⟨ok,mem⟩
  rw [relativeCheck_iff,and_iff_right A.checked,and_iff_right well,← same]
  exact (open_iff A.language _ x).symm

#print axioms relativeCheck_iff
#print axioms relative_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public
