module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedBoundedReceipts
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTrialCodes

/-!
# Multiple witnesses of the same accepted input

The two proof keys differ only in the hidden evaluation bound.
A rejected submission still consumes its position in the proposed
batch. The first key occurs twice and the second occurs between them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded

open Nat.Partrec (Code)

def both (c x i j : Nat) := checking [witness c x i,witness c x j]

def batch (c x i j : Nat) : List Receipt :=
  [.hyp 0,proposal c x i,proposal c x j,proposal c x i]

def idAt (c x k : Nat) : Key := (reply c x,proposal c x k)

def entryAt (c x k pos : Nat) : Row := ⟨reply c x,⟨pos,proposal c x k⟩⟩

theorem positions {c x i j : Nat}
    (hi : ((Denumerable.ofNat Code c).evaln i x).isSome)
    (hj : ((Denumerable.ofNat Code c).evaln j x).isSome) (diff : i ≠ j) :
    let f := both c x i j
    let ps := batch c x i j
    f.rows ps = [entryAt c x i 1,entryAt c x j 2,entryAt c x i 3] ∧
    (f.provider ps).tuples "accepted" [] =
      [[numeral c,numeral x],[numeral c,numeral x],[numeral c,numeral x]] ∧
    f.positions ps (idAt c x i) = [1,3] ∧ f.positions ps (idAt c x j) = [2] ∧
    f.fetch ps (idAt c x i,1) = some 3 ∧
    ¬ f.cites ps (reply c x) ⟨2,proposal c x i⟩ ∧
    ¬ f.cites ps (reply c x) ⟨1,proposal c x j⟩ := by
  let f := both c x i j
  let ps := batch c x i j
  have yes : f.check (proposal c x i) = some (reply c x) :=
    (check_bound ..).mpr ⟨hi,List.mem_cons_self⟩
  have again : f.check (proposal c x j) = some (reply c x) :=
    (check_bound ..).mpr ⟨hj,List.mem_cons_of_mem _ List.mem_cons_self⟩
  have failed : f.check (.hyp 0) = none := rfl
  have rows : f.rows ps = [entryAt c x i 1,entryAt c x j 2,entryAt c x i 3] := by
    simp only [Family.rows,ps,batch,List.zipIdx_cons,List.zipIdx_nil,List.filterMap_cons,
      yes,again,failed]
    rfl
  have left : f.positions ps (idAt c x i) = [1,3] := by
    rw [Family.positions_key,rows]
    simp [entryAt,key,idAt,proposal_eq,Ne.symm diff]
  have right : f.positions ps (idAt c x j) = [2] := by
    rw [Family.positions_key,rows]
    simp [entryAt,key,idAt,proposal_eq,diff]
  refine ⟨rows,?_,left,right,?_,?_,?_⟩
  · change (f.table ps "accepted").map (·.tuple) = _
    rw [Family.table,rows]
    rfl
  · change (f.positions ps (idAt c x i))[1]? = _
    rw [left]
    rfl
  · rw [Family.cites_iff]
    exact fun h => diff.symm ((proposal_eq ..).mp (Option.some.inj h.1))
  · rw [Family.cites_iff]
    exact fun h => diff ((proposal_eq ..).mp (Option.some.inj h.1))

theorem alternatives (c x : Nat) :
    acceptsInput c x ↔ ∃ k, ∀ i ≥ k, ∀ j > i,
      (both c x i j).positions (batch c x i j) (idAt c x i) = [1,3] ∧
      (both c x i j).positions (batch c x i j) (idAt c x j) = [2] ∧
      (checking [witness c x i]).check (proposal c x j) ≠ some (reply c x) := by
  constructor
  · intro ok
    obtain ⟨k,done⟩ := (all_later ..).mp ok
    refine ⟨k,fun i hi j hj => ?_⟩
    have one := ((exact_bound ..).mp (done i hi)).1
    have two := ((exact_bound ..).mp (done j (by omega))).1
    have read := (positions one two (Nat.ne_of_lt hj)).2.2
    exact ⟨read.1,read.2.1,fun h => (Nat.ne_of_gt hj) ((exact_bound ..).mp h).2⟩
  · rintro ⟨k,done⟩
    have first := (done k le_rfl (k+1) (Nat.lt_succ_self _)).1
    have member : 1 ∈ (both c x k (k+1)).locations (batch c x k (k+1))
        (reply c x) (proposal c x k) := by
      change 1 ∈ (both c x k (k+1)).positions _ (idAt c x k)
      rw [first]
      simp
    have cited := (Family.location_iff ..).mp member
    have ok := ((check_bound ..).mp ((Family.cites_iff ..).mp cited).2).1
    exact (provable_iff ..).mpr ⟨numeral k,(valid ..).mpr ok⟩

theorem sample :
    let c := Encodable.encode Code.zero
    let f := both c 0 1 2
    let ps := batch c 0 1 2
    f.positions ps (idAt c 0 1) = [1,3] ∧ f.positions ps (idAt c 0 2) = [2] ∧
    (checking [witness c 0 1]).check (proposal c 0 2) ≠ some (reply c 0) ∧
    (checking [witness c 0 0]).check (proposal c 0 0) ≠ some (reply c 0) := by
  have h (k : Nat) : ((Denumerable.ofNat Code (Encodable.encode Code.zero)).evaln (k+1) 0).isSome := by
    simp [Code.evaln]
  have p := (positions (h 0) (h 1) (by decide)).2.2
  exact ⟨p.1,p.2.1,fun hit => absurd ((exact_bound ..).mp hit).2 (by decide),
    fun hit => by
      have impossible := ((exact_bound ..).mp hit).1
      simp [Code.evaln] at impossible⟩

open Mettapedia.Computability CodeComputable
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

theorem no_trial_cutoff :
    ¬ ∃ bound : Nat × Nat → Nat, CodeComputable bound ∧
      ∀ c x, acceptsInput c x → installedSystem.succeeds (bound (c,x)) (request c x) := by
  rintro ⟨bound,effective,complete⟩
  have input : CodeComputable fun z : Nat × Nat =>
      Numeric.goal (base accepts) (request z.1 z.2) :=
    pair (const 0) (pair list_nil (pair (const 1) (list_cons (numeral_computable.comp fst)
      (list_cons (numeral_computable.comp snd) list_nil))))
  have listed := (Numeric.succeeds_computable (family := fun _ : Nat => installedSystem)
    (question := request) (tuples.comp snd) (const _) (const _) (const _) input).comp
      (pair effective CodeComputable.id)
  exact undecidable ((Numeric.decides listed).of_iff fun c x =>
    ⟨fun hit => (installedSystem.semidecision _).mp ⟨_,hit⟩,complete c x⟩)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded
