module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceRoutes

/-!
# Comparing selected proof occurrences

A receipt names a table position and a proof. Equality of answers
does not identify the proof. After extension there may be several
places to relocate the old proof. The list retains each occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

namespace Receipt

mutual
def same : Receipt → Receipt → Bool
  | .hyp i,.hyp j => i == j
  | .rule i xs ds,.rule j ys es => i == j && decide (xs = ys) && sameList ds es
  | _,_ => false

def sameList : List Receipt → List Receipt → Bool
  | [],[] => true
  | d :: ds,e :: es => same d e && sameList ds es
  | _,_ => false
end

mutual
theorem same_iff (p q : Receipt) : same p q ↔ p = q := by
  match p,q with
  | .hyp _,.hyp _ | .hyp _,.rule .. | .rule ..,.hyp _ => simp [same]
  | .rule i xs ds,.rule j ys es =>
    simp [same,sameList_iff ds es,and_assoc]
termination_by structural p

theorem sameList_iff (ps qs : List Receipt) : sameList ps qs ↔ ps = qs := by
  match ps,qs with
  | [],[] | [],_::_ | _::_,[] => simp [sameList]
  | d :: ds,e :: es => simp [sameList,same_iff d e,sameList_iff ds es]
termination_by structural ps
end

end Receipt

namespace Family

variable (f : Family) (ps : List Receipt) (a : Answer) (p : Receipt) (i : Nat)

/-- Check the claimed position, the complete tree and the output
against the live family. -/
def cites (o : Origin) : Bool :=
  (ps[o.position]?).any fun d => d.same o.receipt && decide (f.check d = some a)

theorem cites_iff (o : Origin) :
    f.cites ps a o ↔ ps[o.position]? = some o.receipt ∧ f.check o.receipt = some a := by
  unfold cites
  cases ps[o.position]? <;> simp [Receipt.same_iff]
  intro eq
  rw [eq]

theorem cites_row (o : Origin) :
    f.cites ps a o ↔ (Row.mk a o) ∈ f.rows ps := by
  rw [cites_iff,rows_iff]

def locations : List Nat :=
  (f.rows ps).filterMap fun r =>
    if decide (r.toAnswer = a) && r.origin.receipt.same p then some r.origin.position else none

theorem location_iff :
    i ∈ f.locations ps a p ↔ f.cites ps a ⟨i,p⟩ := by
  rw [locations,List.mem_filterMap,cites_row]
  constructor
  · rintro ⟨⟨b,j,q⟩,inside,ok⟩
    split at ok
    · rename_i h
      obtain ⟨same,proof⟩ := Bool.and_eq_true_iff.mp h
      obtain rfl : b = a := of_decide_eq_true same
      obtain rfl : q = p := (Receipt.same_iff _ _).mp proof
      obtain rfl : j = i := Option.some.inj ok
      exact inside
    · contradiction
  · exact fun h => ⟨⟨a,i,p⟩,h,by simp [Receipt.same_iff]⟩

end Family

variable {m : Change} {A B : Family} {ps qs : List Receipt} {a : Answer} {o : Origin}

theorem Carries.cites (all : Carries m A B ps) (chosen : A.cites ps a o) :
    B.cites (ps.map m.send) (m.answer a) (m.origin o) := by
  obtain ⟨found,ok⟩ := (A.cites_iff ..).mp chosen
  obtain ⟨b,seen,moved⟩ := (all _ (List.mem_of_getElem? found)).output
  obtain rfl := Option.some.inj (ok.symm.trans seen)
  exact (B.cites_iff ..).mpr ⟨by simp [Change.origin,List.getElem?_map,found],moved⟩

theorem Carries.relocate (all : Carries m A B ps) (chosen : A.cites ps a o)
    (growth : ps.map m.send ⊆ qs) :
    ∃ i, i ∈ B.locations qs (m.answer a) (m.send o.receipt) := by
  obtain ⟨found,ok⟩ := (B.cites_iff ..).mp (all.cites chosen)
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp (growth (List.mem_of_getElem? found))
  exact ⟨i,(B.location_iff ..).mpr ((B.cites_iff ..).mpr ⟨atIndex,ok⟩)⟩

theorem Carries.append (all : Carries m A B ps) (chosen : A.cites ps a o)
    (growth : ps.map m.send <+: qs) :
    B.cites qs (m.answer a) (m.origin o) :=
  (B.cites_row ..).mpr (B.retains growth ((B.cites_row ..).mp (all.cites chosen)))

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
