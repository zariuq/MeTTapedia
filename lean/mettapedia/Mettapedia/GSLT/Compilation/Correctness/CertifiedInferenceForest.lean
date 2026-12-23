module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceAssignments

/-!
# Exact reconstruction at every premise position

The telescope uses dependent functions of premise positions. A
submitted proof uses an ordered list. Passing between the two retains
each child derivation, including its local assumption variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family

variable (f : Family) (offers : Offers) (n : Nat)

def Reached {q : f.Question} (d : f.Evidence q) : Prop :=
  ∃ p, Eligible offers n p ∧ f.replay q p = some d

theorem reached_iff {q : f.Question} (d : f.Evidence q) :
    f.Reached offers n d ↔ ∃ p ∈ f.search offers n q, f.replay q p = some d := by
  constructor
  · rintro ⟨p,small,yes⟩
    exact ⟨p,(f.search_iff ..).mpr ⟨small,Option.isSome_of_eq_some yes⟩,yes⟩
  · rintro ⟨p,seen,yes⟩
    exact ⟨p,((f.search_iff ..).mp seen).1,yes⟩

theorem forest_reached (qs : List f.Question) (ds : ∀ i, f.Evidence (qs.get i)) :
    (∃ ps, (∀ p ∈ ps, Eligible offers n p) ∧ f.forest qs ps = some ds) ↔
      ∀ i, f.Reached offers n (ds i) := by
  induction qs with
  | nil =>
    refine ⟨fun _ i => i.elim0,fun _ => ⟨[],by simp,?_⟩⟩
    rw [forest]
    exact congrArg some (funext fun i => i.elim0)
  | cons q qs ih =>
    constructor
    · rintro ⟨_|⟨p,ps⟩,small,yes⟩
      · contradiction
      rw [forest] at yes
      obtain ⟨d,seen,next⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp next
      obtain rfl := Option.some.inj eq
      obtain ⟨head,more⟩ := List.forall_mem_cons.mp small
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨p,head,seen⟩
      | succ j => exact (ih tail).mp ⟨ps,more,rest⟩ j
    · intro yes
      obtain ⟨p,head,seen⟩ := yes ⟨0,Nat.zero_lt_succ _⟩
      obtain ⟨ps,more,tail⟩ := (ih (fun i => ds i.succ)).mpr (fun i => yes i.succ)
      refine ⟨p :: ps,List.forall_mem_cons.mpr ⟨head,more⟩,?_⟩
      rw [forest]
      refine Option.bind_eq_some_iff.mpr ⟨_,seen,Option.bind_eq_some_iff.mpr ⟨_,tail,?_⟩⟩
      apply congrArg some
      funext i
      cases i using Fin.cases <;> rfl

variable {k : Nat} {goals : Fin k → f.Question}

def pack (d : ∀ i, f.Evidence (goals i)) (j : Fin (List.ofFn goals).length) :
    f.Evidence ((List.ofFn goals).get j) :=
  cast (congrArg f.Evidence (List.get_ofFn goals j).symm)
    (d (Fin.cast List.length_ofFn j))

theorem unpack_at (ds : ∀ j, f.Evidence ((List.ofFn goals).get j)) (i : Fin k) :
    HEq (f.unpack ds i) (ds ⟨i.val,by simp⟩) := by
  unfold unpack
  exact cast_heq _ _

theorem unpack_pack (ds : ∀ i, f.Evidence (goals i)) :
    f.unpack (f.pack ds) = ds := by
  funext i
  exact eq_of_heq ((f.unpack_at (f.pack ds) i).trans (cast_heq _ _))

theorem reached_cast {q r : f.Question} {d : f.Evidence q} {e : f.Evidence r}
    (same : q = r) (eq : HEq d e) :
    f.Reached offers n d ↔ f.Reached offers n e := by
  subst r
  cases eq_of_heq eq
  rfl

theorem unpack_reached (ds : ∀ i, f.Evidence (goals i)) :
    (∃ ps children, (∀ p ∈ ps, Eligible offers n p) ∧
        f.forest (List.ofFn goals) ps = some children ∧ f.unpack children = ds) ↔
      ∀ i, f.Reached offers n (ds i) := by
  constructor
  · rintro ⟨ps,children,small,seen,rfl⟩ i
    exact (f.reached_cast offers n (List.get_ofFn goals ⟨i.val,by simp⟩).symm
      (f.unpack_at children i)).mpr ((f.forest_reached ..).mp ⟨ps,small,seen⟩ _)
  · intro yes
    have indexed : ∀ i, f.Reached offers n (f.pack ds i) := by
      intro i
      exact (f.reached_cast offers n (List.get_ofFn goals i) (cast_heq _ _)).mpr (yes _)
    obtain ⟨ps,small,seen⟩ := (f.forest_reached offers n _ _).mpr indexed
    exact ⟨ps,_,small,seen,f.unpack_pack ds⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family
