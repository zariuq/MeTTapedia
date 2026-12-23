module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceSearch

/-!
# Discovery and independent replay of a requested judgment

Each result of search answers the original request when interpreted
again from its declaration. Names and arities are validated through
the declaration occurrence selected by the conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (Instance readCall declIndex)

variable (f : Family) {q : f.Question} {p : Receipt}

theorem activation {i : Fin f.rules.length} {args : Values}
    {d : Instance f.object f.headers (f.rules.get i) q.concl}
    (used : f.activate q i args = some d) : d.assign = assign args := by
  simp only [activate] at used
  repeat' first | split at used | contradiction
  cases used
  rfl

theorem concluded {j : f.J} (ok : (f.replay (f.root j) p).isSome) :
    f.conclude p = some j := by
  cases p with
  | hyp n => cases n <;> contradiction
  | rule i args kids =>
    rw [replay] at ok
    split at ok
    · rename_i bound
      obtain ⟨_,result⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨inst,read,_⟩ := Option.bind_eq_some_iff.mp result
      have typed := inst.concl
      have shown := f.activation read
      rw [shown] at typed
      simp only [conclude,List.getElem?_eq_getElem bound,Option.bind_eq_bind,Option.bind_some]
      exact typed
    · contradiction

theorem discovered {j : f.J} (ok : (f.replay (f.root j) p).isSome) :
    f.check p = some (f.row j) := by
  obtain ⟨e,hit⟩ := Option.isSome_iff_exists.mp ok
  exact (f.check_iff _ _).mpr ⟨j,e,f.concluded ok,hit,rfl⟩

theorem check_root (p : Receipt) (a : Answer) :
    f.check p = some a ↔
      ∃ j, f.row j = a ∧ (f.replay (f.root j) p).isSome := by
  constructor
  · intro h
    obtain ⟨j,d,_,yes,eq⟩ := (f.check_iff _ _).mp h
    exact ⟨j,eq,Option.isSome_of_eq_some yes⟩
  · rintro ⟨j,rfl,yes⟩
    exact f.discovered yes

def query (offers : Offers) (depth : Nat) (a : Answer) :=
  match declIndex f.headers a.head with
  | none => []
  | some i => f.search offers depth (f.root (i,a.tuple))

theorem index_name {hs : List Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Declaration}
    {key : String} {i : Fin hs.length} (h : declIndex hs key = some i) :
    (hs.get i).name = key := by
  induction hs with
  | nil => contradiction
  | cons a xs ih =>
    rw [declIndex] at h
    split at h
    · rename_i yes
      obtain rfl := Option.some.inj h
      exact yes
    · obtain ⟨j,head,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih head

theorem lookup_label {a : Answer} (p : Receipt) (ok : f.check p = some a) :
    ∃ i, declIndex f.headers a.head = some i ∧ (f.replay (f.root (i,a.tuple)) p).isSome := by
  obtain ⟨⟨i,args⟩,d,out,accepted,rfl⟩ := (f.check_iff _ _).mp ok
  refine ⟨i,?_,Option.isSome_of_eq_some accepted⟩
  cases p with
  | hyp => contradiction
  | rule n vs cs =>
    obtain ⟨r,_,done⟩ := Option.bind_eq_some_iff.mp out
    unfold readCall at done
    obtain ⟨k,read,next⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp only [row,index_name read,read]

theorem discover_iff (offers : Offers) (depth : Nat) (p : Receipt) (a : Answer) :
    p ∈ f.query offers depth a ↔ Eligible offers depth p ∧ f.check p = some a := by
  unfold query
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i i found
      obtain ⟨small,replayed⟩ := (f.search_iff ..).mp h
      have yes := f.discovered replayed
      exact ⟨small,by simpa only [row,index_name found] using yes⟩
  · rintro ⟨small,h⟩
    obtain ⟨i,found,replayed⟩ := f.lookup_label p h
    rw [found]
    exact (f.search_iff ..).mpr ⟨small,replayed⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family
