module

public import Mettapedia.Languages.MM0.Formats.MMB.Machine

/-! A successful MMB proof command keeps every existing heap cell at its
allocation address. This is the invariant needed to cite its first publication. -/

@[expose] public section
namespace Mettapedia.Languages.MM0.Formats.MMB

private theorem popHeap {s u : State} {e : Nat} (h : s.popExpr = some (e,u)) :
    u.heap = s.heap := by simpa only using congrArg State.heap (State.popExpr_keeps_state s u e h)

private theorem popsHeap {s u : State} {es : List Nat} {n : Nat}
    (h : s.popExprs n = some (es,u)) : u.heap = s.heap := by
  simpa only using congrArg State.heap (State.popExprs_keeps_state s u n es h)

/-- Exactly the saving commands, new variables, and hypotheses allocate
a heap cell. Stack changes alone cannot invalidate a prior reference. -/
def ProofCmd.heapGrowth : ProofCmd → Nat
  | .termSave _ | .thmSave _ | .dummy _ | .hyp | .save | .convSave => 1
  | _ => 0

private theorem termGrowth {t m s i save u} (h : stepTerm t m s i save = some u) :
    ∃ tail, u.heap = s.heap ++ tail ∧ tail.length = (if save then 1 else 0) := by
  unfold stepTerm at h
  obtain ⟨entry,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨es,popped⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts,_,h⟩ := Option.bind_eq_some_iff.mp h
  have heap := popsHeap hp
  split at h <;> try contradiction
  cases save <;> cases h
  · exact ⟨[],by simpa [State.push,State.alloc] using heap,rfl⟩
  · exact ⟨[.expr popped.store.length],by simp [State.push,heap],rfl⟩

private theorem thmGrowth {t s i save u} (h : stepThm t s i save = some u) :
    ∃ tail, u.heap = s.heap ++ tail ∧ tail.length = (if save then 1 else 0) := by
  unfold stepThm at h
  obtain ⟨entry,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨e,one⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨es,popped⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts,_,h⟩ := Option.bind_eq_some_iff.mp h
  have heap := (popsHeap hs).trans (popHeap hp)
  split at h <;> try contradiction
  obtain ⟨unifier,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases save <;> cases h
  · exact ⟨[],by simpa using heap,rfl⟩
  · exact ⟨[.proof e],by simp [heap],rfl⟩

theorem step_heap_append {t m s cmd u} (h : step t m s cmd = some u) :
    ∃ tail, u.heap = s.heap ++ tail ∧ tail.length = cmd.heapGrowth := by
  cases cmd with
  | term _ | termSave _ => exact termGrowth h
  | thm _ | thmSave _ => simp only [step] at h; split at h <;> first | exact thmGrowth h | contradiction
  | hyp =>
    simp only [step] at h
    split at h <;> try contradiction
    obtain ⟨⟨e,popped⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ty,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨info,_,h⟩ := Option.bind_eq_some_iff.mp h
    have heap := popHeap hs
    split at h <;> try contradiction
    cases h
    exact ⟨[.proof e],by simp [heap],rfl⟩
  | cong =>
    simp only [step] at h
    split at h <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    repeat' split at h
    all_goals cases h
    exact ⟨[],(List.append_nil _).symm,rfl⟩
  | unfold =>
    simp only [step] at h
    split at h <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨[],by simp,rfl⟩
  | _ =>
    simp only [step] at h
    repeat' split at h
    all_goals cases h
    all_goals first | exact ⟨[_],rfl,rfl⟩ | exact ⟨[],(List.append_nil _).symm,rfl⟩

theorem step_heap_growth {t m s cmd u} (h : step t m s cmd = some u) :
    ∃ tail, u.heap = s.heap ++ tail := by
  obtain ⟨tail,shape,_⟩ := step_heap_append h
  exact ⟨tail,shape⟩

theorem step_heap_length {t m s cmd u} (h : step t m s cmd = some u) :
    u.heap.length = s.heap.length + cmd.heapGrowth := by
  obtain ⟨_,shape,n⟩ := step_heap_append h
  rw [shape,List.length_append,n]

end Mettapedia.Languages.MM0.Formats.MMB
