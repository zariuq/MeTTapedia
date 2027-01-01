module

public import Mettapedia.Machines.TIsa.EquationCompiler.IndexWindows

/-!
# Deferred span information at branches and accesses

Zero is a sentinel for no information. It does not imply that the
index is internal. A conditional span from a comparison can be used
only after establishing a small index by a separate argument. All
facts here refer to one register value and one region extent. Changing
either requires discarding the information or transporting it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts

/-- A positive first component is unconditional. The second may become
usable later. Both are counts starting at the same index. -/
structure Extent where
  sure : Nat
  pending : Nat
  deriving DecidableEq

namespace Extent

def Valid (bytes x : Word) (f : Extent) :=
  (0 < f.sure → Room bytes x f.sure) ∧
  (0 < f.pending → x.toNat < 2^61 → Room bytes x f.pending)

def unknown : Extent := ⟨0,0⟩

def promote (f : Extent) : Extent :=
  if 0 < f.sure then ⟨max f.sure f.pending,f.pending⟩ else f

def add (f : Extent) (n : Nat) (proved : Bool) : Extent :=
  if proved || 0 < f.sure then promote ⟨max f.sure n,f.pending⟩
  else ⟨f.sure,max f.pending n⟩

def meet (a b : Extent) : Extent := ⟨min a.sure b.sure,min a.pending b.pending⟩

def advance (f : Extent) (c : Nat) : Extent := ⟨f.sure-c,0⟩

variable {bytes x : Word} {n k c d width : Nat} {test : Comparison}
    {f g : Extent}

theorem reset (bytes x : Word) : Valid bytes x unknown := by simp [Valid,unknown]

theorem Valid.promoted (h : Valid bytes x f) : Valid bytes x (promote f) := by
  unfold promote
  split
  · rename_i live
    refine ⟨fun _ => ?_,h.2⟩
    have left := h.1 live
    rcases le_or_gt f.pending f.sure with le|gt
    · exact left.fewer (max_le le_rfl le)
    · exact (h.2 (by omega) (small left)).fewer (max_le gt.le le_rfl)
  · exact h

theorem Valid.added (h : Valid bytes x f) {proved : Bool}
    (conditional : x.toNat < 2^61 → Room bytes x n)
    (strong : proved = true → Room bytes x n) :
    Valid bytes x (add f n proved) := by
  unfold add
  split
  · rename_i ready
    apply Valid.promoted
    refine ⟨?_,h.2⟩
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ready
    have haveNew : Room bytes x n :=
      ready.elim strong (fun live => conditional (small (h.1 live)))
    intro nonzero
    simp only at nonzero ⊢
    rcases le_or_gt f.sure n with le|gt
    · exact haveNew.fewer (max_le le le_rfl)
    · exact (h.1 (by omega)).fewer (max_le le_rfl gt.le)
  · refine ⟨h.1,?_⟩
    intro nonzero tiny
    simp only at nonzero ⊢
    rcases le_or_gt f.pending n with le|gt
    · exact (conditional tiny).fewer (max_le le le_rfl)
    · exact (h.2 (by omega) tiny).fewer (max_le le_rfl gt.le)

/-- The certificate from a comparison is usable immediately when
the index already has a width bound. Otherwise defer it. -/
theorem Valid.compare (h : Valid bytes x f)
    (magnitude : x.toNat < 2^width) (kind : extra test = some d)
    (step : k ≤ 2^61) (passed : test.evaluate (plus x k) (limit bytes)) :
    Valid bytes x (add f (k+d) (decide (width ≤ 61))) := by
  refine h.added (fun low => (compare_iff kind low step).mp passed) ?_
  intro widthOk
  have low := Nat.lt_of_lt_of_le magnitude
    (Nat.pow_le_pow_right (by decide : 0 < 2) (of_decide_eq_true widthOk))
  exact (compare_iff kind low step).mp passed

/-- With no displacement, a successful access is unconditional.
Otherwise it provides a conditional bound on the register at the
start of the displacement. -/
theorem Valid.checked (h : Valid bytes x f)
    (magnitude : x.toNat < 2^width) (step : k ≤ 2^61)
    (access : Room bytes (plus x k) n) :
    Valid bytes x (add f (k+n) (decide (k = 0 ∨ width ≤ 61))) := by
  refine h.added (fun low => from_shift low step access) ?_
  intro usable
  rcases of_decide_eq_true usable with zero|widthOk
  · subst k
    simpa [plus] using access
  · exact from_shift (magnitude.trans_le (Nat.pow_le_pow_right (by decide) widthOk)) step access

/-- Keep only what is justified by both incoming paths, regardless
of which path supplied the actual register at run time. -/
theorem valid_meet (h : Valid bytes x f ∨ Valid bytes x g) : Valid bytes x (meet f g) := by
  simp only [meet,Valid]
  rcases h with h|h
  · exact ⟨fun pos => (h.1 (by omega)).fewer (min_le_left ..),
      fun pos small => (h.2 (by omega) small).fewer (min_le_left ..)⟩
  · exact ⟨fun pos => (h.1 (by omega)).fewer (min_le_right ..),
      fun pos small => (h.2 (by omega) small).fewer (min_le_right ..)⟩

/-- If the increment uses the whole span or more, the transferred
fact is empty, with no assertion about modular wraparound. -/
theorem Valid.advanced (h : Valid bytes x f) (c : Nat) :
    Valid bytes (plus x c) (advance f c) := by
  refine ⟨?_,by simp [advance]⟩
  simp only [advance]
  intro left
  exact ((h.1 (by omega)).advance (by omega : c ≤ f.sure)).2

/-- A pending span cannot be transported as an unconditional one.
The first read through the offset can succeed after wrapping. -/
theorem pending_only :
    let x : Word := 18446744073709551615
    let f := add unknown 2 false
    Valid 128 x f ∧ f.sure = 0 ∧ f.pending = 2 ∧ ¬ Room 128 x 2 := by
  simp [Valid,add,unknown,Room,words]

theorem later_access :
    let f := add unknown 6 false
    (add f 1 true).sure = 6 ∧ (advance (add f 1 true) 4).sure = 2 ∧
      (meet (add f 1 true) f).sure = 0 := by decide +kernel

end Extent

end Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts
