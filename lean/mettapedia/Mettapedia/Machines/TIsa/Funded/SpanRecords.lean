module

public import Mettapedia.Machines.TIsa.Funded.Preorder
public import Mettapedia.Machines.TIsa.Funded.SpanLayout

/-!
# Empty markers in an inspection listing

An optimized-away operation may still be named in the listing with
a zero-length range. Its path and offset are checked. Projecting such
markers away leaves the same positive intervals and exactly one
owner per byte. A recorded occurrence can be found by ordinal even
when two statements have the same syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Origins

open ProgramCapture SourceSyntax Regions Extended

def ranges (xs : List Span) := xs.filter (fun s => decide (0 < s.length))

def accepts (p : Site) : ℕ → ℕ → List Span → Bool
  | i,j,[] => i == j
  | i,j,s :: xs =>
    s.offset == i && source p s && accepts p (i+s.length) j xs

variable {p : Site} {i j : ℕ} {xs : List Span}

theorem checked (ok : accepts p i j xs = true) :
    valid p i j (ranges xs) = true ∧
    ∀ s ∈ xs, source p s = true ∧ i ≤ s.offset ∧ s.offset + s.length ≤ j := by
  induction xs generalizing i with
  | nil =>
    simp [accepts] at ok
    subst j
    simp [ranges,valid,endsAt,NativeImage.spanEnd?]
  | cons s xs ih =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨start,atSource⟩,more⟩ := ok
    obtain ⟨layout,each⟩ := ih more
    have low := order (valid_iff.mp layout).1
    constructor
    · by_cases pos : 0 < s.length
      · rw [show ranges (s :: xs) = s :: ranges xs by simp [ranges,pos]]
        exact join (xs := [s]) (j := i+s.length)
          (valid_iff.mpr ⟨(step ..).mpr ⟨start,pos,rfl⟩,by simpa using atSource⟩) layout
      · have zero : s.length = 0 := by omega
        rw [show ranges (s :: xs) = ranges xs by simp [ranges,zero]]
        simpa [zero] using layout
    · intro t h
      rcases List.mem_cons.mp h with eq|tail
      · subst t
        exact ⟨atSource,start.ge,by omega⟩
      · obtain ⟨matchAt,lower,upper⟩ := each t tail
        exact ⟨matchAt,by omega,upper⟩

theorem ownership (ok : accepts p 0 j xs = true) {pc : ℕ} (within : pc < j) :
    ∃! s, s ∈ xs ∧ contains s pc := by
  obtain ⟨s,⟨present,hit⟩,only⟩ :=
    unique (valid_iff.mp (checked ok).1).1 (Nat.zero_le pc) within
  refine ⟨s,⟨(List.mem_filter.mp present).1,hit⟩,?_⟩
  rintro t ⟨h,inside⟩
  have pos : 0 < t.length := by unfold contains at inside; omega
  exact only t ⟨List.mem_filter.mpr ⟨h,decide_eq_true pos⟩,inside⟩

theorem emitted {kind : String} {q : Site} (h : kind ∈ names q) :
    recorded q.code = true := by
  obtain ⟨s,t⟩ := q
  cases s <;> first | rfl | simp [names] at h

/-- This conclusion applies even to a marker that owns no byte. -/
theorem ordinal (ok : accepts p i j xs = true) {s : Span} (mem : s ∈ xs)
    {path : Path} (atSource : s.path = some path) :
    ∃! n : Fin (orderOf p.code).length, (orderOf p.code).get n = path := by
  apply (numbered p path).mpr
  obtain ⟨q,hit,kind⟩ := (source_iff atSource).mp ((checked ok).2 s mem).1
  exact ⟨q,hit,emitted kind⟩

namespace Controls

def added : Site :=
  ⟨.seq (.instruction (.immediate .u64 2 7)) (.instruction (.checked .sadd 1 1 2)),false⟩

def folded (atByte : ℕ) : List Span :=
  [⟨atByte,0,"IMM-FOLDED",some [0]⟩,⟨0,6,"BIN-CHECKED-IMM",some [1]⟩]

theorem marker :
    accepts added 0 6 (folded 0) = true ∧ accepts added 0 6 (folded 1) = false ∧
    ranges (folded 0) = [⟨0,6,"BIN-CHECKED-IMM",some [1]⟩] := by decide

end Controls
end Mettapedia.Machines.TIsa.FundedLoop.Origins
