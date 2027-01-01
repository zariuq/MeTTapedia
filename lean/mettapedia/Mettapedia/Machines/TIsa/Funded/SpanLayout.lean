module

public import Mettapedia.Machines.TIsa.Funded.Origins

/-!
# Byte ranges and source occurrences

The native image's interval walk checks endpoints and nonempty spans.
Combine it with the path check. Every offset in a successful layout
then belongs to exactly one recorded source action or wrapper range.
Conversely an attributed span contains only offsets in the image.
The result is about source attribution. It says nothing about whether
a particular sequence of machine instructions realizes its label.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Origins

open ProgramCapture

def interval (s : Span) : NativeImage.Span := ⟨s.offset,s.length,s.kind⟩

def endsAt (i : ℕ) (xs : List Span) := NativeImage.spanEnd? i (xs.map interval)

theorem step (s : Span) (i j : ℕ) (xs : List Span) :
    endsAt i (s :: xs) = some j ↔
      s.offset = i ∧ 0 < s.length ∧ endsAt (i+s.length) xs = some j := by
  simp only [endsAt,List.map_cons,NativeImage.spanEnd?,interval]
  split <;> simp_all

variable {i j k : ℕ} {xs ys : List Span}

theorem append (a : endsAt i xs = some j) (b : endsAt j ys = some k) :
    endsAt i (xs ++ ys) = some k := by
  induction xs generalizing i with
  | nil => cases Option.some.inj a; exact b
  | cons s xs ih =>
    obtain ⟨start,pos,more⟩ := (step ..).mp a
    exact (step ..).mpr ⟨start,pos,ih more⟩

theorem moved (a : endsAt i xs = some j) (n : ℕ) (under : List ℕ) :
    endsAt (n+i) (xs.map (relocate n under)) = some (n+j) := by
  induction xs generalizing i with
  | nil => cases Option.some.inj a; rfl
  | cons s xs ih =>
    obtain ⟨start,pos,more⟩ := (step ..).mp a
    refine (step ..).mpr ⟨congrArg (n+·) start,pos,?_⟩
    rw [Nat.add_assoc]
    exact ih more

theorem order (a : endsAt i xs = some j) : i ≤ j := by
  induction xs generalizing i with
  | nil => exact (Option.some.inj a).le
  | cons s xs ih =>
    have := ih ((step ..).mp a).2.2
    omega

theorem bound (a : endsAt i xs = some j) {s : Span} (mem : s ∈ xs) :
    i ≤ s.offset ∧ 0 < s.length ∧ s.offset + s.length ≤ j := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨start,pos,more⟩ := (step ..).mp a
    rcases List.mem_cons.mp mem with eq|h
    · subst x
      exact ⟨start.ge,pos,by rw [start]; exact order more⟩
    · have := ih more h
      omega

def contains (s : Span) (pc : ℕ) : Prop := s.offset ≤ pc ∧ pc < s.offset + s.length

theorem unique (a : endsAt i xs = some j) {pc : ℕ} (above : i ≤ pc) (below : pc < j) :
    ∃! s, s ∈ xs ∧ contains s pc := by
  induction xs generalizing i with
  | nil =>
    have : i = j := Option.some.inj a
    omega
  | cons x xs ih =>
    obtain ⟨start,pos,more⟩ := (step ..).mp a
    by_cases inHere : pc < i+x.length
    · refine ⟨x,⟨List.mem_cons_self,by unfold contains; omega⟩,?_⟩
      rintro s ⟨mem,hit⟩
      rcases List.mem_cons.mp mem with eq|h
      · exact eq
      · have := (bound more h).1
        exact False.elim ((not_le.mpr inHere) (this.trans hit.1))
    · obtain ⟨s,⟨mem,hit⟩,only⟩ := ih more (by omega)
      refine ⟨s,⟨List.mem_cons_of_mem _ mem,hit⟩,?_⟩
      rintro t ⟨member,found⟩
      rcases List.mem_cons.mp member with eq|h
      · subst t
        exact False.elim (inHere (by rw [← start]; exact found.2))
      · exact only t ⟨h,found⟩

/-- Composition permits duplicate bodies and zero-length fragments.
A single recorded range must always have positive length. -/
def valid (site : Site) (i j : ℕ) (spans : List Span) : Bool :=
  endsAt i spans == some j && spans.all (source site)

variable {root p q : Site}

theorem valid_iff : valid p i j xs = true ↔
    endsAt i xs = some j ∧ ∀ s ∈ xs, source p s = true := by
  simp [valid]

theorem join (a : valid p i j xs = true) (b : valid p j k ys = true) :
    valid p i k (xs ++ ys) = true := by
  rw [valid_iff] at *
  refine ⟨append a.1 b.1,fun s h => ?_⟩
  exact (List.mem_append.mp h).elim (a.2 s) (b.2 s)

theorem embed {path : List ℕ} (here : root.follow path = some p)
    (a : valid p i j xs = true) (n : ℕ) :
    valid root (n+i) (n+j) (xs.map (relocate n path)) = true := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at a ⊢
  exact ⟨moved a.1 n path,(layout_sources here n xs).trans a.2⟩

/-- Concatenation in emission order, independently of the relative
order of the two source paths. -/
theorem lay_out {left right : List ℕ}
    (l : root.follow left = some p) (r : root.follow right = some q)
    (a : valid p 0 i xs = true) (b : valid q 0 j ys = true) :
    valid root 0 (i+j) (xs.map (relocate 0 left) ++ ys.map (relocate i right)) = true := by
  have x := embed l a 0
  have y := embed r b i
  simp only [Nat.zero_add] at x
  exact join x y

theorem byte_owner (layout : valid root 0 j xs = true) {pc : ℕ} (live : pc < j) :
    ∃! s, s ∈ xs ∧ contains s pc ∧ source root s = true := by
  obtain ⟨range,located⟩ := valid_iff.mp layout
  obtain ⟨s,⟨m,hit⟩,only⟩ := unique range (Nat.zero_le pc) live
  exact ⟨s,⟨m,hit,located s m⟩,fun t h => only t ⟨h.1,h.2.1⟩⟩

theorem no_extra (layout : valid root i j xs = true) {s : Span} (m : s ∈ xs)
    {pc : ℕ} (hit : contains s pc) : i ≤ pc ∧ pc < j := by
  obtain ⟨low,_,high⟩ := bound (valid_iff.mp layout).1 m
  exact ⟨low.trans hit.1,hit.2.trans_le high⟩

end Mettapedia.Machines.TIsa.FundedLoop.Origins
