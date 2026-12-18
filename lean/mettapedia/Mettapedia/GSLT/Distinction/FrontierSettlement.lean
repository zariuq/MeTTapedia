module

public import Mettapedia.GSLT.Distinction.FrontierOccurrences

/-!
# Compositional termination, observations and event counts

Count emissions as transitions occur, before their histories are
copied. Terminal lists are ordered and include all halted states.
No fairness assumption turns an infinite execution into a finite one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.Stage

variable {S I A : Type*} {d : Ledger S I} (p : Stage d)

def count (fuel : ℕ) (xs : List S) : ℕ :=
  (trace (List.replicate fuel p) xs).length

theorem count_succ (n : ℕ) (xs : List S) :
    p.count (n+1) xs = (issued p xs).length + p.count n (advance p xs) := by
  simp only [count, List.replicate_succ, trace, List.length_append]

theorem count_append (n : ℕ) (xs ys : List S) :
    p.count n (xs ++ ys) = p.count n xs + p.count n ys := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    simp only [count_succ, advance, issued, List.flatMap_append, List.length_append, ih]
    omega

def Settles (see : S → A) (initial : List S) (answers : List A) (cost : ℕ) : Prop :=
  ∃ cut, ∀ n ≥ cut,
    (p.system.runFrontier n initial).all p.system.halted = true ∧
    (p.system.runFrontier n initial).map see = answers ∧
    p.count n initial = cost

namespace Settles

variable {p} {see : S → A} {s : S} {xs ys : List S} {a b : List A} {i j : ℕ}

theorem unique (l : p.Settles see xs a i) (r : p.Settles see xs b j) :
    a = b ∧ i = j := by
  obtain ⟨m, hm⟩ := l
  obtain ⟨n, hn⟩ := r
  obtain ⟨_, ha, hi⟩ := hm (max m n) (le_max_left ..)
  obtain ⟨_, hb, hj⟩ := hn (max m n) (le_max_right ..)
  exact ⟨ha.symm.trans hb, hi.symm.trans hj⟩

theorem append (l : p.Settles see xs a i) (r : p.Settles see ys b j) :
    p.Settles see (xs ++ ys) (a ++ b) (i+j) := by
  obtain ⟨m, hm⟩ := l
  obtain ⟨n, hn⟩ := r
  refine ⟨max m n, fun t ht => ?_⟩
  obtain ⟨xm, ha, hi⟩ := hm t (le_trans (le_max_left ..) ht)
  obtain ⟨yn, hb, hj⟩ := hn t (le_trans (le_max_right ..) ht)
  rw [p.system.runFrontier_append p.inert, List.all_append, xm, yn, List.map_append,
    ha, hb, count_append, hi, hj]
  exact ⟨rfl,rfl,rfl⟩

theorem step (first : p.system.advance s = xs)
    (events : (p.emit s).length = i) (rest : p.Settles see xs a j) :
    p.Settles see [s] a (i+j) := by
  obtain ⟨m, hm⟩ := rest
  refine ⟨m+1, ?_⟩
  rintro (_|n) h
  · omega
  · rw [p.system.runFrontier_succ p.inert, count_succ]
    simp only [issued, advance, List.flatMap_singleton, events, first]
    obtain ⟨ok, mapped, cost⟩ := hm n (by omega)
    exact ⟨ok, mapped, by rw [cost]⟩

theorem done (halted : p.system.halted s = true) :
    p.Settles see [s] [see s] 0 := by
  have stop : p.system.advance s = [s] := by simp [OrderedSystem.advance, p.inert s halted]
  have silent := (p.localLaw s).extendsPast s (by rw [stop]; simp)
  have no_event : p.emit s = [] := by simpa using silent.symm
  have all : [s].all p.system.halted = true := by simp [halted]
  refine ⟨0, fun n _ => ?_⟩
  rw [p.system.runFrontier_halted _ _ all]
  refine ⟨all,rfl,?_⟩
  induction n with
  | zero => rfl
  | succ n ih => simp only [count_succ, issued, advance, List.flatMap_singleton,
      no_event, List.length_nil, zero_add, stop, ih (Nat.zero_le n)]

theorem large_enough [DecidableEq I] (law : p.Settles see xs a i) (ok : d.Valid xs) :
    ∃ cut, ∀ n ≥ cut, let out := p.system.runFrontier n xs
      out.all p.system.halted = true ∧ out.map see = a ∧
        (d.archive out).toFinset.card = (d.archive xs).toFinset.card + i := by
  obtain ⟨cut, stop⟩ := law
  refine ⟨cut, fun n hn => ?_⟩
  obtain ⟨h, r, c⟩ := stop n hn
  have ledger := Ledger.count (List.replicate n p) ok
  unfold count at c
  rw [resume_replicate, c] at ledger
  exact ⟨h,r,ledger⟩

theorem nonempty (law : p.Settles see xs a i) (start : xs ≠ []) : a ≠ [] := by
  obtain ⟨cut, stop⟩ := law
  rw [← (stop cut le_rfl).2.1, Ne, List.map_eq_nil_iff]
  clear stop
  induction cut generalizing xs with
  | zero => exact start
  | succ n ih =>
    rw [p.system.runFrontier_succ p.inert]
    apply ih
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ start
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (p.localLaw s).live
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨s,hs,ht⟩)

end Settles

end Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.Stage
