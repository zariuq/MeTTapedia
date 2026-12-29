module

public import Mathlib.Data.List.Basic

/-!
# Sharing work without sharing the conclusions of its consumers

An input either has an immediate result or asks a question. The first
input at a key supplies a value, but each recipient reconstructs its
own output. The second list counts just the expensive calls. Reconstruction
and key comparison are separate costs.
-/

@[expose] public section

set_option autoImplicit false

namespace List.BatchMap

universe u v w z s
variable {I : Type u} {K : Type v} {V : Type w} {O : Type z} {S : Type s}

abbrev Cache (K : Type v) (V : Type w) := K → Option V

variable (ask : I → Except O K) (compute : I → K → V) (give : I → V → O)

def independent (x : I) : O :=
  match ask x with
  | .error a => a
  | .ok k => give x (compute x k)

variable [DecidableEq K]

def insert (c : Cache K V) (k : K) (v : V) : Cache K V :=
  fun i => if i = k then some v else c i

def run : List I → Cache K V → List O × List K
  | [], _ => ([], [])
  | x :: xs, c =>
    match ask x with
    | .error a =>
      let (ys, ks) := run xs c
      (a :: ys, ks)
    | .ok k =>
      match c k with
      | some v =>
        let (ys, ks) := run xs c
        (give x v :: ys, ks)
      | none =>
        let v := compute x k
        let (ys, ks) := run xs (insert c k v)
        (give x v :: ys, k :: ks)

variable (see : O → S)

/-- The receiver determines which distinctions a key may erase. -/
def Compatible : Prop :=
  ∀ x y k, ask x = .ok k → ask y = .ok k →
    see (give y (compute x k)) = see (give y (compute y k))

def Valid (c : Cache K V) : Prop :=
  ∀ k v, c k = some v → ∃ x, ask x = .ok k ∧ compute x k = v

theorem run_exact (fit : Compatible ask compute give see)
    (xs : List I) (c : Cache K V) (ok : Valid ask compute c) :
    (run ask compute give xs c).1.map see =
      (xs.map (independent ask compute give)).map see := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    cases h : ask x with
    | error a => simp [run, independent, h, ih c ok]
    | ok k =>
      cases hit : c k with
      | some v =>
        obtain ⟨y, hy, rfl⟩ := ok _ _ hit
        simp [run, independent, h, hit, ih c ok, fit y x k hy h]
      | none =>
        have next : Valid ask compute (insert c k (compute x k)) := by
          intro j v read
          unfold insert at read
          split at read
          · subst j
            exact ⟨x, h, Option.some.inj read⟩
          · exact ok _ _ read
        simp [run, independent, h, hit, ih _ next]

/-- A failure of exactness always has a counterexample of length two.
A key is admissible precisely when every later recipient can use the
first answer instead of its own, in the chosen observation. -/
theorem exact_iff :
    (∀ xs, (run ask compute give xs (fun _ => none)).1.map see =
         (xs.map (independent ask compute give)).map see) ↔
      Compatible ask compute give see := by
  constructor
  · intro all x y k hx hy
    have pair := all [x,y]
    simpa [run, independent, hx, hy, insert] using pair
  · intro fit xs
    exact run_exact ask compute give see fit xs _ (by intro k v h; contradiction)

theorem by_key (f : K → V) (xs : List I) :
    (run ask (fun _ => f) give xs (fun _ => none)).1 =
      xs.map (independent ask (fun _ => f) give) := by
  simpa using (exact_iff ask (fun _ => f) give id).mpr (by intro x y k _ _; rfl) xs

/-- Each as yet unseen question, even one whose answer is negative
or inconclusive, incurs exactly one call. Immediate results cost none. -/
theorem calls_exact (xs : List I) (c : Cache K V) :
    let calls := (run ask compute give xs c).2
    calls.Nodup ∧ ∀ j, j ∈ calls ↔ c j = none ∧ ∃ x ∈ xs, ask x = .ok j := by
  induction xs generalizing c with
  | nil => simp [run]
  | cons x xs ih =>
    obtain ⟨nd, mem⟩ := ih c
    cases h : ask x with
    | error a => simp [run, h, nd, mem]
    | ok k =>
      cases hit : c k with
      | some v =>
        simp only [run, h, hit, nd, true_and]
        intro j
        by_cases eq : j = k
        · subst j
          simp [mem, hit]
        · simp [mem, h, Ne.symm eq]
      | none =>
        obtain ⟨nd', mem'⟩ := ih (insert c k (compute x k))
        simp only [run, h, hit, List.nodup_cons]
        refine ⟨⟨by simp [mem', insert], nd'⟩, ?_⟩
        intro j
        by_cases eq : j = k
        · subst j
          simp [h, hit]
        · simp [eq, Ne.symm eq, mem', insert, h]

/-- Reusing the first result is harmless for parity but changes
the second witness. An immediate response does not consume a key. -/
private def parity (n : Nat) : Except Nat Nat :=
  if n = 0 then .error 0 else .ok (n % 2)

example : run parity (fun x _ => x) (fun _ v => v) [1,0,2,3] (fun _ => none) =
    ([1,0,2,1], [1,0]) := by decide

example : Compatible parity (fun x _ => x) (fun _ v => v) (fun v => v % 2) := by
  intro x y k hx hy
  simp only [parity] at hx hy
  split at hx <;> split at hy <;> simp_all

example : ¬ Compatible parity (fun x _ => x) (fun _ v => v) id :=
  fun h => (by decide : (1 : Nat) ≠ 3) (h 1 3 1 rfl rfl)

end List.BatchMap
