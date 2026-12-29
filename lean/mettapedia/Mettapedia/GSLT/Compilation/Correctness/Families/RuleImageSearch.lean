module

public import Mettapedia.GSLT.Compilation.Correctness.Execution.GivenProofs
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OpenSearch

/-!
# Finding the images of the inferences in a given proof

An image of a line is an open derivation from its own ordered premises. A proof
has only finitely many lines. Search the same finite prefix of the receiving
program's enumeration at every use of a rule, keeping the first proof found at
each. This finds all the images together exactly when each use has one.
An unanswered search at one rank says nothing about a higher rank.

The search for a new proof of the conclusion can succeed even if a particular
line will never have an image. Conversely, an unused rule may have no image
and the entire given proof can still be transported.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Code

open RuleExecution
open DependentJudgments.Motion.OpenSearch (commonRank)
open _root_.CategoryTheory

variable {S T : InferenceTheory.{0}} (A : Code S) (B : Code T)
    [DecidableEq T.Judgment] (f : S.Judgment → T.Judgment)

/-- The ordered local assumptions of one use, even when its label is repeated. -/
def requestImage (x : S.Judgment) (l : A.Label) : Option (Request T) :=
  (A.read x l).map fun ps => (ps.map f, f x)

/-- Keep the earliest derivation issued for this request. -/
def firstThrough (q : Request T) (n : Nat) : Option B.Lines :=
  (List.range (n+1)).findSome? (B.issue q)

theorem firstThrough_sound {q : Request T} {n : Nat} {w : B.Lines}
    (found : B.firstThrough q n = some w) : accepts T B.read q.1 q.2 w := by
  obtain ⟨k, _, ok⟩ := List.exists_of_findSome?_eq_some found
  exact (B.issued q w).mp ⟨k, ok⟩

theorem firstThrough_eventually {q : Request T} {w : B.Lines}
    (ok : accepts T B.read q.1 q.2 w) :
    ∃ k, ∀ n ≥ k, (B.firstThrough q n).isSome := by
  obtain ⟨k, found⟩ := (B.issued q w).mpr ok
  exact ⟨k, fun n le => List.findSome?_isSome_iff.mpr
    ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le le), by rw [found]; rfl⟩⟩

/-- Only defined inference uses give rise to requests. The source proof
itself is checked by `transport` before any line is replaced. -/
def requests (lines : A.Lines) : List (Request T) :=
  lines.filterMap fun line => line.2.bind (A.requestImage f line.1)

omit [DecidableEq T.Judgment] in
theorem requested {lines : A.Lines} {q : Request T} :
    q ∈ A.requests f lines ↔
      ∃ x l, (x, some l) ∈ lines ∧ ∃ ps, A.read x l = some ps ∧ (ps.map f, f x) = q := by
  simp only [requests, List.mem_filterMap, Prod.exists, Option.bind_eq_some_iff,
    requestImage, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, _, mem, l, rfl, ps, read, rfl⟩
    exact ⟨x, l, mem, ps, read, rfl⟩
  · rintro ⟨x, l, mem, ps, read, rfl⟩
    exact ⟨x, some l, mem, l, rfl, ps, read, rfl⟩

def ready (lines : A.Lines) (n : Nat) : Bool :=
  (A.requests f lines).all fun q => (B.firstThrough q n).isSome

/-- The replacement for a line. Only images found by the common bound
are used. -/
def imageAt (n : Nat) (x : S.Judgment) (l : A.Label) : B.Lines :=
  ((A.requestImage f x l).bind fun q => B.firstThrough q n).getD []

variable {lines : A.Lines}

theorem images_of_ready {n : Nat} (ok : A.ready B f lines n) :
    HasImages (S := S) (T := T) A.read B.read f (A.imageAt B f n) lines := by
  intro x l mem ps read
  obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp <|
    List.all_eq_true.mp ok (ps.map f, f x) (A.requested f |>.mpr ⟨x, l, mem, ps, read, rfl⟩)
  simpa only [imageAt, requestImage, read, Option.map_some, Option.bind_some, found, Option.getD_some]
    using B.firstThrough_sound found

theorem eventually_ready {image} (all : HasImages (S := S) (T := T) A.read B.read f image lines) :
    ∃ k, ∀ n ≥ k, A.ready B f lines n := by
  simp only [ready, List.all_eq_true]
  apply commonRank
  intro q hq
  obtain ⟨x, l, mem, ps, read, rfl⟩ := (A.requested f).mp hq
  exact B.firstThrough_eventually (q := (ps.map f, f x)) (all x l mem ps read)

variable [DecidableEq S.Judgment]

/-- Splice replacements only after all of them have arrived. -/
def transport (q : Request S) (lines : A.Lines) (n : Nat) : Option B.Lines :=
  if accepts S A.read q.1 q.2 lines && A.ready B f lines n then
    some (carried f (A.imageAt B f n) lines)
  else none

theorem transport_at {q : Request S} {n : Nat} {w : B.Lines}
    (done : A.transport B f q lines n = some w) :
    accepts S A.read q.1 q.2 lines ∧
      HasImages (S := S) (T := T) A.read B.read f (A.imageAt B f n) lines ∧
      w = carried f (A.imageAt B f n) lines := by
  unfold transport at done
  split at done
  · rename_i yes
    obtain ⟨given, ready⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨given, A.images_of_ready B f ready, (Option.some.inj done).symm⟩
  · contradiction

theorem transport_sound {q : Request S} {n : Nat} {w : B.Lines}
    (done : A.transport B f q lines n = some w) :
    accepts T B.read (q.1.map f) (f q.2) w := by
  obtain ⟨given, all, rfl⟩ := A.transport_at B f done
  exact accepts_carried given all

/-- Eventual success is equivalent to local derivability at every use,
including the uses that are unnecessary to prove the final claim afresh. -/
theorem transport_iff (q : Request S) (lines : A.Lines) :
    (∃ k, ∀ n ≥ k, (A.transport B f q lines n).isSome) ↔
      accepts S A.read q.1 q.2 lines ∧
      ∀ x l, (x, some l) ∈ lines → ∀ ps, A.read x l = some ps →
        T.Derives (· ∈ ps.map f) (f x) := by
  rw [← has_images_iff (S := S) (T := T) (f := f) B.presents lines]
  constructor
  · rintro ⟨k, yes⟩
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (yes k le_rfl)
    obtain ⟨src, images, _⟩ := A.transport_at B f found
    exact ⟨src, _, images⟩
  · rintro ⟨src, _, all⟩
    obtain ⟨k, bound⟩ := A.eventually_ready B f all
    exact ⟨k, fun n le => by simp [transport, src, bound n le]⟩

/-- Every accepted proof, with its own local hypotheses, can be moved by
the finite search. The bound depends on the proof. -/
def Transfers : Prop :=
  ∀ (q : Request S) (lines : A.Lines), accepts S A.read q.1 q.2 lines →
    ∃ k, ∀ n ≥ k, (A.transport B f q lines n).isSome

/-- Realizing every open rule is both necessary and sufficient for
transporting every given proof. -/
theorem transfers_iff : A.Transfers B f ↔ ∃ h : S ⟶ T, h.map = f := by
  rw [generators]
  constructor
  · intro all x ps used
    have proof : S.Derives (· ∈ ps) x := .infer used fun _ here => .hyp here
    obtain ⟨lines, given⟩ := (accepts_iff S A.read A.presents ps x).mpr proof
    obtain ⟨k, found⟩ := all (ps,x) lines given
    obtain ⟨w, done⟩ := Option.isSome_iff_exists.mp (found k le_rfl)
    exact (accepts_iff T B.read B.presents (ps.map f) (f x)).mp ⟨w, A.transport_sound B f done⟩
  · intro ok q lines given
    refine (A.transport_iff B f q lines).mpr ⟨given, fun x l _ ps read => ?_⟩
    exact ok x ps ((A.presents x ps).mpr ⟨l, read⟩)

#print axioms transfers_iff
#print axioms transport_sound
#print axioms transport_iff

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Code

namespace Mettapedia.GSLT.Compilation.Correctness.RuleExecution.Controls

open Mettapedia.Computability
open PrefixEnumeration (Enumeration)
open IndCompiler

def controlProgram (r : Rules Claim Unit) : Code (theory r) where
  Label := Unit
  claims := (Enumeration.encodable Nat).image (fun n => match n with
    | 0 => Claim.middle
    | 1 => .goal
    | _ => .unused)
    (by rintro (_|_|_); exact ⟨0,rfl⟩; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩)
  labels := Enumeration.singleton () (fun _ => rfl)
  read := r
  presents := presents r

/-- The first line uses a rule that has no image, although the final
claim has a shorter proof at the receiver. -/
theorem never_arrives (n : Nat) :
    (controlProgram source).transport (controlProgram direct) id ([],.goal) given n = none := by
  cases done : (controlProgram source).transport (controlProgram direct) id ([],.goal) given n with
  | none => rfl
  | some w =>
    obtain ⟨_, all, _⟩ := (controlProgram source).transport_at (controlProgram direct) id done
    exact (other_proof.2 ⟨_, all⟩).elim

/-- A missing image outside the proof does not block the search. -/
theorem arrives_without_unused :
    ∃ k, ∀ n ≥ k, ((controlProgram source).transport (controlProgram without) id ([],.goal) given n).isSome :=
  ((controlProgram source).transport_iff (controlProgram without) id ([],.goal) given).mpr
    ⟨given_accepted, (has_images_iff (S := theory source) (T := theory without)
      (f := id) (presents without) given).mp unused.1⟩

#print axioms never_arrives
#print axioms arrives_without_unused

end Mettapedia.GSLT.Compilation.Correctness.RuleExecution.Controls
