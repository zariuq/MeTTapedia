module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementVerifier
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallMachine
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.ConversionCodes

/-!
# Costs and resumability of checking selected equation proofs

An accepted tree requires exactly its number of nodes in requests.
Suspending between nodes and continuing consumes exactly the same
state and work as the uninterrupted check. These bounds do not charge
for computing an individual reply or for allocation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Check

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open EngineCoded.Schematic.Uniform.Conversion (Claim Label)
open Engine (RelationEnv)

variable (env : RelationEnv) (lang : LanguageDef.Source)

theorem used (n : ℕ) (x : State) :
    (visit env lang n x).2 ≤ n ∧
    work (visit env lang n x).1 + (visit env lang n x).2 ≤ work x ∧
    (valid env lang x → work (visit env lang n x).1 + (visit env lang n x).2 = work x) := by
  induction n generalizing x with
  | zero => simp [visit]
  | succ n ih =>
    rw [visit]
    split
    · simp
    · rename_i y h
      have move := (step ..).mpr h
      have less := worked _ _ move
      obtain ⟨le,bound,conserved⟩ := ih y
      simp only
      refine ⟨Nat.succ_le_succ le,by omega,?_⟩
      intro hx
      have hy := (invariant _ _ move).mpr hx
      rw [work_step _ _ move hy,← Nat.add_assoc,conserved hy]

theorem accepted (n : ℕ) (x : State) :
    (visit env lang n x).1 = some [] ↔ valid env lang x ∧ work x ≤ n := by
  refine ⟨fun h => ?_,fun h => (truthful env lang n x h.2).mpr h.1⟩
  have yes := (unchanged env lang (advances env lang n x)).mp (by rw [h];simp [valid])
  have cost := (used env lang n x).2.2 yes
  rw [h,show work (some []) = 0 from rfl,zero_add] at cost
  exact ⟨yes,cost ▸ (used env lang n x).1⟩

theorem paused (n : ℕ) {x : State} (yes : valid env lang x) (early : n < work x) :
    status (visit env lang n x).1 = .pending := by
  have consistent := (unchanged env lang (advances env lang n x)).mpr yes
  cases h : (visit env lang n x).1 with
  | none => rw [h] at consistent;exact consistent.elim
  | some xs =>
    cases xs with
    | nil => exact (Nat.not_le.mpr early ((accepted ..).mp h).2).elim
    | cons => rfl

theorem cost (q : Claim) (p : Proof) (ok : p.verify env lang q) (n : ℕ)
    (budget : nodes p ≤ n) :
    visit env lang n (some [(q,p)]) = (some [],nodes p) := by
  let x : State := some [(q,p)]
  have ready : valid env lang x := by simp [x,valid,ok]
  have size : work x = nodes p := by simp [x,work,nodesList]
  have done := (accepted env lang n x).mpr ⟨ready,size.symm ▸ budget⟩
  have spent := (used env lang n x).2.2 ready
  rw [size,done,show work (some []) = 0 from rfl,zero_add] at spent
  exact Prod.ext done spent

theorem resume_visit (m n : ℕ) (x : State) :
    visit env lang (m+n) x =
      let part := visit env lang m x
      let tail := visit env lang n part.1
      (tail.1,part.2+tail.2) := by
  induction m generalizing x with
  | zero => simp [visit]
  | succ m ih =>
    rw [Nat.succ_add,visit,visit]
    cases h : advance env lang x with
    | none =>
      cases n with
      | zero => rfl
      | succ n => simp [visit,h]
    | some y =>
      simp only [ih]
      congr 1
      omega

local instance : DecidableEq Proof := Ordered.Native.Copying.Converting.proofEq
local instance : DecidableEq Label := fun x y =>
  decidable_of_iff (Proof.infer x [] = Proof.infer y [])
    ⟨fun eq => (Proof.infer.inj eq).1,fun eq => eq ▸ rfl⟩

/-- At each inference the actual ordered body takes two slot reads and
six other operations. The cost of the book's primitive reply is separate. -/
theorem one_node {O G T : Type}
    (snapshot : Access.Readout (T ⊕ LiveCalls.Row O Request Request Reply State) O G)
    {i j : O} (o : O) (q : Claim) (l : Label) (ps : List Proof) (tail : Jobs)
    (task : snapshot.slot i = some (.inr (.task j (some ((q,.infer l ps)::tail)))))
    (lib : snapshot.slot j = some (.inr (.library (book env lang)))) :
    LiveCalls.run view snapshot (i,o,some (q,l)) =
      (some (j,resume ps tail (book env lang (q,l)).2),8) := by
  have ask : view (some ((q,.infer l ps)::tail)) = some (.inl ((q,l),resume ps tail)) := rfl
  rw [LiveCalls.asked view snapshot o (q,l) task ask lib]
  exact ite_eq_left rfl

end Check

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
