module

public import Mettapedia.Logic.TierZero.PresentationAmalgamation

/-!
# Deciding consequence transport for finite presentations

Enumerate Boolean predicates on each finite vocabulary. One pass over installed
rule instances decides whether such a predicate is a closed theory. Preservation
checks inverse images. Reflection checks whether every closed source predicate has
a target expansion. The test ranges over finite truth tables, even though proof
contexts, proof lengths and repeated uses of rules are unbounded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.PresentationTransport

universe u v

def allowsInstance (P : Presentation) (m : P.J → Bool) (r : P.R) (a : P.A) : Bool :=
  match P.inst r a with
  | none => true
  | some (ps,c) => !((obligations P ps).all m) || m c

def closedB (P : Presentation) [Fintype P.R] [Fintype P.A] (m : P.J → Bool) : Bool :=
  decide (∀ r a, allowsInstance P m r a = true)

theorem closedB_iff (P : Presentation) [Fintype P.R] [Fintype P.A] (m : P.J → Bool) :
    closedB P m = true ↔ Closed P {j | m j = true} := by
  rw [closedB, decide_eq_true_eq]
  constructor
  · intro h r a ps c ok each
    have allowed := h r a
    have allTrue : (obligations P ps).all m = true := List.all_eq_true.mpr each
    simpa [allowsInstance,ok,allTrue] using allowed
  · intro h r a
    cases ok : P.inst r a with
    | none => simp [allowsInstance,ok]
    | some pair =>
      obtain ⟨ps,c⟩ := pair
      cases allTrue : (obligations P ps).all m with
      | false => simp [allowsInstance,ok,allTrue]
      | true =>
        have yes : m c = true := h r a ps c ok (List.all_eq_true.mp allTrue)
        simp [allowsInstance,ok,allTrue,yes]

variable (P : Presentation.{u}) (Q : Presentation.{v})
variable [Fintype P.R] [Fintype P.A] [Fintype Q.R] [Fintype Q.A]
variable [Fintype Q.J] [DecidableEq Q.J]

def preservesB (f : P.J → Q.J) : Bool :=
  decide (∀ n : Q.J → Bool, closedB Q n = true → closedB P (n ∘ f) = true)

theorem preservesB_iff (f : P.J → Q.J) : preservesB P Q f = true ↔ Preserves P Q f := by
  rw [preservesB, decide_eq_true_eq, preserves_iff_closed_preimage]
  constructor
  · intro h T closed
    classical
    let n (j : Q.J) := decide (j ∈ T)
    have repr : {j | n j = true} = T := Set.ext fun _ => ⟨of_decide_eq_true, decide_eq_true⟩
    have hn := (closedB_iff P (n ∘ f)).mp (h n ((closedB_iff Q n).mpr (repr ▸ closed)))
    rw [← repr]
    exact hn
  · intro h n hn
    exact (closedB_iff P _).mpr (h _ ((closedB_iff Q n).mp hn))

variable [Fintype P.J] [DecidableEq P.J]

def reflectsB (f : P.J → Q.J) : Bool :=
  decide (∀ m : P.J → Bool, closedB P m = true →
    ∃ n : Q.J → Bool, closedB Q n = true ∧ ∀ j, n (f j) = m j)

theorem reflectsB_iff (f : P.J → Q.J) : reflectsB P Q f = true ↔ Reflects P Q f := by
  rw [reflectsB, decide_eq_true_eq, reflects_iff_theory_expansion]
  constructor
  · intro h S closed
    classical
    let m (j : P.J) := decide (j ∈ S)
    have repr : {j | m j = true} = S := Set.ext fun _ => ⟨of_decide_eq_true, decide_eq_true⟩
    obtain ⟨n,hn,exactOn⟩ := h m ((closedB_iff P m).mpr (repr ▸ closed))
    refine ⟨{j | n j = true}, (closedB_iff Q n).mp hn, Set.ext fun j => ?_⟩
    change n (f j) = true ↔ j ∈ S
    rw [exactOn]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  · intro h m hm
    obtain ⟨T,ht,eq⟩ := h _ ((closedB_iff P m).mp hm)
    classical
    let n (j : Q.J) := decide (j ∈ T)
    have repr : {j | n j = true} = T := Set.ext fun _ => ⟨of_decide_eq_true, decide_eq_true⟩
    refine ⟨n,(closedB_iff Q n).mpr (repr ▸ ht),fun j => ?_⟩
    have same : f j ∈ T ↔ m j = true := Set.ext_iff.mp eq j
    cases value : m j with
    | false => exact decide_eq_false (fun hx => Bool.noConfusion (value.symm.trans (same.mp hx)))
    | true => exact decide_eq_true (same.mpr value)

/-- Report every source theory for which no compatible target theory exists. -/
def obstructions (f : P.J → Q.J) : Finset (P.J → Bool) :=
  Finset.univ.filter fun m => closedB P m = true ∧
    ¬ ∃ n : Q.J → Bool, closedB Q n = true ∧ ∀ j, n (f j) = m j

theorem no_obstructions_iff (f : P.J → Q.J) :
    obstructions P Q f = ∅ ↔ Reflects P Q f := by
  rw [← reflectsB_iff, reflectsB, decide_eq_true_eq]
  simp [obstructions, Finset.eq_empty_iff_forall_notMem]

section FiniteCombination

variable {L R : Presentation.{u}} {J : Type u} (left : L.J → J) (right : R.J → J)

instance [Fintype L.R] [Fintype L.A] [Fintype R.R] [Fintype R.A] :
    Fintype (combine L R left right).R :=
  inferInstanceAs (Fintype ((L.R × L.A) ⊕ (R.R × R.A)))
instance : Fintype (combine L R left right).A := inferInstanceAs (Fintype PUnit)
instance [Fintype J] : Fintype (combine L R left right).J := inferInstanceAs (Fintype J)

end FiniteCombination

namespace Overlap

local instance : Fintype client.R := inferInstanceAs (Fintype Empty)
local instance : Fintype client.A := inferInstanceAs (Fintype Unit)
local instance : Fintype client.J := inferInstanceAs (Fintype Bool)
local instance : DecidableEq client.J := inferInstanceAs (DecidableEq Bool)
local instance (a b : Signal) : Fintype (edge a b).R := inferInstanceAs (Fintype Unit)
local instance (a b : Signal) : Fintype (edge a b).A := inferInstanceAs (Fintype Unit)

local instance : Fintype Signal where
  elems := {.request, .relay, .answer}
  complete x := by cases x <;> decide

local instance (a b : Signal) : Fintype (edge a b).J := inferInstanceAs (Fintype Signal)
local instance (a b : Signal) : DecidableEq (edge a b).J := inferInstanceAs (DecidableEq Signal)

abbrev joined : Presentation := combine (edge .request .relay) (edge .relay .answer)
  (id : Signal → Signal) (id : Signal → Signal)

local instance : Fintype joined.R := inferInstanceAs (Fintype ((Unit × Unit) ⊕ (Unit × Unit)))
local instance : Fintype joined.A := inferInstanceAs (Fintype PUnit)
local instance : Fintype joined.J := inferInstanceAs (Fintype Signal)
local instance : DecidableEq joined.J := inferInstanceAs (DecidableEq Signal)

/-- An executable decision on all contexts, including repeated hypotheses. The last
test identifies the same intermediate name in the two components. -/
theorem finite_overlap_test :
    reflectsB client (edge .request .relay) publicName = true ∧
    reflectsB client (edge .relay .answer) publicName = true ∧
    reflectsB client joined publicName = false := by
  decide

/-- Of the four possible client theories, exactly the one granting request but
withholding answer loses its interpretation in the combined rule catalogue. -/
theorem only_request_is_obstructed :
    obstructions client joined publicName = {fun b : Bool => !b} := by decide

end Overlap

end Mettapedia.Logic.TierZero.PresentationTransport
