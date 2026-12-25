module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TestsInPortions
public import Mettapedia.Tools.KernelReflexivity
public meta import Lean

/-!
# A long text in numbers, in portions

That a list of codes belongs to the inferences of a text is found by computation. The kernel keeps all that it has
computed until a theorem is done, so for a text with hundreds of inferences one theorem for the whole list is too large.
`codedFrom code n codes` compares the inferences from the place `n` on, as many as there are `codes`.

* `codedFrom_append`, `codedFrom_portions`: portions that follow each other are put together.
* `found_of_coded`: if all inferences of a text have the codes of a list, then the text is accepted, and the list has
  the codes of the inferences that the reader finds.
* `found_passes`: a test of the inferences from one place on can be made in portions, too.
* `allDerived_append`, `derived_of_portions`: derivations for the clauses of a list can be checked in portions, too.
* `kernel_checks all : test below n` proves `all : ∀ k < n, test k = true`, with a theorem for every `k`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations)
open FamilyFormation (Reading Position reading readings)
open JudgmentsWithProofs (everyReading everyReading_iff testedAt_iff testedFrom testedFrom_iff)

/-! ## One theorem for each portion -/

theorem below_next {test : Nat → Bool} {n : Nat} (all : ∀ k < n, test k = true) (next : test n = true) :
    ∀ k < n + 1, test k = true :=
  fun k inside => (Nat.lt_succ_iff_lt_or_eq.mp inside).elim (all k) fun same => same ▸ next

open Lean in
/-- `kernel_checks all : test below n` proves `all : ∀ k < n, test k = true`. The kernel computes every `test k` in a
theorem of its own, so that it can forget what it has computed for the others. -/
macro "kernel_checks " all:ident " : " test:ident " below " n:num : command => do
  let below (k : Nat) : Ident := mkIdent (all.getId.appendAfter s!"_below_{k}")
  let mut commands := #[← `(private theorem $(below 0) : ∀ k < 0, $test k = true := fun _ outside => nomatch outside)]
  for k in [0:n.getNat] do
    commands := commands.push (← `(private theorem $(below (k + 1)) : ∀ k < $(quote (k + 1)), $test k = true :=
      below_next $(below k) (by kernel_reflexivity)))
  commands := commands.push (← `(theorem $all : ∀ k < $n, $test k = true := $(below n.getNat)))
  return ⟨mkNullNode commands⟩

/-! ## The inferences that the reader finds -/

section Found
variable {H : Sorts} {d : Declarations H} (accepted : (readings d).isOk = true)
include accepted

private theorem read_in_order :
    List.Forall₂ (fun i r => reading d i = .ok r) (List.finRange d.rules.length) (found d) :=
  List.mapM_eq_ok_iff_forall₂.mp (readings_found accepted)

theorem found_length : (found d).length = d.rules.length :=
  (read_in_order accepted).length_eq.symm.trans List.length_finRange

/-- The inference at a place of the list is the one at this place of the text. -/
theorem reading_found {i : Nat} {r : Reading d} (there : (found d)[i]? = some r) :
    ∃ inside : i < d.rules.length, reading d ⟨i, inside⟩ = .ok r := by
  obtain ⟨here, same⟩ := List.getElem?_eq_some_iff.mp there
  have inside : i < d.rules.length := by rw [← found_length accepted]; exact here
  have value := (List.forall₂_iff_get.mp (read_in_order accepted)).2 i (by rw [List.length_finRange]; exact inside) here
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk] at value
  exact ⟨inside, value.trans (congrArg _ same)⟩

/-- **A test that the inferences from the place `first` on pass**, made in portions. -/
theorem found_passes {test : Reading d → Bool} {first : Nat} (size portions : Nat)
    (enough : d.rules.length ≤ first + portions * size)
    (all : ∀ k < portions, testedFrom d test (first + k * size) size = true) :
    ∀ r ∈ (found d).drop first, test r = true := by
  intro r mem
  obtain ⟨i, there⟩ := List.getElem?_of_mem mem
  rw [List.getElem?_drop] at there
  obtain ⟨inside, read⟩ := reading_found accepted there
  have positive : 0 < size := by
    rcases Nat.eq_zero_or_pos size with none | some
    · rw [none, Nat.mul_zero] at enough
      omega
    · exact some
  have place := Nat.div_add_mod i size
  have small := Nat.mod_lt i positive
  have before : i / size < portions := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  rw [Nat.mul_comm] at place
  obtain ⟨r', read', passes⟩ := testedAt_iff.mp (testedFrom_iff.mp (all _ before) ⟨first + i, inside⟩
    (by simp only; omega) (by simp only; omega))
  rw [Except.ok.inj (read.symm.trans read')]
  exact passes
end Found

/-! ## Equality of inferences in numbers -/

section Equality

/-- Whether two lists are equal, by a test of their elements. -/
def sameList {A : Type} (same : A → A → Bool) : List A → List A → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameList same as bs
  | _, _ => false

theorem sameList_iff {A : Type} {same : A → A → Bool} (right : ∀ a b, same a b = true ↔ a = b) :
    ∀ as bs, sameList same as bs = true ↔ as = bs
  | [], [] => by simp [sameList]
  | a :: as, b :: bs => by simp [sameList, right a b, sameList_iff right as bs]
  | [], _ :: _ | _ :: _, [] => by simp [sameList]

/-- Whether two premises are the same. -/
def PremiseCode.same (a b : PremiseCode) : Bool :=
  SortCode.sameAll a.binders b.binders &&
    (sameList SignatureIndexedABT.Term.equal a.hypotheses b.hypotheses && a.judgment.equal b.judgment)

theorem PremiseCode.same_iff (a b : PremiseCode) : a.same b = true ↔ a = b := by
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  simp [PremiseCode.same, SortCode.sameAll_iff, sameList_iff SignatureIndexedABT.Term.equal_iff,
    SignatureIndexedABT.Term.equal_iff]

/-- Whether two inferences are the same. The kernel computes this without moving anything along an equation. -/
def InferenceCode.same (a b : InferenceCode) : Bool :=
  Nat.beq a.parameters b.parameters &&
    (sameList (fun x y => SortCode.sameAll x.1 y.1 && x.2.same y.2) a.unknowns b.unknowns &&
      (sameList PremiseCode.same a.premises b.premises && a.conclusion.equal b.conclusion))

theorem InferenceCode.same_iff (a b : InferenceCode) : a.same b = true ↔ a = b := by
  obtain ⟨_, _, _, _⟩ := a
  obtain ⟨_, _, _, _⟩ := b
  have arities : ∀ x y : Arity, (SortCode.sameAll x.1 y.1 && x.2.same y.2) = true ↔ x = y := fun x y => by
    simp [SortCode.sameAll_iff, SortCode.same_iff, Prod.ext_iff]
  simp [InferenceCode.same, sameList_iff arities, sameList_iff PremiseCode.same_iff, SignatureIndexedABT.Term.equal_iff]

instance : DecidableEq InferenceCode := fun a b => decidable_of_iff _ (InferenceCode.same_iff a b)
end Equality

/-! ## The codes of inferences -/

section Codes
variable {H : Sorts} {d : Declarations H} {A : Type} [DecidableEq A] (code : Reading d → A)

/-- Whether the inference at the place `n` is accepted and has the code `c`. -/
def codedAt (n : Nat) (c : A) : Bool :=
  if inside : n < d.rules.length then
    match reading d ⟨n, inside⟩ with
    | .ok r => decide (code r = c)
    | .error _ => false
  else false

/-- Whether the inferences at the places `n`, `n + 1`, … are accepted and have the codes of a list. -/
def codedFrom : Nat → List A → Bool
  | _, [] => true
  | n, c :: cs => codedAt code n c && codedFrom (n + 1) cs

variable {code}

theorem codedAt_iff {n : Nat} {c : A} :
    codedAt code n c = true ↔ ∃ (inside : n < d.rules.length) (r : Reading d),
      reading d ⟨n, inside⟩ = .ok r ∧ code r = c := by
  unfold codedAt
  split
  · rename_i inside
    cases read : reading d ⟨n, inside⟩ with
    | error e => simp [read]
    | ok r => simp [inside, read]
  · rename_i outside
    simp [outside]

theorem codedFrom_iff {cs : List A} : ∀ {n : Nat},
    codedFrom code n cs = true ↔ ∀ k c, cs[k]? = some c → codedAt code (n + k) c = true := by
  induction cs with
  | nil => simp [codedFrom]
  | cons c cs ih =>
    intro n
    rw [codedFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨first, rest⟩ (_ | k) c' there
      · obtain rfl := Option.some.inj there
        exact first
      · have := rest k c' there
        rwa [Nat.add_right_comm] at this
    · intro all
      refine ⟨all 0 c rfl, fun k c' there => ?_⟩
      have := all (k + 1) c' there
      rwa [← Nat.add_assoc, Nat.add_right_comm] at this

theorem codedFrom_append (n : Nat) (xs ys : List A) :
    codedFrom code n (xs ++ ys) = (codedFrom code n xs && codedFrom code (n + xs.length) ys) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, codedFrom, codedFrom, ih, Bool.and_assoc, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

/-- **Codes that are compared in portions**, `size` of them in each. -/
theorem codedFrom_portions (size portions : Nat) {n : Nat} {cs : List A} (enough : cs.length ≤ portions * size)
    (all : ∀ k < portions, codedFrom code (n + k * size) ((cs.drop (k * size)).take size) = true) :
    codedFrom code n cs = true := by
  refine codedFrom_iff.mpr fun i c there => ?_
  have inside := (List.getElem?_eq_some_iff.mp there).1
  have positive : 0 < size := by
    rcases Nat.eq_zero_or_pos size with none | some
    · rw [none, Nat.mul_zero] at enough
      omega
    · exact some
  have place := Nat.div_add_mod i size
  have small := Nat.mod_lt i positive
  have before : i / size < portions := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have here := codedFrom_iff.mp (all _ before) (i % size) c (by
    rw [List.getElem?_take_of_lt small, List.getElem?_drop, Nat.mul_comm, place]
    exact there)
  rwa [Nat.add_assoc, Nat.mul_comm, place] at here

/-- **If the inferences of a text have the codes of a list, then the text is accepted**, and the list has the codes of
the inferences that the reader finds. -/
theorem found_of_coded {cs : List A} (count : cs.length = d.rules.length) (all : codedFrom code 0 cs = true) :
    (readings d).isOk = true ∧ (found d).map code = cs := by
  have each (i : Position d) : ∃ r, reading d i = .ok r ∧ cs[i.val]? = some (code r) := by
    have there := List.getElem?_eq_getElem (l := cs) (i := i.val) (by rw [count]; exact i.isLt)
    obtain ⟨_, r, read, same⟩ := codedAt_iff.mp (codedFrom_iff.mp all i.val _ there)
    simp only [Nat.zero_add, Fin.eta] at read
    exact ⟨r, read, there.trans (congrArg some same.symm)⟩
  have accepted : (readings d).isOk = true := by
    have passes := everyReading_iff (test := fun _ : Reading d => true).mpr fun i =>
      have ⟨r, read, _⟩ := each i
      testedAt_iff.mpr ⟨r, read, rfl⟩
    unfold everyReading at passes
    cases read : readings d with
    | ok rs => rfl
    | error e => rw [read] at passes; cases passes
  refine ⟨accepted, List.ext_getElem? fun i => ?_⟩
  rw [List.getElem?_map]
  cases there : (found d)[i]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp there
    rw [found_length accepted, ← count] at outside
    exact (List.getElem?_eq_none_iff.mpr outside).symm
  | some r =>
    obtain ⟨inside, read⟩ := reading_found accepted there
    obtain ⟨r', read', same⟩ := each ⟨i, inside⟩
    rw [Except.ok.inj (read.symm.trans read')]
    exact same.symm
end Codes

/-! ## Derivations -/

theorem allDerived_append {T : DefinitionCode} {cs cs' : List InferenceCode} {ps ps' : List Derivation}
    (first : allDerived T cs ps = true) (rest : allDerived T cs' ps' = true) :
    allDerived T (cs ++ cs') (ps ++ ps') = true := by
  induction cs generalizing ps with
  | nil =>
    match ps, first with
    | [], _ => exact rest
  | cons c cs ih =>
    match ps, first with
    | p :: ps, first =>
      obtain ⟨here, others⟩ := Bool.and_eq_true_iff.mp first
      exact Bool.and_eq_true_iff.mpr ⟨here, ih others⟩

/-- **Derivations that are checked in portions**, `size` of them in each. -/
theorem derived_of_portions {T : DefinitionCode} {cs : List InferenceCode} {ps : List (List Derivation)}
    (size portions : Nat) (enough : cs.length ≤ portions * size)
    (all : ∀ k < portions, allDerived T ((cs.drop (k * size)).take size) (ps[k]?.getD []) = true) :
    ∀ c ∈ cs, ∃ p, derivesClause T c p = true := by
  intro c mem
  obtain ⟨i, there⟩ := List.getElem?_of_mem mem
  have inside := (List.getElem?_eq_some_iff.mp there).1
  have positive : 0 < size := by
    rcases Nat.eq_zero_or_pos size with none | some
    · rw [none, Nat.mul_zero] at enough
      omega
    · exact some
  have place := Nat.div_add_mod i size
  have before : i / size < portions := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  refine derived_of_allDerived (all _ before) c (List.mem_of_getElem? (i := i % size) ?_)
  rw [List.getElem?_take_of_lt (Nat.mod_lt i positive), List.getElem?_drop, Nat.mul_comm, place]
  exact there

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
