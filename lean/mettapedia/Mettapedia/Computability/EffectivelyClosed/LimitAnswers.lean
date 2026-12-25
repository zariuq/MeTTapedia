module

public import Mettapedia.Computability.EffectivelyClosed.ForbiddenPatterns
public import Mettapedia.Computability.ArithmeticalHierarchy.Basic
public import Mettapedia.Logic.ReverseMathematics.Halting

/-!
# What a program can reach by changing its mind

A program that may revise its answers settles on more than a program can compute.  How much more is known
exactly: these are the answers that can be computed with an oracle for the halting problem (Shoenfield's
limit lemma; Putnam's trial and error predicates; Gold's limiting recursion).

* `settles_computableIn`: whatever a program settles on can be computed from the halting set.
* `settles_delta02`: it is a `Δ⁰₂` predicate in the sense of `ArithmeticalHierarchy`.
* `computable_of_bound`: if a program can bound the time after which each answer stands, then the final
  answers are computable.  So in general nobody can say in advance when an answer is final
  (`exists_settling_without_bound`), although many single answers have a certificate that they are.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.EffectivelyClosed

open Set Filter
open Nat.Partrec (Code)
open Mettapedia.Logic.ReverseMathematics Mettapedia.Computability.ArithmeticalHierarchy
open Mettapedia.Logic.WorldModel.DefiniteViews

/-- The final answers of a program form a `Δ⁰₂` predicate. -/
def settles_delta02 {f : ℕ → ℕ → Bool} (hf : Computable₂ f) {v : ℕ → Bool} (settles : Settles f v) :
    Delta02Predicate fun q => v q = true where
  approx q n := f n q
  approx_computable := hf.comp Computable.snd Computable.fst
  converges_limit q := ⟨v q, Iff.rfl, eventually_atTop.mp (settles q)⟩

/-- A search over all later stages is a halting question. -/
theorem exists_halting_index {p : ℕ × ℕ → Bool} (hp : Computable p) :
    ∃ index : ℕ → ℕ, Computable index ∧ ∀ a, index a ∈ haltingSet ↔ ∃ n, p (a, n) = true := by
  have search : Partrec fun m : ℕ => Nat.rfind fun n => Part.some (p (m.unpair.1, n)) :=
    Partrec.rfind (Computable.partrec (hp.comp
      (Computable.pair (Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.fst)) Computable.snd))).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp search)
  refine ⟨fun a => Encodable.encode (Code.curry c a),
    Computable.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp, fun a => ?_⟩
  change (Code.eval (Denumerable.ofNat Code (Encodable.encode (Code.curry c a))) 0).Dom ↔ _
  rw [Denumerable.ofNat_encode, Code.eval_curry, hc]
  simp only [Nat.unpair_pair]
  refine Nat.rfind_dom'.trans ⟨fun ⟨n, found, _⟩ => ⟨n, (Part.mem_some_iff.mp found).symm⟩,
    fun ⟨n, found⟩ => ⟨n, Part.mem_some_iff.mpr found.symm, fun _ => trivial⟩⟩

open Classical in
/-- **Whatever a program settles on can be computed from the halting set.** -/
theorem settles_computableIn {f : ℕ → ℕ → Bool} (hf : Computable₂ f) {v : ℕ → Bool} (settles : Settles f v) :
    ComputableIn {charFn haltingSet} v := by
  -- "the answer to `q` still changes after stage `n`" is a halting question
  let later : (ℕ × ℕ) → Bool := fun a => f (a.1.unpair.2 + a.2 + 1) a.1.unpair.1 != f (a.1.unpair.2 + a.2) a.1.unpair.1
  have hlater : Computable later := by
    have question : Computable fun a : ℕ × ℕ => a.1.unpair.1 :=
      Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.fst)
    have stage : Computable fun a : ℕ × ℕ => a.1.unpair.2 + a.2 :=
      (Primrec.nat_add.to_comp).comp (Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.fst)) Computable.snd
    have next := hf.comp (Computable.succ.comp stage) question
    have here := hf.comp stage question
    exact ((Primrec.dom_bool₂ fun x y => x != y).to_comp).comp next here
  obtain ⟨index, hindex, spec⟩ := exists_halting_index hlater
  -- search for a stage after which nothing changes, with the oracle
  have test : ComputableIn₂ {charFn haltingSet} fun q n : ℕ => !decide (index (Nat.pair q n) ∈ haltingSet) := by
    have inside := RelComp.mem_comp (O := {charFn haltingSet}) (A := haltingSet) (mem_singleton _)
      (f := fun p : ℕ × ℕ => index (Nat.pair p.1 p.2))
      (hindex.comp (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)).computableIn
    exact RelComp.ofPrimrec Primrec.not inside
  have search := RelComp.rfind' test
  have steady (q n : ℕ) (quiet : index (Nat.pair q n) ∉ haltingSet) : f n q = v q := by
    have never (i : ℕ) : f (n + i + 1) q = f (n + i) q := by
      by_contra changed
      refine quiet ((spec _).mpr ⟨i, ?_⟩)
      simp only [later, Nat.unpair_pair, bne_iff_ne]
      exact changed
    have constant (i : ℕ) : f (n + i) q = f n q := by
      induction i with
      | zero => rfl
      | succ i ih => exact (never i).trans ih
    obtain ⟨start, final⟩ := eventually_atTop.mp (settles q)
    exact (constant start).symm.trans (final _ (Nat.le_add_left _ _))
  have total (q : ℕ) : (Nat.rfind fun n => Part.some (!decide (index (Nat.pair q n) ∈ haltingSet))).Dom := by
    obtain ⟨start, constant⟩ := eventually_atTop.mp (settles q)
    have never : index (Nat.pair q start) ∉ haltingSet := by
      rw [spec]
      rintro ⟨n, changes⟩
      simp only [later, Nat.unpair_pair, bne_iff_ne] at changes
      exact changes ((constant _ (by omega)).trans (constant _ (by omega)).symm)
    exact Nat.rfind_dom'.mpr ⟨start, Part.mem_some_iff.mpr (by simp [never]), fun _ => trivial⟩
  have result : RecursiveIn {charFn haltingSet} fun q : ℕ =>
      (Nat.rfind fun n => Part.some (!decide (index (Nat.pair q n) ∈ haltingSet))).map fun n => f n q :=
    RelComp.map search (show ComputableIn₂ {charFn haltingSet} fun q n : ℕ => f n q from
      (hf.comp Computable.snd Computable.fst).computableIn)
  refine result.of_eq fun q => ?_
  have found := Nat.rfind_spec (Part.get_mem (total q))
  refine Part.eq_some_iff.mpr (Part.mem_map_iff _ |>.mpr ⟨_, Part.get_mem (total q), ?_⟩)
  refine steady q _ ?_
  have := Part.mem_some_iff.mp found
  simpa using this.symm

/-- **Whoever can bound the time of the last change can compute the final answers.** -/
theorem computable_of_bound {f : ℕ → ℕ → Bool} (hf : Computable₂ f) {v : ℕ → Bool} {bound : ℕ → ℕ}
    (hb : Computable bound) (final : ∀ q, ∀ n ≥ bound q, f n q = v q) : Computable v :=
  (hf.comp hb Computable.id).of_eq fun q => final q _ le_rfl

/-- **Some program settles although no program bounds the time of its last changes.**  It answers no to
"does program `q` halt?" until it sees it halt.  Each yes is final and comes with a proof; no program can say
of each no when to believe it. -/
theorem exists_settling_without_bound :
    ∃ (f : ℕ → ℕ → Bool) (v : ℕ → Bool), Computable₂ f ∧ Settles f v ∧ (∀ q, price f q ≤ 1) ∧
      ¬ ∃ bound : ℕ → ℕ, Computable bound ∧ ∀ q, ∀ n ≥ bound q, f n q = v q := by
  classical
  let f (n q : ℕ) : Bool := (Code.evaln n (Denumerable.ofNat Code q) 0).isSome
  have hf : Primrec₂ f := Primrec.option_isSome.comp (Code.primrec_evaln.comp
    (Primrec.pair (Primrec.pair Primrec.fst ((Primrec.ofNat Code).comp Primrec.snd)) (Primrec.const 0)))
  have stays (n q : ℕ) (yes : f n q = true) : f (n + 1) q = true := by
    obtain ⟨x, value⟩ := Option.isSome_iff_exists.mp yes
    exact Option.isSome_iff_exists.mpr ⟨x, Code.evaln_mono (Nat.le_succ n) value⟩
  obtain ⟨cheap, v, settles, yes_iff⟩ := settles_of_persistent stays
  refine ⟨f, v, hf.to_comp, settles, cheap, ?_⟩
  rintro ⟨bound, hb, final⟩
  have computable := computable_of_bound hf.to_comp hb final
  have decides (q : ℕ) : v q = true ↔ (Code.eval (Denumerable.ofNat Code q) 0).Dom := by
    rw [yes_iff]
    constructor
    · rintro ⟨n, yes⟩
      obtain ⟨x, value⟩ := Option.isSome_iff_exists.mp yes
      exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound value⟩
    · intro halts
      obtain ⟨k, shown⟩ := Code.evaln_complete.mp (Part.get_mem halts)
      exact ⟨k, Option.isSome_iff_exists.mpr ⟨_, shown⟩⟩
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.mpr
    ⟨fun c => v (Encodable.encode c), computable.comp Computable.encode, ?_⟩)
  funext c
  have := decides (Encodable.encode c)
  rw [Denumerable.ofNat_encode] at this
  exact propext this.symm

end Mettapedia.Computability.EffectivelyClosed
