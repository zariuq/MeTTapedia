module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceCompleteness
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.DecodingBounds

/-!
# Increasing the assignment budget and proof depth together

Every proposed value table is a list of names, abstraction widths and
native patterns, including open terms. The existing schematic decoder
provides a uniform numbering. Its finite prefixes are computable on codes.
This property concerns generation. Judgments additionally use the
selected family's primitive tests.

The search at a bound is finite. Its union covers each replayable
receipt and each supported dependent derivation. Failure at a particular
bound gives no refusal of the unbounded question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.OSLF.MeTTaIL Syntax PatternCode EngineCoded.Schematic
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.Computability

def valuesDecoder : Decoder Values := Decoder.list (Decoder.pair string (Decoder.pair Decoder.nat pattern))

theorem assignments_computable : CodeComputable valuesDecoder.upTo :=
  valuesDecoder.upTo_computable

theorem assignment_bound (n : Nat) : code (valuesDecoder.read n) ≤ n := by
  show code ((Denumerable.ofNat (List ℕ) n).map fun m =>
    (string.read m.unpair.1,m.unpair.2.unpair.1,pattern.read m.unpair.2.unpair.2)) ≤ n
  rw [code_list,List.map_map]
  refine encode_map_le _ (fun m => ?_) n
  simp only [Function.comp_apply,code_pair,code_string,code_nat,code_pattern]
  exact pair_le_unpair (string_read_le _) (pair_le_unpair le_rfl (pattern_read_le _))

def proposals (b : Nat) : Family.Offers := fun _ => valuesDecoder.upTo b

theorem offers_iff (b i : Nat) (args : Values) :
    args ∈ proposals b i ↔ code args < b := by
  constructor
  · intro h
    obtain ⟨index,inside,rfl⟩ := List.mem_map.mp h
    exact (assignment_bound index).trans_lt (List.mem_range.mp inside)
  · exact valuesDecoder.mem_upTo _

namespace Receipt

mutual
def need : Receipt → Nat
  | .hyp _ => 1
  | .rule _ args kids => max (code args) (maximum kids) + 1
def maximum : List Receipt → Nat
  | [] => 0
  | d :: ds => max d.need (maximum ds)
end

theorem within {ds : List Receipt} {d : Receipt} (h : d ∈ ds) : d.need ≤ maximum ds := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    rw [maximum]
    rcases List.mem_cons.mp h with rfl | later
    · exact le_max_left _ _
    · exact le_trans (ih later) (le_max_right _ _)

theorem eligible (p : Receipt) (b n : Nat) (large : p.need ≤ b) (deep : p.need ≤ n) :
    Family.Eligible (proposals b) n p := by
  induction n generalizing p with
  | zero => cases p <;> simp [need] at deep
  | succ n ih =>
    cases p with
    | hyp => simp [Family.Eligible]
    | rule i args ds =>
      rw [need] at large deep
      rw [Family.Eligible,offers_iff]
      refine ⟨by omega,fun d hit => ?_⟩
      have h := within hit
      exact ih _ (by omega) (by omega)

end Receipt

namespace Family

variable (f : Family) {q : f.system.Judgment}

def level (n : Nat) (q : f.Question) := f.search (proposals n) n q

theorem receipt {d : Derivation f.system q} {p : Receipt} (checked : f.replay q p = some d)
    {n : Nat} (enough : p.need ≤ n) :
    p ∈ f.level n q :=
  (f.search_iff ..).mpr ⟨p.eligible _ _ enough enough,Option.isSome_of_eq_some checked⟩

theorem all_receipts (p : Receipt) (a : Answer) :
    (∃ n, p ∈ f.query (proposals n) n a) ↔ f.check p = some a := by
  constructor
  · rintro ⟨_,hit⟩
    exact ((f.discover_iff ..).mp hit).2
  · intro yes
    exact ⟨p.need,(f.discover_iff ..).mpr ⟨p.eligible _ _ le_rfl le_rfl,yes⟩⟩

/-- A common finite bound exists because each individual derivation
uses finitely many premise positions at every node. The argument does
not require a bound on the number of alternative derivations. -/
theorem finite {d : Derivation f.system q} (ok : f.FiniteSupport d) :
    ∃ k, ∀ b ≥ k, ∀ n ≥ k, f.Fits (proposals b) d n := by
  induction d with
  | @node q r ds ih =>
    obtain ⟨root,child⟩ := ok
    have localBound : ∃ k, ∀ b ≥ k, f.Available (proposals b) r := by
      cases r with
      | inl => exact ⟨0,fun _ _ => root⟩
      | inr h =>
        obtain ⟨i,inst⟩ := h
        obtain ⟨args,represented⟩ := root
        exact ⟨code args + 1,fun b large =>
          ⟨args,(offers_iff ..).mpr large,represented⟩⟩
    obtain ⟨k,large⟩ := localBound
    choose bounds enough using fun i : Fin (f.layout.count r) =>
      ih (f.layout.port r i) (child _)
    let top := Finset.univ.sup bounds
    refine ⟨max k top + 1,fun b hb n hn => ⟨by omega,large b (by omega),?_⟩⟩
    intro i
    obtain ⟨j,rfl⟩ := (f.layout.port r).surjective i
    have le : bounds j ≤ top := Finset.le_sup (f := bounds) (Finset.mem_univ _)
    exact enough j b (by omega) (n-1) (by omega)

/-- Exact recovery, with one and the same submitted proof at every
later bound. -/
theorem recovery (d : Derivation f.system q) :
    f.FiniteSupport d ↔
      ∃ (p : Receipt) (start : Nat), f.replay q p = some d ∧
        ∀ n ≥ start, p ∈ f.level n q := by
  constructor
  · intro yes
    obtain ⟨k,complete⟩ := f.finite yes
    obtain ⟨p,_,checked⟩ := (f.exact_recovery _ _ _).mpr (complete k le_rfl k le_rfl)
    exact ⟨p,p.need,checked,fun _ le => f.receipt checked le⟩
  · rintro ⟨p,k,checked,found⟩
    exact f.fits_supported _ ((f.search_exact _ _ _).mp ⟨p,found k le_rfl,checked⟩)

theorem proves (j : f.J) :
    (∃ n, f.level n (f.root j) ≠ []) ↔
      ∃ d : f.Evidence (f.root j), f.FiniteSupport d := by
  constructor
  · rintro ⟨n,answer⟩
    obtain ⟨p,here⟩ := List.exists_mem_of_ne_nil _ answer
    obtain ⟨d,seen⟩ := Option.isSome_iff_exists.mp ((f.search_iff ..).mp here).2
    exact ⟨d,f.fits_supported _ ((f.search_exact _ _ _).mp ⟨p,here,seen⟩)⟩
  · rintro ⟨d,supported⟩
    obtain ⟨_,k,_,found⟩ := (f.recovery d).mp supported
    exact ⟨k,List.ne_nil_of_mem (found k le_rfl)⟩

end Family
end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
