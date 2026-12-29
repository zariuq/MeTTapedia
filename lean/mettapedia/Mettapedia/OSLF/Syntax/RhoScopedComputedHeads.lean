module

public import Mettapedia.OSLF.Syntax.RhoScopedClassCodec
public import Mettapedia.OSLF.Syntax.RhoScopedDecodedConstructors
public import Mettapedia.OSLF.Syntax.RhoFiniteParallelSplits

/-!
# All constructor decompositions on the open rho quotient

A parallel opening uses subinventories modulo AC and unit. A quotation can
open at both process origins. Input, output and drop have at most one tuple
of arguments, read with their proper scopes. The zero case tests the unit
class. The six cases cover the complete intrinsic signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open WireCodec
open RhoFiniteParallelSplits

variable {s : Srt}

def splits (x : Process Γ) : List (Process Γ × Process Γ) :=
  (candidates x).sort (Binary.encodedLe (Codec.prod (classCodec Γ .pr) (classCodec Γ .pr)))

theorem splits_iff (x y z : Process Γ) : (y,z) ∈ splits x ↔ join y z = x := by
  rw [splits, Finset.mem_sort]
  exact (parallel_split_iff _ _ _).symm

def parArgs (parts : Process Γ × Process Γ) : Args sig (sig.arity Op.par) Γ :=
  .cons (representative parts.1) (.cons (representative parts.2) .nil)

def inArgs (parts : Input Γ) : Args sig (sig.arity Op.inp) Γ :=
  .cons (representative parts.1) (.cons (representative parts.2) .nil)

def outArgs (parts : Output Γ) : Args sig (sig.arity Op.out) Γ :=
  .cons (representative parts.1) (.cons (representative parts.2) .nil)

def quoteArgs (p : Process Γ) : Args sig (sig.arity Op.quo) Γ :=
  .cons (representative p) .nil

def dropArgs (n : Name Γ) : Args sig (sig.arity Op.drp) Γ :=
  .cons (representative n) .nil

def heads : {s : Srt} → (o : Op s) → TermQ rhoSourceE Γ s → List (Args sig (sig.arity o) Γ)
  | _, .nil, x => if equationClassTest x (zero Γ) then [.nil] else []
  | _, .par, x => (splits x).map parArgs
  | _, .inp, x =>
    ((recognize inputPattern (parseInput Γ) (encodeEquationClass x)).toList).map inArgs
  | _, .out, x =>
    ((recognize outputPattern (parseOutput Γ) (encodeEquationClass x)).toList).map outArgs
  | _, .quo, n => (origins n).map quoteArgs
  | _, .drp, x =>
    ((recognize dropPattern (parseDrop Γ) (encodeEquationClass x)).toList).map dropArgs

theorem heads_sound (o : Op s) (x : TermQ rhoSourceE Γ s) :
    ∀ a ∈ heads o x, project (.op o a) = x := by
  intro a ha
  cases o with
  | nil =>
    rw [heads] at ha
    split at ha
    · rename_i h
      rw [List.mem_singleton.mp ha]
      exact ((equationClassTest_true_iff _ _).mp h).symm
    · exact False.elim (List.not_mem_nil ha)
  | par =>
    obtain ⟨⟨y,z⟩,hm,rfl⟩ := List.mem_map.mp ha
    change join (project (representative y)) (project (representative z)) = x
    rw [project_representative, project_representative]
    exact (splits_iff _ _ _).mp hm
  | inp =>
    obtain ⟨⟨n,c⟩,hm,rfl⟩ := List.mem_map.mp ha
    change inputClass (project (representative n)) (project (representative c)) = x
    rw [project_representative, project_representative]
    apply canonical_encoding_injective
    rw [encode_input]
    exact (recognize_iff parse_input _ _).mp (Option.mem_toList.mp hm)
  | out =>
    obtain ⟨⟨n,p⟩,hm,rfl⟩ := List.mem_map.mp ha
    change outputClass (project (representative n)) (project (representative p)) = x
    rw [project_representative, project_representative]
    apply canonical_encoding_injective
    rw [encode_output]
    exact (recognize_iff parse_output _ _).mp (Option.mem_toList.mp hm)
  | quo =>
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ha
    change quote (project (representative p)) = x
    rw [project_representative]
    exact (origins_iff _ _).mp hm
  | drp =>
    obtain ⟨n,hm,rfl⟩ := List.mem_map.mp ha
    change drop (project (representative n)) = x
    rw [project_representative]
    apply canonical_encoding_injective
    rw [encode_drop]
    exact (recognize_iff parse_drop _ _).mp (Option.mem_toList.mp hm)

theorem heads_complete : ∀ {s : Srt} (o : Op s) (a : Args sig (sig.arity o) Γ),
    ∃ b ∈ heads o (project (.op o a)), EqArgs rhoSourceE a b
  | _, .nil, .nil => by
    refine ⟨.nil, ?_, .nil⟩
    change Args.nil ∈ heads Op.nil (zero Γ)
    rw [heads, ite_eq_left ((equationClassTest_true_iff _ _).mpr rfl)]
    exact .head _
  | _, .par, .cons p (.cons q .nil) =>
    ⟨_, List.mem_map.mpr ⟨(project p, project q), (splits_iff _ _ _).mpr rfl, rfl⟩,
      .cons (representative_equation p).symm (.cons (representative_equation q).symm .nil)⟩
  | _, .inp, .cons n (.cons c .nil) => by
    refine ⟨inArgs (project n, project c), List.mem_map.mpr ⟨_, ?_, rfl⟩,
      .cons (representative_equation n).symm (.cons (representative_equation c).symm .nil)⟩
    apply Option.mem_toList.mpr
    exact (recognize_iff parse_input _ _).mpr (encode_input _ _).symm
  | _, .out, .cons n (.cons p .nil) => by
    refine ⟨outArgs (project n, project p), List.mem_map.mpr ⟨_, ?_, rfl⟩,
      .cons (representative_equation n).symm (.cons (representative_equation p).symm .nil)⟩
    apply Option.mem_toList.mpr
    exact (recognize_iff parse_output _ _).mpr (encode_output _ _).symm
  | _, .quo, .cons p .nil =>
    ⟨_, List.mem_map.mpr ⟨project p, (origins_iff _ _).mpr rfl, rfl⟩,
      .cons (representative_equation p).symm .nil⟩
  | _, .drp, .cons n .nil => by
    refine ⟨dropArgs (project n), List.mem_map.mpr ⟨_, ?_, rfl⟩,
      .cons (representative_equation n).symm .nil⟩
    apply Option.mem_toList.mpr
    exact (recognize_iff parse_drop _ _).mpr (encode_drop _).symm

end Mettapedia.OSLF.Binding.RhoScopedSearch

