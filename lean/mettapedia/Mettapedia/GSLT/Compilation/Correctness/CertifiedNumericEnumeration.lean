module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReplayCodes
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceCofinal
public import Mettapedia.Computability.CodedRelations

/-!
# Semidecision of scoped judgments on codes

At stage n we test the finite prefix of receipt codes and the finite
prefixes of primitive evidence simultaneously. A successful stage
reconstructs the exact dependent derivation. Every derivation whose
assignments are scoped and supported on its declared names eventually
has such a receipt at every later stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL
open EngineCoded.Schematic (TuplesComputable)
open EngineCoded.Schematic.Uniform
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

def scan (g : Gate) (rs : Table) (q : Goal) (n : Nat) : List Receipt :=
  (receipts.upTo n).filter (fun p => verify g rs (q,p))

theorem scanned (f : Family) (q : f.Question) (n : Nat) (p : Receipt) :
    p ∈ scan f.gate (table f) (goal f q) n ↔
      p ∈ receipts.upTo n ∧ (f.replay q p).isSome := by
  rw [scan,List.mem_filter,verify_iff]

variable (s : Steps)

def agenda (n : Nat) (q : s.system.Judgment) : List Receipt :=
  scan (s.atBound n).gate (table (s.atBound 0)) (goal (s.atBound 0) q) n

theorem recovered {q : s.system.Judgment} (d : Derivation s.system q) :
    s.Representable d ↔
      ∃ (p : Receipt) (start : Nat), ∀ n ≥ start, p ∈ agenda s n q ∧
        (s.atBound n).replay q p = some d := by
  constructor
  · intro proper
    obtain ⟨p,k,found⟩ := (s.recovery d).mp proper
    refine ⟨p,max k (code p + 1),fun n le => ?_⟩
    have read := (found n (le_trans (le_max_left ..) le)).2
    exact ⟨(scanned (s.atBound n) q n p).mpr ⟨receipts.mem_upTo _ (by omega),
      Option.isSome_iff_exists.mpr ⟨d,read⟩⟩,read⟩
  · rintro ⟨p,k,found⟩
    exact (s.recovery d).mpr ⟨p,_,s.stable (found k le_rfl).2⟩

abbrev Provable (q : s.system.Judgment) := ∃ d : Derivation s.system q, s.Representable d

theorem agenda_iff (q : s.system.Judgment) :
    Provable s q ↔ ∃ n, (agenda s n q).isEmpty = false := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨p,k,seen⟩ := (recovered s d).mp h
    exact ⟨k,by simpa using List.ne_nil_of_mem (seen k le_rfl).1⟩
  · rintro ⟨n,h⟩
    obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil _ (show agenda s n q ≠ [] by simpa using h)
    obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp ((scanned (s.atBound n) q n p).mp mem).2
    exact ⟨d,(s.recovery d).mpr ⟨p,_,s.stable hit⟩⟩

variable {ι β : Type} [Coded ι] [Coded β]

theorem scan_computable {g : ι → Gate} (guards : GateComputable g) :
    CodeComputable fun z : ι × Table × Goal × Nat => scan (g z.1) z.2.1 z.2.2.1 z.2.2.2 :=
  list_filter (test := fun z p => verify (g z.1) z.2.1 (z.2.2.1,p))
    (receipts.upTo_computable.comp (snd.comp (snd.comp snd)))
    ((verify_computable guards).comp (pair (fst.comp fst)
      (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst))) snd))))

theorem decides {test : ι × β → Bool} (effective : CodeComputable test) :
    DecidableOnCodes fun i x => test (i,x) = true := by
  obtain ⟨track,comp,eq⟩ := effective
  refine ⟨fun z => track (Nat.pair z.1 z.2) == 1,
    Primrec.beq.to_comp.comp (comp.comp Primrec₂.natPair.to_comp) (Computable.const 1),?_⟩
  intro i x
  have same := eq (i,x)
  rw [code_pair] at same
  dsimp only at same ⊢
  rw [same]
  cases test (i,x) <;> decide

theorem decidable {f : ι → Family} (guard : GateComputable fun i => (f i).gate)
    (rs : CodeComputable fun i => table (f i)) {q : ∀ i, (f i).Question}
    (targets : CodeComputable fun i => goal (f i) (q i)) :
    DecidableOnCodes fun i p => ((f i).replay (q i) p).isSome :=
  (decides ((verify_computable guard).comp
    (pair fst (pair (rs.comp fst) (pair (targets.comp fst) snd))))).of_iff
    (fun i p => verify_iff (f i) (q i) p)

def policy : Paths.Mode → Nat
  | .presentation => 0
  | .declared => 1
  | .modulo => 2

variable {family : ι → Steps}
    (env : TuplesComputable fun i => (family i).env)
    (object : CodeComputable fun i => Conversion.dataOf (family i).language)
    (mode : CodeComputable fun i => policy (family i).mode)

include env object mode in
theorem stages : GateComputable fun z : ι × Nat => ((family z.1).atBound z.2).gate := by
  unfold GateComputable
  have kind : CodeComputable fun z : (ι × Nat) × Test => policy (family z.1.1).mode :=
    mode.comp (fst.comp fst)
  refine (CodeComputable.ite (nat_eq kind (const 0)) (generated env object .presentation)
    (CodeComputable.ite (nat_eq kind (const 1)) (generated env object .declared)
      (generated env object .modulo))).of_eq ?_
  rintro ⟨⟨i,n⟩,c⟩
  dsimp only [Steps.atBound,Steps.supplied]
  cases h : (family i).mode <;> rfl

variable (rules : CodeComputable fun i => table ((family i).atBound 0))
    {question : ∀ i, β → (family i).system.Judgment}
    (asked : CodeComputable fun z : ι × β => goal ((family z.1).atBound 0) (question z.1 z.2))

include env object mode rules asked in
theorem agenda_computable :
    CodeComputable fun z : Nat × ι × β => agenda (family z.2.1) z.1 (question z.2.1 z.2.2) :=
  (scan_computable (stages env object mode)).comp
    (pair (pair (fst.comp snd) fst) (pair (rules.comp (fst.comp snd)) (pair (asked.comp snd) fst)))

include env object mode rules asked in
theorem enumerable :
    EnumerableOnCodes fun i b => Provable (family i) (question i b) := by
  let test := fun n (z : ι × β) => decide (0 < (agenda (family z.1) n (question z.1 z.2)).length)
  refine enumerable_of_test (test := test)
    (nat_lt (const 0) (list_length (agenda_computable env object mode rules asked))) ?_
  intro i b
  simp [test,agenda_iff,List.length_pos_iff]

/-- In a single installed system, one can vary both the context of
hypotheses and the proposed conclusion. -/
scoped instance {n : Nat} : Coded (Fin n) := ⟨Fin.val⟩

theorem fixed (relations : CodeComputable₂ s.env.tuples) :
    EnumerableOnCodes fun (ctx : Nat × List (s.atBound 0).J) (j : (s.atBound 0).J) =>
      Provable s ⟨ctx.1,ctx.2,j⟩ := by
  have encode : CodeComputable (fact (s.atBound 0)) :=
    ⟨_root_.id,Computable.id,fun _ => rfl⟩
  exact enumerable (ι := Nat × List (s.atBound 0).J) (β := (s.atBound 0).J)
    (family := fun _ => s)
    (question := fun ctx j => ⟨ctx.1,ctx.2,j⟩)
    (relations.comp snd) (const _) (const _) (const _)
    (pair (fst.comp fst) (pair (list_map (image := fun _ => fact (s.atBound 0))
      (snd.comp fst) (encode.comp snd)) (encode.comp snd)))

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
