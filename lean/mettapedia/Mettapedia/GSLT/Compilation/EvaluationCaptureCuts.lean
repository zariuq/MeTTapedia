module

public import Mettapedia.GSLT.Compilation.Uniform.LoweringStrengthening

/-! # The finite sequence of lower goals for a restrictive capture

Number the surrounding binders from the innermost. The native generator
tests withheld slots from high to low so that deleting one leaves the
indices of every pending test intact. The sequence accepts exactly the
image of restoring those binders. Its intermediate Transform rows can be
arbitrary expressions; the two typed endpoints determine the compaction.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationCaptureCuts
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Substitution (lowerBVars? liftBVars lowerBVars?_eq_some_iff)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (encode numeral)
open Uniform.DemandTransformation (Clause Derives)
open Uniform.ScopeClauses (LowerProgram lowerRelation lift_complete lift_sound lower_lift lift_lower)

def cuts (kept : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if n ∈ kept then cuts kept n else n :: cuts kept n

theorem mem_cuts (kept : List Nat) (size index : Nat) :
    index ∈ cuts kept size ↔ index < size ∧ index ∉ kept := by
  induction size with
  | zero => simp [cuts]
  | succ n ih =>
    by_cases keep : n ∈ kept <;> simp [cuts,keep,ih] <;> grind

theorem sorted_cuts (kept : List Nat) (size : Nat) : (cuts kept size).Pairwise (· > ·) := by
  induction size with
  | zero => exact .nil
  | succ n ih =>
    by_cases keep : n ∈ kept
    · simpa [cuts,keep] using ih
    · simpa only [cuts,keep,ite_false,List.pairwise_cons] using
        (And.intro (fun j (m : j ∈ cuts kept n) => ((mem_cuts ..).mp m).1) ih)

def strengthen : List Nat → Pattern → Option Pattern
  | [],p => some p
  | i::is,p => (lowerBVars? i 1 p).bind (strengthen is)

def restore : List Nat → Pattern → Pattern
  | [],p => p
  | i::is,p => liftBVars i 1 (restore is p)

theorem strengthen_iff (is : List Nat) (p q : Pattern) :
    strengthen is p = some q ↔ restore is q = p := by
  induction is generalizing p with
  | nil => exact Option.some_inj.trans eq_comm
  | cons i is ih =>
    simp only [strengthen,restore,Option.bind_eq_some_iff,ih,lowerBVars?_eq_some_iff]
    constructor
    · rintro ⟨mid,fwd,rfl⟩; exact fwd
    · intro same; exact ⟨_,same,rfl⟩

theorem refused_iff (kept : List Nat) (size : Nat) (p : Pattern) :
    strengthen (cuts kept size) p = none ↔ ∀ q, restore (cuts kept size) q ≠ p := by
  constructor
  · intro missing q eq; have present := (strengthen_iff _ _ _).mpr eq; rw [missing] at present; contradiction
  · intro absent
    cases h : strengthen (cuts kept size) p with
    | none => rfl
    | some q => exact (absent q ((strengthen_iff _ _ _).mp h)).elim

inductive Goals (R : Relations) (program : List Clause) : List Nat → Expr → Expr → Prop
  | nil (x : Expr) : Goals R program [] x x
  | cons {i is x mid out} (first : Derives R program lowerRelation (.app (.app (numeral i) (numeral 1)) x) mid)
      (rest : Goals R program is mid out) : Goals R program (i::is) x out

variable {R : Relations} {program : List Clause}

/-- An arbitrary sequence of real lower judgments ending at a typed term
determines its entire original encoded input, without a typing assumption
on any intermediate result. -/
theorem goals_exact (laws : LowerProgram program) (is : List Nat) (x : Expr) (q : Pattern) :
    Goals R program is x (encode q) ↔ x = encode (restore is q) := by
  induction is generalizing x with
  | nil =>
    constructor
    · intro e; cases e; rfl
    · rintro rfl; exact .nil _
  | cons i is ih =>
    constructor
    · intro e
      cases e with
      | cons first later =>
        obtain rfl := (ih _).mp later
        obtain ⟨depth,lowered⟩ := first
        obtain ⟨n,lifted⟩ := lower_lift laws depth _ _ _ lowered
        exact lift_sound laws.scope n i 1 (restore is q) x lifted
    · rintro rfl
      obtain ⟨depth,lifted⟩ := lift_complete (R := R) laws.scope i 1 (restore is q)
      exact .cons (lift_lower laws depth (numeral i) 1 _ _ lifted) ((ih _).mpr rfl)

theorem emitted_strengthening (laws : LowerProgram program) (kept : List Nat) (size : Nat) (p q : Pattern) :
    Goals R program (cuts kept size) (encode p) (encode q) ↔ strengthen (cuts kept size) p = some q := by
  rw [goals_exact laws,strengthen_iff]
  exact RootRewritesOnTheStep.encode_injective.eq_iff.trans eq_comm

theorem full_spine {kept : List Nat} {n : Nat} (perm : kept.Perm (List.range n)) : cuts kept n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i h
  obtain ⟨small,absent⟩ := (mem_cuts ..).mp h
  exact absent (perm.mem_iff.mpr (List.mem_range.mpr small))

#guard cuts [2,0] 4 == [3,1]
#guard strengthen (cuts [0] 2) (.apply "Out" [.bvar 0,.bvar 2]) == some (.apply "Out" [.bvar 0,.bvar 1])
#guard (strengthen (cuts [0] 2) (.apply "Out" [.bvar 0,.bvar 1])).isNone
#guard strengthen (cuts [] 2) (.lambda none (.apply "Out" [.bvar 0,.bvar 3])) ==
  some (.lambda none (.apply "Out" [.bvar 0,.bvar 1]))
#print axioms emitted_strengthening
end Mettapedia.GSLT.Compilation.EvaluationCaptureCuts
