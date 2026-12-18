module

public import Mettapedia.Languages.Lean.KernelModule.DerivationControls
meta import Mettapedia.Languages.Lean.KernelModule.Source

/-!
# Left shifts of zero in the written kernel

The zero rule needs no derived premise or host fact at any shift
amount. On readable inputs its answer is the only possible one.
Positive inputs cannot give that answer.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Controls (T atom args)

private theorem represented (v : KVal) : ∃ t : T, evalTerm kEval t = some v := by
  suffices ∀ (vs : List KVal) (ts : List T), sequenceOption (ts.map (evalTerm kEval)) = some vs →
      ∃ t : T, evalTerm kEval t = some (vs.foldl KVal.app v) from this [] [] rfl
  induction v with
  | atom c =>
    intro vs ts read
    exact ⟨mkApp c ts,(evalTerm_mkApp_eq_some _).mpr ⟨vs,read,rfl⟩⟩
  | app f a ihf iha =>
    intro vs ts read
    obtain ⟨t,ht⟩ := iha [] [] rfl
    exact ihf (a :: vs) (t :: ts) (by rw [List.map_cons,ht,sequenceOption_cons_some,read]; rfl)

theorem Read.num_zero_iff {v : KVal} : Read.num v = some 0 ↔ v = .atom "num.zero" := by
  constructor
  · intro read
    unfold Read.num at read
    split at read
    · rfl
    · exact False.elim (Nat.lt_irrefl _ (Read.pos_pos _ read))
    · cases read
  · rintro rfl
    rfl

theorem Returns.shiftLeft_zero_iff {h : Host} {facts : Facts} {a b w : KVal} {n k : ℕ}
    (result : Returns facts "num.shiftLeft" [a,b] w)
    (host : HostOK (hostRelations h) facts) (left : Read.num a = some n)
    (amount : Read.num b = some k) : w = .atom "num.zero" ↔ n = 0 := by
  have observed := result.sound host
  rw [Data.Heads.numShiftLeft (S := specs h)] at observed
  rw [← Read.num_zero_iff,observed n k left amount,Option.some.injEq,Nat.shiftLeft_eq_zero_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem zero_shiftLeft (facts : Facts) (b : T) :
    Derives (rowRule rows) facts (mkApp "num.shiftLeft" [atom "num.zero",b]) (atom "num.zero") := by
  refine derives_iff.mpr ⟨⟨kernel_site% "NUM-SHIFTLEFT-ZERO", by rw [rows_length]; decide⟩,
    args [b],?_,?_,?_⟩
  · change _ = (args [b]).applyTerm (mkApp "num.shiftLeft" [atom "num.zero",.var 0])
    simp only [atom,applyTerm_mkApp,List.map_cons,List.map_nil]
    rfl
  · change _ = (args [b]).applyTerm (mkApp "num.zero" [])
    rw [applyTerm_mkApp]
    rfl
  · intro p hp
    change p ∈ ([] : List (FPremise _)) at hp
    cases hp

theorem zero_shiftLeft_iff {h : Host} {facts : Facts} {b w : KVal} {k : ℕ}
    (host : HostOK (hostRelations h) facts) (amount : Read.num b = some k) :
    Returns facts "num.shiftLeft" [.atom "num.zero",b] w ↔ w = .atom "num.zero" := by
  constructor
  · intro result
    exact (result.shiftLeft_zero_iff host (n := 0) rfl amount).mpr rfl
  · rintro rfl
    obtain ⟨t,ht⟩ := represented b
    refine ⟨[atom "num.zero",t],atom "num.zero",zero_shiftLeft facts t,?_,rfl⟩
    rw [List.map_cons,List.map_cons,ht]
    rfl

#print axioms Returns.shiftLeft_zero_iff
#print axioms zero_shiftLeft
#print axioms zero_shiftLeft_iff

end Mettapedia.Languages.Lean.KernelModule
