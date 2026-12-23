module

public import Mettapedia.Languages.MeTTa.Relay.MaterialDepth
public import Mettapedia.Languages.MeTTa.Relay.IndexExpansion
public import Mettapedia.Logic.HOL.Embedding.ZFSetBinaryDepth

/-!
# Changing a projection changes which depth is inhabited

The same arithmetic fold returns two adjacent halves. The consumer
chooses one projection. The source family declaration is unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.HalvingMeaning

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Computability FirstStop
open Mettapedia.Logic.HOL.Embedding ZFSetBinaryDepth
open ProductRecursion (Scope SortKey push extend Expr Unary)

abbrev input : Scope 1 := fun _ => .number
abbrev state := SortKey.pair .number .number
abbrev localIndex := push input .number

def adjacent : Expr localIndex state :=
  .fold (.pair .zero .zero)
    (.pair (.right (.var 0)) (.succ (.left (.var 0))))
    (.var 0)

def choose (upper : Bool) : Unary :=
  let pair : Expr input state := .bind (.var 0) adjacent
  if upper then .right pair else .left pair

theorem adjacent_value (n : ℕ) :
    adjacent.eval (extend (Γ := input) (a := .number) (fun _ => n) n) = halves n := by
  change Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun _ q => (q.2,q.1+1)) n = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [halves,← ih]

theorem lower (n : ℕ) : MaterialDepth.step (choose false) n = n / 2 :=
  congrArg Prod.fst ((adjacent_value n).trans (halves_eq n))

theorem upper (n : ℕ) : MaterialDepth.step (choose true) n = (n+1) / 2 :=
  congrArg Prod.snd ((adjacent_value n).trans (halves_eq n))

theorem termination (b : Bool) :
    WellFounded (Depends MaterialDepth.done (MaterialDepth.step (choose b))) := by
  apply Subrelation.wf _ Nat.lt_wfRel.wf
  rintro _ y ⟨notDone,rfl⟩
  unfold MaterialDepth.done at notDone
  change MaterialDepth.step (choose b) y < y
  cases b
  · rw [lower]; omega
  · rw [upper]; omega

theorem downward (n : ℕ) :
    MaterialDepth.inhabited (choose false) n n.log2 := by
  rw [MaterialDepth.material_iff]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split
    · rw [FirstStop.at_next,lower]
      exact ⟨by unfold MaterialDepth.done; omega,ih _ (by omega)⟩
    · rw [FirstStop.at_zero]; unfold MaterialDepth.done; omega

def ceilDepth (n : ℕ) := if n ≤ 1 then 0 else (n-1).log2+1

theorem ceil_step {n : ℕ} (h : 2 ≤ n) : ceilDepth n = ceilDepth ((n+1)/2)+1 := by
  by_cases small : n = 2
  · subst n; rfl
  · have eq : (n-1)/2 = (n+1)/2-1 := by omega
    rw [ceilDepth,ite_eq_right (by omega : ¬n ≤ 1),Nat.log2_def (n-1),
        ite_eq_left (by omega : 2 ≤ n-1),ceilDepth,
        ite_eq_right (by omega : ¬(n+1)/2 ≤ 1),eq]

theorem upward (n : ℕ) :
    MaterialDepth.inhabited (choose true) n (ceilDepth n) := by
  rw [MaterialDepth.material_iff]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 1
    · rw [ceilDepth,ite_eq_left small,FirstStop.at_zero]; exact small
    rw [ceil_step (by omega : 2 ≤ n),FirstStop.at_next,upper]
    exact ⟨small,ih _ (by omega)⟩

theorem stopping_time (b : Bool) (n k : ℕ) :
    MaterialDepth.inhabited (choose b) n k ↔ (if b then ceilDepth n else n.log2) = k := by
  have law : MaterialDepth.inhabited (choose b) n (if b then ceilDepth n else n.log2) := by
    cases b
    · exact downward _
    · exact upward _
  exact ⟨fun h => ((MaterialDepth.total_iff _).mpr (termination b) n).unique law h,
         fun h => h ▸ law⟩

theorem three :
    (MaterialDepth.inhabited (choose false) 3 1 ∧ ¬MaterialDepth.inhabited (choose true) 3 1) ∧
    (MaterialDepth.inhabited (choose true) 3 2 ∧ ¬MaterialDepth.inhabited (choose false) 3 2) := by
  simp only [stopping_time]
  decide

open Mettapedia.Logic.HOL.Embedding.ZFSetTraceProducts (traceApp)
open Mettapedia.Logic.HOL.Embedding.ZFSetWellFoundedRecursion (logSet)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation (numeral)

theorem graph (n k : ℕ) :
    MaterialDepth.inhabited (choose false) n k ↔ traceApp logSet (numeral.{0} n) = numeral.{0} k := by
  rw [← derives_material,derives_iff,stopping_time]; rfl

open SignatureFormation (Binding)

def pair : Binding :=
  ⟨`halves, .pi (.const `Nat) (.sigma (.const `Nat) (.const `Nat)),
    .lamBare (.app (.app (.app (.app (.const `IndG)
      (.lamBare (.sigma (.const `Nat) (.const `Nat)))) (.pair (.const `zero) (.const `zero)))
      (.lamBare (.lamBare (.pair (.snd (.var 0)) (.app (.const `succ) (.fst (.var 0)))))))
      (.var 0)),false⟩

def projection (b : Bool) : Binding :=
  let v : ATm Nat 1 := .app (.const `halves) (.var 0)
  ⟨`half,.pi (.const `Nat) (.const `Nat),.lamBare (if b then .snd v else .fst v),false⟩

def original : InductionArticle.Article :=
  let two {n} (x : Tm Nat n) := Tm.app (.const `succ) (.app (.const `succ) x)
  let N := Tm.const (Head := Nat) (n := 0) `Nat
  ⟨`Depth,0,.pi N (.pi (.const `Nat) (.head 0)),[
    ⟨`«small-zero»,MaterialDepth.depth (.const `zero) (.const `zero),[]⟩,
    ⟨`«small-one»,MaterialDepth.depth (.app (.const `succ) (.const `zero)) (.const `zero),[]⟩,
    ⟨`halve,.pi N (.pi (.const `Nat) (.pi
         (MaterialDepth.depth (.app (.const `half) (two (.var 1))) (.var 0))
         (MaterialDepth.depth (two (.var 2)) (.app (.const `succ) (.var 1))))),
      [.data,.data,.child]⟩]⟩

theorem projection_case (b : Bool) :
    IndexExpansion.openArticle original [pair,projection b] = MaterialDepth.source (choose b) := by
  cases b <;>
    simp [IndexExpansion.openArticle,IndexExpansion.present,IndexExpansion.entry,
       IndexExpansion.compile,IndexExpansion.addBody,original,pair,projection,
       ConstantExpansion.expand,MaterialDepth.source,MaterialDepth.depth,
       MaterialDepth.next,MaterialDepth.num,MaterialDepth.z,ATm.erase,liftClosed,rename] <;> rfl

end Mettapedia.Languages.MeTTa.Relay.HalvingMeaning
