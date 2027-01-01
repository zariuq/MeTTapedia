module

public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzBounds
public import Mettapedia.Machines.TIsa.EquationCompiler.RegionVisits
import Mathlib.Tactic.FinCases

/-!
# Checked Collatz turns in the region language

A writable frame of four words holds an answer in slot zero, or all
four parameters on a pause or handoff. The register updates take
place only after the signed guards pass. Both reset expressions use
the old index. The odd branch checks both ends of the interval on
which the multiplication and addition are safe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Region

open RegionWords (Cmd Store Run Binding Signal)
open Image (Window Fits save index)

def frame : Window := ⟨0,4⟩

def publish {tail : Bool} (tag : Word) : Cmd 4 tail :=
  .seq (.put frame.view (.const 0) (.var 0))
    (.seq (.put frame.view (.const 1) (.var 1))
      (.seq (.put frame.view (.const 2) (.var 2))
        (.seq (.put frame.view (.const 3) (.var 3))
          (.ret (.const tag)))))

def finish : Cmd 4 true :=
  .seq (.put frame.view (.const 0) (.var 3)) (.ret (.const 0))

def reset : Cmd 4 true :=
  .seq (.set 2 (.pair (.binary .add) (.var 0) (.const 1)))
    (.set 0 (.pair (.binary .add) (.var 0) (.const 1)))

def advance (e : RegionWords.Expr 4) : Cmd 4 true :=
  .seq (.set 2 e) (.set 3 (.pair (.binary .add) (.var 3) (.const 1)))

def oddStep : Cmd 4 true :=
  .branch (.pair (.compare .lessSigned) (.var 2) (.const (word (-tripleLimit))))
    (publish 2)
    (.branch (.pair (.compare .lessSigned) (.const (word tripleLimit)) (.var 2))
      (publish 2)
      (advance (.pair (.binary .add) (.pair (.binary .mulLo) (.const 3) (.var 2)) (.const 1))))

def turn : Cmd 4 true :=
  .branch (.pair (.compare .equal) (.var 0) (.var 1)) finish
    (.branch (.pair (.compare .equal) (.var 2) (.const 1))
      (.branch (.pair (.compare .equal) (.var 0) (.const (word largest))) (publish 2) reset)
      (.branch (.pair (.compare .equal) (.var 3) (.const (word largest))) (publish 2)
        (.branch (.pair (.binary .band) (.var 2) (.const 1)) oddStep
          (advance (.shift .rightSigned (.var 2) 1)))))

def saved (s : Store 4) : Store 4 :=
  let p := s.locals
  let h := save frame (save frame s.heap 0 (p 0)) 1 (p 1)
  ⟨p,save frame (save frame h 2 (p 2)) 3 (p 3)⟩

def returned (s : Store 4) (v : Word) : Store 4 :=
  ⟨s.locals,save frame s.heap 0 v⟩

variable {s : Store 4}

theorem published {tail : Bool} (fit : Fits frame s.heap) (tag : Word) :
    Run Binding.slot (publish (tail := tail) tag) s (saved s) (.ret .completed tag) ∧
    ∀ j : Fin 4, (saved s).heap.get frame.view (index j.val) = some (s.locals j) := by
  let a := save frame s.heap 0 (s.locals 0)
  let b := save frame a 1 (s.locals 1)
  let c := save frame b 2 (s.locals 2)
  have f1 : Fits frame a := ⟨fit.write,fit.room⟩
  have f2 : Fits frame b := ⟨fit.write,fit.room⟩
  have f3 : Fits frame c := ⟨fit.write,fit.room⟩
  have i0 : 0 < frame.size := by decide
  have i1 : 1 < frame.size := by decide
  have i2 : 2 < frame.size := by decide
  have i3 : 3 < frame.size := by decide
  constructor
  · refine .seq (t := ⟨s.locals,a⟩) (.put (fit.put i0 (s.locals 0))) ?_
    refine .seq (t := ⟨s.locals,b⟩) (.put (f1.put i1 (s.locals 1))) ?_
    refine .seq (t := ⟨s.locals,c⟩) (.put (f2.put i2 (s.locals 2))) ?_
    exact .seq (t := saved s) (.put (f3.put i3 (s.locals 3))) (.ret rfl)
  · intro j
    have bound : j.val < frame.size := j.isLt
    change (save frame c 3 (s.locals 3)).get _ _ = _
    rw [f3.readback i3 _ bound]
    unfold c
    rw [f2.readback i2 _ bound]
    unfold b
    rw [f1.readback i1 _ bound]
    unfold a
    rw [fit.readback i0 _ bound]
    fin_cases j <;> rfl

theorem answer_read (fit : Fits frame s.heap) (v : Word) :
    (returned s v).heap.get frame.view 0 = some v := by
  have pos : 0 < frame.size := by decide
  exact (fit.readback pos v pos).trans (ite_eq_left rfl)

def after (s : Store 4) : Result (Fin 4) Word → Store 4
  | .again p => ⟨p,s.heap⟩
  | .answer v => returned s v
  | .elsewhere => saved s

def signal : Result (Fin 4) Word → Signal true
  | .again _ => .next
  | .answer _ => .ret .completed 0
  | .elsewhere => .ret .completed 2

def Step (s : Store 4) (c : Cmd 4 true) (r : Result (Fin 4) Word) :=
  Run Binding.slot c s (after s r) (signal r)

theorem reset_step (s : Store 4) :
    Step s reset (.again (args (s.locals 0 + 1) (s.locals 1) (s.locals 0 + 1) (s.locals 3))) := by
  let n := s.locals 0 + 1
  have update : (s.set 2 n).set 0 n = after s (.again (args n (s.locals 1) n (s.locals 3))) := by
    unfold after Store.set
    congr 1
    funext j
    fin_cases j <;> rfl
  unfold Step
  rw [← update]
  exact .seq (t := s.set 2 n) (.set rfl rfl) (.set rfl rfl)

theorem advance_step {e : RegionWords.Expr 4} {v : Word}
    (read : (e.meaning Binding.slot).read s = some v) :
    Step s (advance e) (.again (args (s.locals 0) (s.locals 1) v (s.locals 3 + 1))) := by
  let n := s.locals 3 + 1
  have update : (s.set 2 v).set 3 n = after s (.again (args (s.locals 0) (s.locals 1) v n)) := by
    unfold after Store.set
    congr 1
    funext j
    fin_cases j <;> rfl
  unfold Step
  rw [← update]
  exact .seq (t := s.set 2 v) (.set rfl read) (.set rfl rfl)

private theorem choose {test : RegionWords.Expr 4} {yes no : Cmd 4 true}
    {r : Result (Fin 4) Word} {v : Word} {P : Prop}
    (truth : v ≠ 0 ↔ P) (read : (test.meaning Binding.slot).read s = some v)
    (take : P → Step s yes r) (skip : ¬ P → Step s no r) :
    Step s (.branch test yes no) r := by
  refine Run.branch read ?_
  split
  · rename_i zero
    exact skip fun h => truth.mpr h zero
  · rename_i nonzero
    exact take (truth.mp nonzero)

private theorem bit (b : Bool) : booleanWord b ≠ 0 ↔ b = true := by
  cases b <;> decide

private theorem equal (x y : Word) : booleanWord (x == y) ≠ 0 ↔ x.toInt = y.toInt := by
  rw [bit,beq_iff_eq]
  exact ⟨congrArg BitVec.toInt,BitVec.eq_of_toInt_eq⟩

private theorem less (x y : Word) : booleanWord (x.slt y) ≠ 0 ↔ x.toInt < y.toInt := by
  rw [bit, BitVec.slt_iff_toInt_lt]

private theorem low (x : Word) : x &&& 1 ≠ 0 ↔ x.toInt % 2 ≠ 0 := by
  rw [← parity]
  exact not_congr ⟨congrArg BitVec.toInt,fun h => BitVec.eq_of_toInt_eq h⟩

/-- All arithmetic and both failure and success paths use the original
four inputs until a guard has selected a safe update. -/
theorem one (fit : Fits frame s.heap) :
    Step s turn (encodeResult (walk (decode s.locals))) := by
  let p := s.locals
  have i := inc_iff (PreparedWordGuards.word_fits (p 0))
  have k := inc_iff (PreparedWordGuards.word_fits (p 3))
  have back : Step s (publish 2) .elsewhere := (published fit 2).1
  change Step s turn (encodeResult (walk (decode p)))
  simp only [walk, decode, ← and_assoc, triple_iff, i, k]
  unfold turn
  refine choose (equal (p 0) (p 1)) rfl (fun done => ?_) (fun cont => ?_)
  · rw [ite_eq_left done]
    simp only [encodeResult, word, BitVec.ofInt_toInt]
    exact .seq (t := returned s (p 3)) (.put (fit.put (i := 0) (by decide) (p 3))) (.ret rfl)
  rw [ite_eq_right cont]
  refine choose (equal (p 2) 1) rfl (fun endRun => ?_) (fun iter => ?_)
  · change (p 2).toInt = 1 at endRun
    rw [ite_eq_left endRun]
    refine choose (equal (p 0) (word largest)) rfl (fun fullAt => ?_) (fun safe => ?_)
    · rw [ite_eq_right (not_not.mpr (show (p 0).toInt = largest from fullAt))]
      exact back
    · rw [ite_eq_left (show (p 0).toInt ≠ largest from safe)]
      simp only [encodeResult, encode_args, word, BitVec.ofInt_add, BitVec.ofInt_toInt]
      exact reset_step s
  change (p 2).toInt ≠ 1 at iter
  rw [ite_eq_right iter]
  refine choose (equal (p 3) (word largest)) rfl (fun fullAt => ?_) (fun safe => ?_)
  · have full : ¬ (p 3).toInt ≠ largest := not_not.mpr fullAt
    simp only [full, and_false, ↓reduceIte, ite_self]
    exact back
  change (p 3).toInt ≠ largest at safe
  rw [ite_eq_left safe]
  refine choose (low (p 2)) rfl (fun oddN => ?_) (fun even => ?_)
  · rw [ite_eq_right oddN]
    unfold oddStep
    refine choose (less (p 2) (word (-tripleLimit))) rfl (fun lo => ?_) (fun hi => ?_)
    · rw [ite_eq_right (fun h => not_le.mpr (show (p 2).toInt < -tripleLimit from lo) h.1.1)]
      exact back
    refine choose (less (word tripleLimit) (p 2)) rfl (fun up => ?_) (fun down => ?_)
    · rw [ite_eq_right (fun h => not_le.mpr (show tripleLimit < (p 2).toInt from up) h.1.2)]
      exact back
    have safeN : -tripleLimit ≤ (p 2).toInt ∧ (p 2).toInt ≤ tripleLimit :=
      ⟨le_of_not_gt hi, le_of_not_gt down⟩
    rw [ite_eq_left (And.intro safeN safe)]
    simp only [encodeResult, encode_args, word, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt]
    exact advance_step rfl
  · rw [ite_eq_left (not_not.mp even), ← half]
    simp only [encodeResult, encode_args, word, BitVec.ofInt_add, BitVec.ofInt_toInt]
    exact advance_step rfl

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Region
