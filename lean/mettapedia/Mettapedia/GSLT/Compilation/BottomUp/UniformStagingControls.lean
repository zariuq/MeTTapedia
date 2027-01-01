module

public import Mettapedia.GSLT.Compilation.BottomUp.UniformStaging
public import Mettapedia.GSLT.Compilation.BottomUp.StagingExamples

/-!
# One destination can cost two calls

In the first family every destination is covered by the formal
operand `false`. The operand `true` sees two calls instead of one.
The actual single-use policy preserves the reports in this example
while changing linear source size to exponential size at that opening.
The second example has unequal continuations that can safely share a
single slot.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Staging.UniformControls

open AnswerSearch

def program : Equations Nat Bool
  | 0 => .quote true
  | i+1 => .letE (.quote true) fun b =>
      if b then .superpose (.call i) (.call i) else .call i

def low : Probe Bool := ⟨false,0⟩
def high : Probe Bool := ⟨true,0⟩

abbrev bank (n : Nat) := List.range (n+1)
abbrev marked (n : Nat) := policy program low (bank n) (Examples.keepTop n)
abbrev staged (n : Nat) := installed program low (bank n) (Examples.keepTop n)

theorem covered (n : Nat) : Covered program low (bank n) (marked n) := by
  rintro (_|i) hi
  · trivial
  · simp [bank] at hi
    simp [program, Code.Within, low, sites, bank]
    omega

theorem reports (n : Nat) (o : Order) : (staged n).runs o n = program.runs o n :=
  install_correct _ _ _ _ List.nodup_range (covered n) (by simp)
    (by simp [Examples.keepTop]) o

theorem missing_slot (m : Nat) : ¬ Layout (marked 1 1) (program 1) m [0] := by
  intro h
  have bad := (h.includes high).length_le
  change 2 ≤ 1 at bad
  omega

private theorem calls (n : Nat) :
    (bank n).flatMap (fun i => sites low (program i)) = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show bank (n+1) = bank n ++ [n+1] by exact List.range_succ, List.flatMap_append, ih]
    exact List.range_succ.symm

private theorem selected {n i : Nat} (hi : i < n) :
    marked n (i+1) i = true := by
  have count := List.nodup_iff_count_eq_one.mp List.nodup_range i (List.mem_range.mpr hi)
  have incl : i ∈ bank n := List.mem_range.mpr (by omega)
  simp [marked,policy,single,calls,count,incl,Examples.keepTop,hi.ne]

private theorem expanded (n i d : Nat) (within : i ≤ n) (enough : i ≤ d) :
    size low (expand program (marked n) d i) = 2*i+1 ∧
    size high (expand program (marked n) d i) + 3 = 4*2^i := by
  induction i generalizing d with
  | zero =>
    cases d with
    | zero => exact ⟨rfl,rfl⟩
    | succ d => rw [recurrence,recurrence]; exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      have small : next program (marked n) low (i+1) = [i] := by
        change [i].filter (marked n (i+1)) = [i]
        simp [selected (Nat.lt_of_succ_le within)]
      have large : next program (marked n) high (i+1) = [i,i] := by
        change [i,i].filter (marked n (i+1)) = [i,i]
        simp [selected (Nat.lt_of_succ_le within)]
      have localLow : localSize program (marked n) low (i+1) = 2 := by
        simp [program,low,localSize,sizeAt,selected (Nat.lt_of_succ_le within)]
      have localHigh : localSize program (marked n) high (i+1) = 3 := by
        simp [program,high,localSize,sizeAt,selected (Nat.lt_of_succ_le within)]
      obtain ⟨a,b⟩ := ih d (by omega) (by omega)
      rw [recurrence,recurrence,small,large,localLow,localHigh,pow_succ]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega

theorem exponential (n : Nat) :
    weight (bodyCost program high) (bank n) = 5*n+1 ∧
    size low (staged n n) = 2*n+1 ∧
    size high (staged n n) + 3 = 4*2^n := by
  constructor
  · induction n with
    | zero => rfl
    | succ n ih =>
      have step : bodyCost program high (n+1) = 5 := rfl
      unfold weight at *
      rw [show bank (n+1) = bank n ++ [n+1] by exact List.range_succ, List.map_append,
        List.sum_append,ih,List.map_singleton,List.sum_singleton,step]
      omega
  · have mem : n ∈ bank n := List.mem_range.mpr (by omega)
    have publicN : Examples.keepTop n n = true := by simp [Examples.keepTop]
    have kept : n ∈ roots program low (bank n) (Examples.keepTop n) := by
      simp [roots,single,mem,publicN]
    unfold staged installed
    rw [ite_eq_left kept]
    exact expanded n n _ le_rfl (by simp [bank])

def mixed : Equations Bool Bool
  | false => .letE (.quote true) fun b => if b then .call true else .quote false
  | true => .superpose (.quote true) (.quote false)

theorem fits_both :
    (∀ o, (installed mixed high [false,true] Bool.not).runs o false =
      mixed.runs o false) ∧
    ∀ sizes, List.Forall₂ (fun row n => Measured row.2 n)
       (emittedBodies mixed high [false,true] Bool.not) sizes → sizes.sum ≤ 6 := by
  let marks := policy mixed high [false,true] Bool.not
  let ref := next mixed marks high
  have closed : Covered mixed high [false,true] marks := by
    intro i _
    cases i
    · simp [mixed,Code.Within,high,sites]
    · trivial
  have shape : ∀ i ∈ [false,true], Layout (marks i) (mixed i) 3 (ref i) := by
    intro i _
    cases i
    · refine Layout.bound (l := []) (r := [true]) (n := 1) (m := 1) .value ?_
      intro b
      cases b
      · exact .allow .value le_rfl (by simp)
      · exact .inline rfl
    · exact Layout.choice (l := []) (r := []) (n := 1) (m := 1) .value .value
  have h := installed_uniform (cost := fun _ => 3) high Bool.not (by decide)
    closed (fits mixed high [false,true] Bool.not (by decide)) shape
  exact ⟨h.1 false (by simp) rfl, h.2⟩

end Mettapedia.GSLT.Compilation.BottomUp.Staging.UniformControls
