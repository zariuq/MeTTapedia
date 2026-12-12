module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternCells
public import Mettapedia.Languages.MeTTa.PeTTa.PatternUnifierByCells

/-! # What two original cell-unification attempts have in common
Two clauses matching a fixed cell word is stronger than both clauses
being possible on one open call: an open caller can bind differently
in the two original alternatives. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage.Cells
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ListView (Valuation instantiate spell CellPatternHolds SolutionsOf patternReading tellArguments)

def actual (v : Valuation) (a : Atom) := instantiate v (spell a)
@[simp] theorem actual_var (v : Valuation) (n : String) : actual v (.var n)=v n := by simp [actual]
@[simp] theorem actual_symbol (v : Valuation) (n : String) : actual v (.symbol n)=.symbol n := by simp [actual]
@[simp] theorem actual_grounded (v : Valuation) (g) : actual v (.grounded g)=.grounded g := by
  simp only [actual,spell,instantiate]

theorem actual_list (v : Valuation) (vs : List Atom) : actual v (.expression vs)=pack (vs.map (actual v)) := by
  induction vs with
  | nil => simp [actual,pack]
  | cons x xs ih =>
    change instantiate v (spell.spellItems (x::xs))=_
    rw [ListView.spellItems_cons]
    exact (instantiated_pair v _ _).trans (congrArg (pair (actual v x)) ih)

theorem formal_list (v : Valuation) (ps : List Atom) (regular : ∀ a b, ps≠[.symbol "cons",a,b]) :
    eval_ v (.expression ps)=pack (ps.map (eval_ v)) := by
  rw [eval_,ListView.readPattern_list regular]; clear regular
  induction ps with
  | nil => simp [pack]
  | cons p ps ih =>
    rw [ListView.readEach_cons]
    exact (instantiated_pair v _ _).trans (congrArg (pair (eval_ v p)) ih)

theorem formal_view (v : Valuation) (x y : Atom) :
    eval_ v (.expression [.symbol "cons",x,y])=pair (eval_ v x) (eval_ v y) := by
  unfold eval_; rw [ListView.readPattern_view]; exact instantiated_pair .. 

private theorem pairs_iff (v : Valuation) (ps vs : List Atom) :
    ps.length=vs.length ∧ v ∈ SolutionsOf CellPatternHolds (ps.zip vs) ↔
      ps.map (eval_ v)=vs.map (actual v) := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp [SolutionsOf]
  | cons p ps ih =>
    cases vs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,ListView.solutionsOf_cons,
        Set.mem_ofPred_eq,Set.mem_inter_iff,List.map_cons,List.cons.injEq,← ih]
      change (_ ∧ eval_ v p=actual v x ∧ _) ↔ _
      tauto

theorem call_iff (frame : patternReading.Frame) (ps vs : List Atom) :
    (tellArguments frame ps vs).isSome=true ↔
      ∃ v ∈ patternReading.Denotes frame, ps.map (eval_ v)=vs.map (actual v) := by
  rw [ListView.arguments_accept_iff]; constructor
  · rintro ⟨len,v,base,matched⟩; exact ⟨v,base,(pairs_iff ..).mp ⟨len,matched⟩⟩
  · rintro ⟨v,base,word⟩; obtain ⟨len,matched⟩ := (pairs_iff ..).mpr word; exact ⟨len,v,base,matched⟩

/-- Each attempt uses its own original binding frame. Common *fixed*
input readback is the premise that an open caller does not supply. -/
theorem fixed_call_overlap {one two : patternReading.Frame} {ps qs vs cells}
    (l : (tellArguments one ps vs).isSome=true) (r : (tellArguments two qs vs).isSome=true)
    (fixedL : ∀ v ∈ patternReading.Denotes one, vs.map (actual v)=cells)
    (fixedR : ∀ v ∈ patternReading.Denotes two, vs.map (actual v)=cells) :
    (overlapCells ps qs).isSome=true := by
  obtain ⟨x,bx,hit⟩ := (call_iff ..).mp l
  obtain ⟨y,by_,other⟩ := (call_iff ..).mp r
  exact (cells_iff ..).mpr ⟨cells,⟨x,hit.trans (fixedL x bx)⟩,⟨y,other.trans (fixedR y by_)⟩⟩

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage.Cells

