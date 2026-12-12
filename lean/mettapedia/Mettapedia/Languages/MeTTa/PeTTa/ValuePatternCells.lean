module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternWitness
public import Mettapedia.Languages.MeTTa.PeTTa.PatternReadByCells

/-! # The same head pattern at the proper-list and general-cell boundaries
Interpret the existing first-order solver in the source list-view algebra.
The cell reading allows an improper tail. The proper-value route alone
must not license reordering a guest that can supply such a cell. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage.Cells
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ListView (mark readPattern spell instantiate Valuation)
open Mettapedia.Logic.LP (unifyTotal unifyTotalStructural Unifies)

def pair (a b : Atom) := Atom.expression [mark,a,b]
def pack : List Atom → Atom
  | [] => .expression []
  | a::r => pair a (pack r)
theorem pack_inj {a b : List Atom} (eq : pack a=pack b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases eq
  | cons x xs ih =>
    cases b with
    | nil => cases eq
    | cons y ys =>
      have ⟨same,tails⟩ : x=y ∧ pack xs=pack ys := by simpa [pack,pair] using eq
      exact congrArg₂ List.cons same (ih tails)

def interp (v : Bool × String → Atom) : T → Atom
  | .var n => v n
  | .const .nil => .expression []
  | .const (.quotedVar n) => .var n
  | .const (.name n) => .symbol n
  | .const (.scalar g) => .grounded g
  | .app _ ps => pair (interp v (ps 0)) (interp v (ps 1))
@[simp] theorem interp_cell (v : Bool × String → Atom) (a b : T) :
    interp v (cell a b)=pair (interp v a) (interp v b) := rfl
def closed (t : T) := interp (fun _ => .expression []) t

/-- Only the image of the pattern constructors needs to be preserved.
An arbitrary residual source valuation can also contain other atoms;
those need not be inspected to establish existence of a common call. -/
def project : Atom → T
  | .var n => .const (.quotedVar n)
  | .symbol n => .const (.name n)
  | .grounded g => .const (.scalar g)
  | .expression [.expression [.expression []],a,b] => cell (project a) (project b)
  | .expression _ => nil_
@[simp] theorem project_pair (a b : Atom) : project (pair a b)=cell (project a) (project b) := by
  unfold pair mark; rw [project]

theorem interp_apply (v : Bool × String → Atom) (d : Env) (t : T) :
    interp v (d.applyTerm t)=interp (fun n => interp v (d n)) t := by
  induction t with
  | var _ => rfl
  | const l => cases l <;> rfl
  | app _ ps ih => exact congrArg₂ pair (ih 0) (ih 1)

def eval_ (v : Valuation) (p : Atom) := instantiate v (readPattern p)
theorem instantiated_pair (v : Valuation) (a b : Atom) :
    instantiate v (pair a b)=pair (instantiate v a) (instantiate v b) := rfl

mutual
theorem interpreted (v : Bool × String → Atom) (s : Bool) (p : Atom) :
    interp v (pattern s p)=eval_ (fun n => v (s,n)) p := by
  cases p with
  | var _ | symbol _ | grounded _ => simp only [pattern,interp,eval_,readPattern,instantiate]
  | expression ps =>
    by_cases special : ∃ a t, ps=[.symbol "cons",a,t]
    · obtain ⟨a,t,rfl⟩ := special
      rw [pattern,interp_cell,interpreted v s a,interpreted v s t]
      unfold eval_; rw [ListView.readPattern_view]; exact (instantiated_pair ..).symm
    · have nc := fun a => not_exists.mp (not_exists.mp special a)
      rw [ordinary _ _ nc]; unfold eval_; rw [ListView.readPattern_list nc]; exact interpretedList .. 
  termination_by sizeOf p
theorem interpretedList (v : Bool × String → Atom) (s : Bool) (ps : List Atom) :
    interp v (patterns s ps)=instantiate (fun n => v (s,n)) (readPattern.readEach ps) := by
  cases ps with
  | nil => simp only [patterns,nil_,interp,ListView.readEach_nil,ListView.instantiate_expression,ListView.instantiateList_nil]
  | cons p ps =>
    rw [patterns,interp_cell,interpreted v s p,interpretedList v s ps,ListView.readEach_cons]
    exact (instantiated_pair ..).symm
  termination_by sizeOf ps
end

theorem interpret_args (v : Bool × String → Atom) (s : Bool) (ps : List Atom) :
    interp v (patterns s ps)=pack (ps.map (eval_ (fun n => v (s,n)))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [patterns,interp_cell,interpreted,ih]; rfl

theorem project_interp (v : Bool × String → Atom) (t : T) :
    project (interp v t)=Mettapedia.Logic.LP.Subst.applyTerm (fun n => project (v n)) t := by
  induction t with
  | var => rfl
  | const l => cases l <;> rfl
  | app u ps ih =>
    have rebuild : Mettapedia.Logic.LP.Term.app (σ:=sig) u ps=cell (ps 0) (ps 1) := by
      cases u; apply congrArg (Mettapedia.Logic.LP.Term.app (σ:=sig) ()); funext i; fin_cases i <;> rfl
    let d : Env := fun n => project (v n)
    rw [rebuild,interp_cell,project_pair,ih 0,ih 1]
    exact (apply_cell d (ps 0) (ps 1)).symm

/-- Each source clause opens its own variables. The supplied cell word,
including every improper tail, is common to the two matches. -/
def BothCells (ps qs args : List Atom) := (∃ v : Valuation, ps.map (eval_ v)=args) ∧
  (∃ v : Valuation, qs.map (eval_ v)=args)
def overlapCells (ps qs : List Atom) : Option (List Atom) := do
  let d ← unifyTotalStructural [(patterns false ps,patterns true qs)]
  return ps.map (fun p => closed (d.applyTerm (pattern false p)))

theorem cells_sound {ps qs args} (ok : overlapCells ps qs=some args) : BothCells ps qs args := by
  simp only [overlapCells,Mettapedia.Logic.LP.unifyTotalStructural_eq_unifyTotal] at ok
  obtain ⟨d,hd,word⟩ := Option.bind_eq_some_iff.mp ok
  let v := fun n => closed (d n)
  have read_ (s : Bool) (p : Atom) : closed (d.applyTerm (pattern s p))=eval_ (fun n => v (s,n)) p :=
    (interp_apply ..).trans (interpreted ..)
  have same := Mettapedia.Logic.LP.unifyTotal_sound _ _ hd _ (List.mem_singleton_self _)
  have packs := congrArg closed same
  change closed (d.applyTerm (patterns false ps))=closed (d.applyTerm (patterns true qs)) at packs
  unfold closed at packs
  rw [interp_apply,interp_apply,interpret_args,interpret_args] at packs
  have fixed : ps.map (eval_ (fun n => v (false,n)))=args := by
    simpa only [read_] using Option.some.inj word
  exact ⟨⟨_,fixed⟩,⟨_,(pack_inj packs).symm.trans fixed⟩⟩

theorem cells_complete {ps qs args} (both : BothCells ps qs args) : ∃ w, overlapCells ps qs=some w := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := both
  let v : Bool × String → Atom := fun (k,n) => if k then r n else l n
  have same : interp v (patterns false ps)=interp v (patterns true qs) := by
    rw [interpret_args,interpret_args]; exact congrArg pack (hl.trans hr.symm)
  have raw := congrArg project same
  rw [project_interp,project_interp] at raw
  obtain ⟨d,yes⟩ := Mettapedia.Logic.LP.unifyTotal_complete (equations:=[(patterns false ps,patterns true qs)])
    ⟨fun n => project (v n),fun e mem => by obtain rfl := List.mem_singleton.mp mem; exact raw⟩
  exact ⟨ps.map (fun p => closed (d.applyTerm (pattern false p))),
    by simp [overlapCells,Mettapedia.Logic.LP.unifyTotalStructural_eq_unifyTotal,yes]⟩

theorem cells_iff (ps qs : List Atom) : (overlapCells ps qs).isSome=true ↔ ∃ args, BothCells ps qs args := by
  constructor
  · intro yes; obtain ⟨args,h⟩ := Option.isSome_iff_exists.mp yes; exact ⟨_,cells_sound h⟩
  · rintro ⟨args,both⟩; obtain ⟨w,ok⟩ := cells_complete both; simp [ok]

theorem proper_implies_cells {ps qs args} (ok : overlap ps qs=some args) : (overlapCells ps qs).isSome=true := by
  unfold overlap at ok
  cases h : unifyTotalStructural [(patterns false ps,patterns true qs)] with
  | none => simp [h] at ok
  | some d => simp [overlapCells,h]

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage.Cells

