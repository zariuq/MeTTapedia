module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction
public import Mettapedia.OSLF.Framework.RedexPosition

/-! # Transporting a rho step to a parallel component

A general syntax address can point into an input continuation or a name
quotation. The PAR_ANY rule has a narrower premise: every surrounding
constructor on that path is a concrete parallel bag. COMM itself uses
semantic communication substitution, not ordinary beta substitution. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.PositionedCommunication
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.RedexPosition
open Reduction

def parallelFocus? : Pattern → Position → Option Pattern
  | s,[] => some s
  | .collection .hashBag xs none,i::p => xs[i]?.bind (parallelFocus? · p)
  | _,_::_ => none

/-- This is a sufficient source license for an exact addressed edit. EQUIV
can also change the representative; it is not claimed to be a fixed path. -/
theorem lift_reduction {s t : Pattern} (step : Reduces s t) (p : Position) (host : Pattern)
    (focus : parallelFocus? host p = some s) :
    subtermAt host p = some s ∧ ∃ next, plug host p t = some next ∧ Nonempty (Reduces host next) := by
  induction p generalizing host with
  | nil =>
    cases focus
    exact ⟨rfl,t,rfl,⟨step⟩⟩
  | cons i p ih =>
    cases host <;> try contradiction
    rename_i kind xs rest
    cases kind <;> try contradiction
    cases rest <;> try contradiction
    cases lookup : xs[i]? with
    | none => simp [parallelFocus?,lookup] at focus
    | some a =>
      have hit : parallelFocus? a p = some s := by simpa [parallelFocus?,lookup] using focus
      obtain ⟨atA,b,repl,⟨inside⟩⟩ := ih a hit
      have lt := (List.getElem?_eq_some_iff.mp lookup).choose
      have eq := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans lookup)
      refine ⟨by simpa [subtermAt,childAt,children,lookup] using atA, .collection .hashBag (xs.set i b) none,
        by simp [plug,childAt,children,withChildAt,lt,eq,repl],?_⟩
      have parallel := Reduces.par_any (before := xs.take i) (after := xs.drop (i+1)) inside
      rw [List.set_eq_take_append_cons_drop]
      simpa [← eq,List.getElem_cons_drop,lt] using (show Nonempty _ from ⟨parallel⟩ :
        Nonempty (Reduces (.collection .hashBag (xs.take i ++ [a] ++ xs.drop (i+1)) none)
          (.collection .hashBag (xs.take i ++ [b] ++ xs.drop (i+1)) none)))

/-- The receiving body really exists at the indicated address. Neither a
wait or a quotation authorizes a PAR descent, even with reducible contents. -/
theorem inspect_not_run (n body : Pattern) :
    subtermAt (.apply "PInput" [n,.lambda none body]) [1,0] = some body ∧
    parallelFocus? (.apply "PInput" [n,.lambda none body]) [1,0] = none ∧
    subtermAt (.apply "NQuote" [body]) [0] = some body ∧
    parallelFocus? (.apply "NQuote" [body]) [0] = none := ⟨rfl,rfl,rfl,rfl⟩

theorem communication_at_port (n sent body sibling : Pattern) :
    let src : Pattern := .collection .hashBag [.apply "POutput" [n,sent],
      .apply "PInput" [n,.lambda none body]] none
    let dst : Pattern := .collection .hashBag [semanticCommSubst body sent] none
    subtermAt (.collection .hashBag [sibling,src] none) [1] = some src ∧
      ∃ next, plug (.collection .hashBag [sibling,src] none) [1] dst = some next ∧
        Nonempty (Reduces (.collection .hashBag [sibling,src] none) next) := by
  exact lift_reduction (Reduces.comm (rest := [])) [1] _ rfl

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.PositionedCommunication
