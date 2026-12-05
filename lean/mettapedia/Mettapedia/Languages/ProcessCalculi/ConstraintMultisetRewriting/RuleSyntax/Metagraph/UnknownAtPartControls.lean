import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnknownAtPart

/-! # The same selected unknown can wait, bind, or become settled
A tell for a different variable does not decide the ask. A recursive term
fails the finite-tree occurs check; printing a variable is not authority
to instantiate it. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnknownAtPart.Controls
open Mettapedia.Logic.LP
private abbrev sig : LPSignature := ⟨Bool,Nat,Empty,Empty.elim,Unit,fun _ => 1⟩
private abbrev x : Term sig := .var 0
private abbrev y : Term sig := .var 1
private abbrev a : Term sig := .const true
private abbrev b : Term sig := .const false

private def result : Option (Answer sig) → Nat
  | none => 0 | some .inconsistent => 1 | some .incompatible => 2
  | some .settled => 3 | some .pending => 4
  | some (.binding f) => if f 0 = a then 5 else 6

theorem tell_and_wake :
    result (request [] (.live 0) x a .wait) = 4 ∧
    result (request [(y,b)] (.live 0) x a .wait) = 4 ∧
    result (request [(x,a)] (.live 0) x a .wait) = 3 ∧
    result (request [(x,b)] (.live 0) x a .wait) = 2 ∧
    result (request [] (.live 0) x a .bind) = 5 := by
  simp [result,request,decideAt,unifyTotal,Term.occursIn,Subst.applyEqs,Subst.id,Subst.single,
    Subst.applyTerm,Subst.comp]

theorem refuses_occurs_and_roles :
    result (request [] (.live 0) x (.app () (fun _ => x)) .bind) = 2 ∧
    result (request [(a,b)] (.live 0) x a .wait) = 1 ∧
    result (request [] (.schematic 0) x a .bind) = 0 ∧
    result (request [] .opaque x a .bind) = 0 ∧
    result (request [] (.live 0) y a .bind) = 0 := by
  simp [result,request,decideAt,unifyTotal,Term.occursIn,Subst.id,Subst.applyTerm]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnknownAtPart.Controls
