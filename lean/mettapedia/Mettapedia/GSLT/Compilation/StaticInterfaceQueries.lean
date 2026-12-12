module

public import Mettapedia.GSLT.Compilation.ModuleTyping
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface

/-! # Transporting a static query to a supplying module

A literal inclusion of static signatures preserves each eventual affirmative
formation answer of the emitted Transform rules, including judgments in a
binder context and with inferred free types.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.ModuleTyping

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface (Inclusion)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

theorem included_answer {required supplied : ModuleProgram.Entry} (h : Inclusion required.language supplied.language)
    (bound : List TypeExpr) (term : Pattern) (type : TypeExpr)
    (answer : ∃ fuel, Expr.sym 0 ∈ answers required bound term type fuel) :
    ∃ fuel, Expr.sym 0 ∈ answers supplied bound term type fuel := by
  obtain ⟨free,extra,typed⟩ := (answers_iff ..).mp answer
  exact (answers_iff ..).mpr ⟨free,extra,h.preserves typed⟩

end Mettapedia.GSLT.Compilation.ModuleTyping
