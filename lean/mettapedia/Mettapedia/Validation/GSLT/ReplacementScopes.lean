module

public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementJudgments
public meta import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementJudgments

/-!
# Whole modules with positional and named replacement rows

The statements precede both rows. A theory with two parents has to
use the original shared occurrence of each statement. A disagreement
about a parameter name matters even when no term of the language can
observe it, because a later named replacement can.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReplacementScopes

open Mettapedia.GSLT.Compilation.Correctness ModuleGrammar
open ReplacementInterpretations.Mixed.Modules
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

def base := r#"
  Theory Base() {
    Types { A; }
    Terms {
      L . |- "l" : A;
      R . |- "r" : A;
      Pair . x:A, y:A |- x "," y : A;
    }
    Rewrites {
      Enter . |- "L"() ~> "Pair"("L"(),"R"());
    }
    Judgments { mark(A); }
    Inferences { M . |- mark("Pair"("L"(),"R"())); }
  }
"#

def reverse := r#"
  Theory Reverse(t:Base) {
    t Replacements {
      [1,0] Pair . A => Swapped . rv:A, lv:A |- rv "then" lv : A;
    }
  }
"#

def reset := r#"
  Theory Reset(t:Base) {
    Reverse(t) Replacements {
      Swapped => Both . lv:A, rv:A |- lv "and" rv : A;
    }
  }
"#

def file (body : String) : String :=
  "Module P {" ++ base ++ reverse ++ reset ++ " Theory Main() { " ++ body ++ " } theory Main() }"

def readings (text : String) (extra : List (String × String) := []) : Option (List Page) := do
  let r ← Notation.moduleReader
  let trees ← r.packed ⟨extra,text⟩ 2048 some
  guard (!trees.isEmpty)
  return trees.filterMap fun t => receive t.2

def states (p : Page) : List Pattern :=
  p.family.contents.flatMap fun
    | .movement m => [m.right]
    | .judgments claims => claims.inferences.flatMap fun i => i.conclusion.args

def formed (p : Page) : Bool := Id.run do
  let some seen := present "P.Main" p | return false
  let some article := seen.choices.first 0 | return false
  return article.context.signature.rules.map (·.body.label) == ["Enter","M"]

def together (pages : Option (List Page)) (label a b : String) : Bool :=
  let expected := Pattern.apply label [.apply a [],.apply b []]
  pages.any fun ps => !ps.isEmpty && ps.all fun p => states p == [expected,expected] && formed p

#guard together (readings (file "Reverse(Base())")) "Swapped" "R" "L"
#guard together (readings (file "Reset(Base())")) "Both" "L" "R"
#guard together (readings (file "let v = Base() in Reset(v) \\/ Reset(v)")) "Both" "L" "R"
#guard (readings (file "let v = Base() in Reverse(v) \\/ v")).any List.isEmpty

def spelling := r#"
  Theory Alias(t:Base) {
    t Replacements { [0,1] Pair . A => Pair . a:A, b:A |- a "," b : A; }
  }
"#

def fork (choice : String) :=
  "Module P {" ++ base ++ spelling ++ " Theory Main() { let v = Base() in " ++ choice ++ " } theory Main() }"

#guard (readings (fork "Alias(v) \\/ v")).any List.isEmpty
#guard together (readings (fork "Alias(v) \\/ Alias(v)")) "Pair" "L" "R"

def imports := r#"import "origin" as Q
Module Other {
  Theory Main() {
    Q.Base() Replacements {
      [1,0] Pair . A => Swap . A ::= rv:A "then" lv:A;
      Swap => Both . lv:A, rv:A |- lv "and" rv : A;
    }
  }
  theory Main()
}"#

#guard together (readings imports [("origin","Module Start {" ++ base ++ "}")]) "Both" "L" "R"
#guard (readings imports).any List.isEmpty

end Mettapedia.Validation.GSLT.ReplacementScopes
