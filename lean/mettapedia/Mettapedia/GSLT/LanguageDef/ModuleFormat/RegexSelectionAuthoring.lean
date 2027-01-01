module

public import Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
public import Mettapedia.GSLT.LanguageDef.RegexSelectionRecognition
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.Portable

@[expose] public section

/-!
# Authored symbolic-address selection compiler

These ordinary core equations are the family used by the regular-value native
equation-plan compiler. Symbolic path addresses make recursion and sharing
explicit; no allocator or arithmetic relation is hidden in a rule premise.
The authored entry explicitly normalizes inert source data, including Peano
counted repetitions, before invoking the unchanged canonical graph compiler.
It does not ask the host evaluator to execute the source pattern as a program.

The single ReValue sort is a symbolic compiler-packet carrier with string atoms.
It is not the typed user-pattern language. Native integer Atom payloads require
an explicit numeric representation adapter; finite declaration equality below
does not prove that adapter or native C adequacy.

The independent structured declarations and languageDef! declaration describe
the same finite family. Portable text retains the complete core. Compiling this
equational theory into an oriented deterministic plan is an additional
operational interpretation, not automatic equation installation in the host.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.RegexSelectionAuthoring

open Mettapedia.OSLF.MeTTaIL.Syntax

def operator (label : String) (parameters : List String) : GrammarRule where
  label := label
  category := "ReValue"
  params := parameters.map fun name => .simple name (.base "ReValue")
  syntaxPattern := .terminal label :: parameters.map .nonTerminal

def terms : List GrammarRule := [
  operator "re:compile" ["p"],
  operator "re:emit" ["p", "k", "at"],
  operator "re:append" ["first", "second"],
  operator "re:zero" [], operator "re:epsilon" [],
  operator "re:literal" ["a"], operator "re:any" [],
  operator "re:class" ["ranges"], operator "re:assert" ["which"],
  operator "re:seq" ["p", "q"], operator "re:alt" ["p", "q"],
  operator "re:optional" ["p", "preference"],
  operator "re:star" ["p", "preference"], operator "re:plus" ["p", "preference"],
  operator "re:capture" ["group", "p"],
  operator "re:code" ["entry", "rows"],
  operator "re:fail" ["at"], operator "re:match" ["at"],
  operator "re:char" ["at", "a", "next"],
  operator "re:class-at" ["at", "ranges", "next"],
  operator "re:any-at" ["at", "next"],
  operator "re:assert-at" ["at", "which", "next"],
  operator "re:jump" ["at", "next"],
  operator "re:split" ["at", "first", "second"],
  operator "re:save" ["at", "group", "boundary", "next"],
  operator "re:left" ["at"], operator "re:right" ["at"],
  operator "re:body" ["at"], operator "re:loop" ["at"], operator "re:close" ["at"],
  operator "re:root" [], operator "re:end" [],
  operator "Greedy" [], operator "Lazy" [], operator "Start" [], operator "End" [],
  operator "LNil" [], operator "LCons" ["head", "tail"],
  operator "re:range" ["low", "high"],
  operator "re:count-zero" [], operator "re:count-succ" ["n"],
  operator "re:repeat-prefix" ["p", "n", "tail"],
  operator "re:repeat-options" ["p", "n", "preference"],
  operator "re:repeat-exact" ["p", "n"],
  operator "re:repeat-at-least" ["p", "n", "preference"],
  operator "re:repeat-bounded" ["p", "low", "extra", "preference"],
  operator "re:lower" ["p"], operator "re:compile-authored" ["p"],
  operator "re:compile-acc" ["p"], operator "re:emit-acc" ["p", "k", "at", "tail"]]

def v (name : String) : Pattern := .fvar name
def a (name : String) (arguments : List Pattern := []) : Pattern := .apply name arguments
def emit (p k address : Pattern) := a "re:emit" [p, k, address]
def emitAcc (p k address tail : Pattern) := a "re:emit-acc" [p, k, address, tail]
def row (head tail : Pattern) := a "LCons" [head, tail]
def append (first second : Pattern) := a "re:append" [first, second]
def equation (name : String) (parameters : List String) (left right : Pattern) : Equation where
  name := name
  typeContext := parameters.map fun name => (name, .base "ReValue")
  premises := []
  left := left
  right := right

def equations : List Equation := [
  equation "compile" ["p"] (a "re:compile" [v "p"])
    (a "re:code" [a "re:root", row (a "re:match" [a "re:end"])
      (emit (v "p") (a "re:end") (a "re:root"))]),
  equation "append-nil" ["tail"] (append (a "LNil") (v "tail")) (v "tail"),
  equation "append-cons" ["h", "t", "tail"]
    (append (row (v "h") (v "t")) (v "tail"))
    (row (v "h") (append (v "t") (v "tail"))),
  equation "zero" ["k", "at"] (emit (a "re:zero") (v "k") (v "at"))
    (row (a "re:fail" [v "at"]) (a "LNil")),
  equation "epsilon" ["k", "at"] (emit (a "re:epsilon") (v "k") (v "at"))
    (row (a "re:jump" [v "at", v "k"]) (a "LNil")),
  equation "literal" ["a", "k", "at"] (emit (a "re:literal" [v "a"]) (v "k") (v "at"))
    (row (a "re:char" [v "at", v "a", v "k"]) (a "LNil")),
  equation "any" ["k", "at"] (emit (a "re:any") (v "k") (v "at"))
    (row (a "re:any-at" [v "at", v "k"]) (a "LNil")),
  equation "class" ["ranges", "k", "at"] (emit (a "re:class" [v "ranges"]) (v "k") (v "at"))
    (row (a "re:class-at" [v "at", v "ranges", v "k"]) (a "LNil")),
  equation "assertion" ["which", "k", "at"] (emit (a "re:assert" [v "which"]) (v "k") (v "at"))
    (row (a "re:assert-at" [v "at", v "which", v "k"]) (a "LNil")),
  equation "sequence" ["p", "q", "k", "at"]
    (emit (a "re:seq" [v "p", v "q"]) (v "k") (v "at"))
    (row (a "re:jump" [v "at", a "re:left" [v "at"]])
      (append (emit (v "p") (a "re:right" [v "at"]) (a "re:left" [v "at"]))
        (emit (v "q") (v "k") (a "re:right" [v "at"])))),
  equation "alternative" ["p", "q", "k", "at"]
    (emit (a "re:alt" [v "p", v "q"]) (v "k") (v "at"))
    (row (a "re:split" [v "at", a "re:left" [v "at"], a "re:right" [v "at"]])
      (append (emit (v "p") (v "k") (a "re:left" [v "at"]))
        (emit (v "q") (v "k") (a "re:right" [v "at"])))),
  equation "optional-greedy" ["p", "k", "at"]
    (emit (a "re:optional" [v "p", a "Greedy"]) (v "k") (v "at"))
    (row (a "re:split" [v "at", a "re:body" [v "at"], v "k"])
      (emit (v "p") (v "k") (a "re:body" [v "at"]))),
  equation "optional-lazy" ["p", "k", "at"]
    (emit (a "re:optional" [v "p", a "Lazy"]) (v "k") (v "at"))
    (row (a "re:split" [v "at", v "k", a "re:body" [v "at"]])
      (emit (v "p") (v "k") (a "re:body" [v "at"]))),
  equation "star-greedy" ["p", "k", "at"]
    (emit (a "re:star" [v "p", a "Greedy"]) (v "k") (v "at"))
    (row (a "re:split" [v "at", a "re:body" [v "at"], v "k"])
      (row (a "re:split" [a "re:loop" [v "at"], a "re:body" [v "at"], v "k"])
        (emit (v "p") (a "re:loop" [v "at"]) (a "re:body" [v "at"])))),
  equation "star-lazy" ["p", "k", "at"]
    (emit (a "re:star" [v "p", a "Lazy"]) (v "k") (v "at"))
    (row (a "re:split" [v "at", v "k", a "re:body" [v "at"]])
      (row (a "re:split" [a "re:loop" [v "at"], v "k", a "re:body" [v "at"]])
        (emit (v "p") (a "re:loop" [v "at"]) (a "re:body" [v "at"])))),
  equation "plus-greedy" ["p", "k", "at"]
    (emit (a "re:plus" [v "p", a "Greedy"]) (v "k") (v "at"))
    (row (a "re:jump" [v "at", a "re:body" [v "at"]])
      (row (a "re:split" [a "re:loop" [v "at"], a "re:body" [v "at"], v "k"])
        (emit (v "p") (a "re:loop" [v "at"]) (a "re:body" [v "at"])))),
  equation "plus-lazy" ["p", "k", "at"]
    (emit (a "re:plus" [v "p", a "Lazy"]) (v "k") (v "at"))
    (row (a "re:jump" [v "at", a "re:body" [v "at"]])
      (row (a "re:split" [a "re:loop" [v "at"], v "k", a "re:body" [v "at"]])
        (emit (v "p") (a "re:loop" [v "at"]) (a "re:body" [v "at"])))),
  equation "capture" ["g", "p", "k", "at"]
    (emit (a "re:capture" [v "g", v "p"]) (v "k") (v "at"))
    (row (a "re:save" [v "at", v "g", a "Start", a "re:body" [v "at"]])
      (row (a "re:save" [a "re:close" [v "at"], v "g", a "End", v "k"])
        (emit (v "p") (a "re:close" [v "at"]) (a "re:body" [v "at"])))),
  equation "repeat-prefix-zero" ["p", "tail"]
    (a "re:repeat-prefix" [v "p", a "re:count-zero", v "tail"]) (v "tail"),
  equation "repeat-prefix-succ" ["p", "n", "tail"]
    (a "re:repeat-prefix" [v "p", a "re:count-succ" [v "n"], v "tail"])
    (a "re:seq" [v "p", a "re:repeat-prefix" [v "p", v "n", v "tail"]]),
  equation "repeat-options-zero" ["p", "g"]
    (a "re:repeat-options" [v "p", a "re:count-zero", v "g"]) (a "re:epsilon"),
  equation "repeat-options-succ" ["p", "n", "g"]
    (a "re:repeat-options" [v "p", a "re:count-succ" [v "n"], v "g"])
    (a "re:optional" [a "re:seq" [v "p", a "re:repeat-options" [v "p", v "n", v "g"]], v "g"]),
  equation "repeat-exact" ["p", "n"] (a "re:repeat-exact" [v "p", v "n"])
    (a "re:repeat-prefix" [v "p", v "n", a "re:epsilon"]),
  equation "repeat-at-least-zero" ["p", "g"]
    (a "re:repeat-at-least" [v "p", a "re:count-zero", v "g"]) (a "re:star" [v "p", v "g"]),
  equation "repeat-at-least-succ" ["p", "n", "g"]
    (a "re:repeat-at-least" [v "p", a "re:count-succ" [v "n"], v "g"])
    (a "re:repeat-prefix" [v "p", v "n", a "re:plus" [v "p", v "g"]]),
  equation "repeat-bounded" ["p", "low", "extra", "g"]
    (a "re:repeat-bounded" [v "p", v "low", v "extra", v "g"])
    (a "re:repeat-prefix" [v "p", v "low", a "re:repeat-options" [v "p", v "extra", v "g"]]),
  equation "lower-zero" [] (a "re:lower" [a "re:zero"]) (a "re:zero"),
  equation "lower-epsilon" [] (a "re:lower" [a "re:epsilon"]) (a "re:epsilon"),
  equation "lower-literal" ["a"] (a "re:lower" [a "re:literal" [v "a"]]) (a "re:literal" [v "a"]),
  equation "lower-any" [] (a "re:lower" [a "re:any"]) (a "re:any"),
  equation "lower-class" ["ranges"] (a "re:lower" [a "re:class" [v "ranges"]]) (a "re:class" [v "ranges"]),
  equation "lower-assertion" ["which"] (a "re:lower" [a "re:assert" [v "which"]]) (a "re:assert" [v "which"]),
  equation "lower-sequence" ["p", "q"] (a "re:lower" [a "re:seq" [v "p", v "q"]])
    (a "re:seq" [a "re:lower" [v "p"], a "re:lower" [v "q"]]),
  equation "lower-alternative" ["p", "q"] (a "re:lower" [a "re:alt" [v "p", v "q"]])
    (a "re:alt" [a "re:lower" [v "p"], a "re:lower" [v "q"]]),
  equation "lower-optional" ["p", "g"] (a "re:lower" [a "re:optional" [v "p", v "g"]])
    (a "re:optional" [a "re:lower" [v "p"], v "g"]),
  equation "lower-star" ["p", "g"] (a "re:lower" [a "re:star" [v "p", v "g"]])
    (a "re:star" [a "re:lower" [v "p"], v "g"]),
  equation "lower-plus" ["p", "g"] (a "re:lower" [a "re:plus" [v "p", v "g"]])
    (a "re:plus" [a "re:lower" [v "p"], v "g"]),
  equation "lower-capture" ["g", "p"] (a "re:lower" [a "re:capture" [v "g", v "p"]])
    (a "re:capture" [v "g", a "re:lower" [v "p"]]),
  equation "lower-exact" ["p", "n"] (a "re:lower" [a "re:repeat-exact" [v "p", v "n"]])
    (a "re:repeat-exact" [a "re:lower" [v "p"], v "n"]),
  equation "lower-at-least" ["p", "n", "g"] (a "re:lower" [a "re:repeat-at-least" [v "p", v "n", v "g"]])
    (a "re:repeat-at-least" [a "re:lower" [v "p"], v "n", v "g"]),
  equation "lower-bounded" ["p", "low", "extra", "g"]
    (a "re:lower" [a "re:repeat-bounded" [v "p", v "low", v "extra", v "g"]])
    (a "re:repeat-bounded" [a "re:lower" [v "p"], v "low", v "extra", v "g"]),
  equation "compile-authored" ["p"] (a "re:compile-authored" [v "p"])
    (a "re:compile-acc" [a "re:lower" [v "p"]]),
  equation "compile-acc" ["p"] (a "re:compile-acc" [v "p"])
    (a "re:code" [a "re:root", row (a "re:match" [a "re:end"])
      (emitAcc (v "p") (a "re:end") (a "re:root") (a "LNil"))]),
  equation "emit-acc-zero" ["k", "at", "tail"]
    (emitAcc (a "re:zero") (v "k") (v "at") (v "tail"))
    (row (a "re:fail" [v "at"]) (v "tail")),
  equation "emit-acc-epsilon" ["k", "at", "tail"]
    (emitAcc (a "re:epsilon") (v "k") (v "at") (v "tail"))
    (row (a "re:jump" [v "at", v "k"]) (v "tail")),
  equation "emit-acc-literal" ["a", "k", "at", "tail"]
    (emitAcc (a "re:literal" [v "a"]) (v "k") (v "at") (v "tail"))
    (row (a "re:char" [v "at", v "a", v "k"]) (v "tail")),
  equation "emit-acc-any" ["k", "at", "tail"]
    (emitAcc (a "re:any") (v "k") (v "at") (v "tail"))
    (row (a "re:any-at" [v "at", v "k"]) (v "tail")),
  equation "emit-acc-class" ["ranges", "k", "at", "tail"]
    (emitAcc (a "re:class" [v "ranges"]) (v "k") (v "at") (v "tail"))
    (row (a "re:class-at" [v "at", v "ranges", v "k"]) (v "tail")),
  equation "emit-acc-assertion" ["which", "k", "at", "tail"]
    (emitAcc (a "re:assert" [v "which"]) (v "k") (v "at") (v "tail"))
    (row (a "re:assert-at" [v "at", v "which", v "k"]) (v "tail")),
  equation "emit-acc-sequence" ["p", "q", "k", "at", "tail"]
    (emitAcc (a "re:seq" [v "p", v "q"]) (v "k") (v "at") (v "tail"))
    (row (a "re:jump" [v "at", a "re:left" [v "at"]])
      (emitAcc (v "p") (a "re:right" [v "at"]) (a "re:left" [v "at"])
        (emitAcc (v "q") (v "k") (a "re:right" [v "at"]) (v "tail")))),
  equation "emit-acc-alternative" ["p", "q", "k", "at", "tail"]
    (emitAcc (a "re:alt" [v "p", v "q"]) (v "k") (v "at") (v "tail"))
    (row (a "re:split" [v "at", a "re:left" [v "at"], a "re:right" [v "at"]])
      (emitAcc (v "p") (v "k") (a "re:left" [v "at"])
        (emitAcc (v "q") (v "k") (a "re:right" [v "at"]) (v "tail")))),
  equation "emit-acc-optional-greedy" ["p", "k", "at", "tail"]
    (emitAcc (a "re:optional" [v "p", a "Greedy"]) (v "k") (v "at") (v "tail"))
    (row (a "re:split" [v "at", a "re:body" [v "at"], v "k"])
      (emitAcc (v "p") (v "k") (a "re:body" [v "at"]) (v "tail"))),
  equation "emit-acc-optional-lazy" ["p", "k", "at", "tail"]
    (emitAcc (a "re:optional" [v "p", a "Lazy"]) (v "k") (v "at") (v "tail"))
    (row (a "re:split" [v "at", v "k", a "re:body" [v "at"]])
      (emitAcc (v "p") (v "k") (a "re:body" [v "at"]) (v "tail"))),
  equation "emit-acc-star-greedy" ["p", "k", "at", "tail"]
    (emitAcc (a "re:star" [v "p", a "Greedy"]) (v "k") (v "at") (v "tail"))
    (row (a "re:split" [v "at", a "re:body" [v "at"], v "k"])
      (row (a "re:split" [a "re:loop" [v "at"], a "re:body" [v "at"], v "k"])
        (emitAcc (v "p") (a "re:loop" [v "at"]) (a "re:body" [v "at"]) (v "tail")))),
  equation "emit-acc-star-lazy" ["p", "k", "at", "tail"]
    (emitAcc (a "re:star" [v "p", a "Lazy"]) (v "k") (v "at") (v "tail"))
    (row (a "re:split" [v "at", v "k", a "re:body" [v "at"]])
      (row (a "re:split" [a "re:loop" [v "at"], v "k", a "re:body" [v "at"]])
        (emitAcc (v "p") (a "re:loop" [v "at"]) (a "re:body" [v "at"]) (v "tail")))),
  equation "emit-acc-plus-greedy" ["p", "k", "at", "tail"]
    (emitAcc (a "re:plus" [v "p", a "Greedy"]) (v "k") (v "at") (v "tail"))
    (row (a "re:jump" [v "at", a "re:body" [v "at"]])
      (row (a "re:split" [a "re:loop" [v "at"], a "re:body" [v "at"], v "k"])
        (emitAcc (v "p") (a "re:loop" [v "at"]) (a "re:body" [v "at"]) (v "tail")))),
  equation "emit-acc-plus-lazy" ["p", "k", "at", "tail"]
    (emitAcc (a "re:plus" [v "p", a "Lazy"]) (v "k") (v "at") (v "tail"))
    (row (a "re:jump" [v "at", a "re:body" [v "at"]])
      (row (a "re:split" [a "re:loop" [v "at"], v "k", a "re:body" [v "at"]])
        (emitAcc (v "p") (a "re:loop" [v "at"]) (a "re:body" [v "at"]) (v "tail")))),
  equation "emit-acc-capture" ["g", "p", "k", "at", "tail"]
    (emitAcc (a "re:capture" [v "g", v "p"]) (v "k") (v "at") (v "tail"))
    (row (a "re:save" [v "at", v "g", a "Start", a "re:body" [v "at"]])
      (row (a "re:save" [a "re:close" [v "at"], v "g", a "End", v "k"])
        (emitAcc (v "p") (a "re:close" [v "at"]) (a "re:body" [v "at"]) (v "tail"))))]

def theory : LanguageDef.Source where
  name := "RegexSelectionCompilerV1"
  types := [⟨"ReValue", .builtinString⟩]
  terms := terms
  equations := equations
  rewrites := []

open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

def authored : LanguageDef.Source := languageDef! {
  name : "RegexSelectionCompilerV1"
  types { ![str] as ReValue }
  terms {
    «re:compile». p:ReValue |- "re:compile" p : ReValue;
    «re:emit». p:ReValue, k:ReValue, «at»:ReValue |- "re:emit" p k «at» : ReValue;
    «re:append». first:ReValue, second:ReValue |- "re:append" first second : ReValue;
    «re:zero». |- "re:zero" : ReValue;
    «re:epsilon». |- "re:epsilon" : ReValue;
    «re:literal». a:ReValue |- "re:literal" a : ReValue;
    «re:any». |- "re:any" : ReValue;
    «re:class». ranges:ReValue |- "re:class" ranges : ReValue;
    «re:assert». which:ReValue |- "re:assert" which : ReValue;
    «re:seq». p:ReValue, q:ReValue |- "re:seq" p q : ReValue;
    «re:alt». p:ReValue, q:ReValue |- "re:alt" p q : ReValue;
    «re:optional». p:ReValue, preference:ReValue |- "re:optional" p preference : ReValue;
    «re:star». p:ReValue, preference:ReValue |- "re:star" p preference : ReValue;
    «re:plus». p:ReValue, preference:ReValue |- "re:plus" p preference : ReValue;
    «re:capture». group:ReValue, p:ReValue |- "re:capture" group p : ReValue;
    «re:code». entry:ReValue, rows:ReValue |- "re:code" entry rows : ReValue;
    «re:fail». «at»:ReValue |- "re:fail" «at» : ReValue;
    «re:match». «at»:ReValue |- "re:match" «at» : ReValue;
    «re:char». «at»:ReValue, a:ReValue, next:ReValue |- "re:char" «at» a next : ReValue;
    «re:class-at». «at»:ReValue, ranges:ReValue, next:ReValue |- "re:class-at" «at» ranges next : ReValue;
    «re:any-at». «at»:ReValue, next:ReValue |- "re:any-at" «at» next : ReValue;
    «re:assert-at». «at»:ReValue, which:ReValue, next:ReValue |- "re:assert-at" «at» which next : ReValue;
    «re:jump». «at»:ReValue, next:ReValue |- "re:jump" «at» next : ReValue;
    «re:split». «at»:ReValue, first:ReValue, second:ReValue |- "re:split" «at» first second : ReValue;
    «re:save». «at»:ReValue, group:ReValue, boundary:ReValue, next:ReValue |- "re:save" «at» group boundary next : ReValue;
    «re:left». «at»:ReValue |- "re:left" «at» : ReValue;
    «re:right». «at»:ReValue |- "re:right" «at» : ReValue;
    «re:body». «at»:ReValue |- "re:body" «at» : ReValue;
    «re:loop». «at»:ReValue |- "re:loop" «at» : ReValue;
    «re:close». «at»:ReValue |- "re:close" «at» : ReValue;
    «re:root». |- "re:root" : ReValue;
    «re:end». |- "re:end" : ReValue;
    Greedy. |- "Greedy" : ReValue;
    Lazy. |- "Lazy" : ReValue;
    Start. |- "Start" : ReValue;
    End. |- "End" : ReValue;
    LNil. |- "LNil" : ReValue;
    LCons. head:ReValue, tail:ReValue |- "LCons" head tail : ReValue;
    «re:range». low:ReValue, high:ReValue |- "re:range" low high : ReValue;
    «re:count-zero». |- "re:count-zero" : ReValue;
    «re:count-succ». n:ReValue |- "re:count-succ" n : ReValue;
    «re:repeat-prefix». p:ReValue, n:ReValue, tail:ReValue |- "re:repeat-prefix" p n tail : ReValue;
    «re:repeat-options». p:ReValue, n:ReValue, preference:ReValue |- "re:repeat-options" p n preference : ReValue;
    «re:repeat-exact». p:ReValue, n:ReValue |- "re:repeat-exact" p n : ReValue;
    «re:repeat-at-least». p:ReValue, n:ReValue, preference:ReValue |- "re:repeat-at-least" p n preference : ReValue;
    «re:repeat-bounded». p:ReValue, low:ReValue, extra:ReValue, preference:ReValue |- "re:repeat-bounded" p low extra preference : ReValue;
    «re:lower». p:ReValue |- "re:lower" p : ReValue;
    «re:compile-authored». p:ReValue |- "re:compile-authored" p : ReValue;
    «re:compile-acc». p:ReValue |- "re:compile-acc" p : ReValue;
    «re:emit-acc». p:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |- "re:emit-acc" p k «at» tail : ReValue;
  }
  equations {
    compile. p:ReValue |- "re:compile"(p) =
      "re:code"("re:root"(), LCons("re:match"("re:end"()), "re:emit"(p, "re:end"(), "re:root"())));
    «append-nil». tail:ReValue |- "re:append"(LNil(), tail) = tail;
    «append-cons». h:ReValue, t:ReValue, tail:ReValue |-
      "re:append"(LCons(h, t), tail) = LCons(h, "re:append"(t, tail));
    zero. k:ReValue, «at»:ReValue |- "re:emit"("re:zero"(), k, «at») =
      LCons("re:fail"(«at»), LNil());
    epsilon. k:ReValue, «at»:ReValue |- "re:emit"("re:epsilon"(), k, «at») =
      LCons("re:jump"(«at», k), LNil());
    literal. a:ReValue, k:ReValue, «at»:ReValue |- "re:emit"("re:literal"(a), k, «at») =
      LCons("re:char"(«at», a, k), LNil());
    any. k:ReValue, «at»:ReValue |- "re:emit"("re:any"(), k, «at») =
      LCons("re:any-at"(«at», k), LNil());
    «class». ranges:ReValue, k:ReValue, «at»:ReValue |- "re:emit"("re:class"(ranges), k, «at») =
      LCons("re:class-at"(«at», ranges, k), LNil());
    assertion. which:ReValue, k:ReValue, «at»:ReValue |- "re:emit"("re:assert"(which), k, «at») =
      LCons("re:assert-at"(«at», which, k), LNil());
    sequence. p:ReValue, q:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:seq"(p, q), k, «at») =
      LCons("re:jump"(«at», "re:left"(«at»)),
        "re:append"("re:emit"(p, "re:right"(«at»), "re:left"(«at»)),
                    "re:emit"(q, k, "re:right"(«at»))));
    alternative. p:ReValue, q:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:alt"(p, q), k, «at») =
      LCons("re:split"(«at», "re:left"(«at»), "re:right"(«at»)),
        "re:append"("re:emit"(p, k, "re:left"(«at»)), "re:emit"(q, k, "re:right"(«at»))));
    «optional-greedy». p:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:optional"(p, Greedy()), k, «at») =
      LCons("re:split"(«at», "re:body"(«at»), k), "re:emit"(p, k, "re:body"(«at»)));
    «optional-lazy». p:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:optional"(p, Lazy()), k, «at») =
      LCons("re:split"(«at», k, "re:body"(«at»)), "re:emit"(p, k, "re:body"(«at»)));
    «star-greedy». p:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:star"(p, Greedy()), k, «at») =
      LCons("re:split"(«at», "re:body"(«at»), k),
        LCons("re:split"("re:loop"(«at»), "re:body"(«at»), k),
          "re:emit"(p, "re:loop"(«at»), "re:body"(«at»))));
    «star-lazy». p:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:star"(p, Lazy()), k, «at») =
      LCons("re:split"(«at», k, "re:body"(«at»)),
        LCons("re:split"("re:loop"(«at»), k, "re:body"(«at»)),
          "re:emit"(p, "re:loop"(«at»), "re:body"(«at»))));
    «plus-greedy». p:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:plus"(p, Greedy()), k, «at») =
      LCons("re:jump"(«at», "re:body"(«at»)),
        LCons("re:split"("re:loop"(«at»), "re:body"(«at»), k),
          "re:emit"(p, "re:loop"(«at»), "re:body"(«at»))));
    «plus-lazy». p:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:plus"(p, Lazy()), k, «at») =
      LCons("re:jump"(«at», "re:body"(«at»)),
        LCons("re:split"("re:loop"(«at»), k, "re:body"(«at»)),
          "re:emit"(p, "re:loop"(«at»), "re:body"(«at»))));
    capture. g:ReValue, p:ReValue, k:ReValue, «at»:ReValue |-
      "re:emit"("re:capture"(g, p), k, «at») =
      LCons("re:save"(«at», g, Start(), "re:body"(«at»)),
        LCons("re:save"("re:close"(«at»), g, End(), k),
          "re:emit"(p, "re:close"(«at»), "re:body"(«at»))));
    «repeat-prefix-zero». p:ReValue, tail:ReValue |-
      "re:repeat-prefix"(p, "re:count-zero"(), tail) = tail;
    «repeat-prefix-succ». p:ReValue, n:ReValue, tail:ReValue |-
      "re:repeat-prefix"(p, "re:count-succ"(n), tail) = "re:seq"(p, "re:repeat-prefix"(p, n, tail));
    «repeat-options-zero». p:ReValue, g:ReValue |-
      "re:repeat-options"(p, "re:count-zero"(), g) = "re:epsilon"();
    «repeat-options-succ». p:ReValue, n:ReValue, g:ReValue |-
      "re:repeat-options"(p, "re:count-succ"(n), g) =
        "re:optional"("re:seq"(p, "re:repeat-options"(p, n, g)), g);
    «repeat-exact». p:ReValue, n:ReValue |-
      "re:repeat-exact"(p, n) = "re:repeat-prefix"(p, n, "re:epsilon"());
    «repeat-at-least-zero». p:ReValue, g:ReValue |-
      "re:repeat-at-least"(p, "re:count-zero"(), g) = "re:star"(p, g);
    «repeat-at-least-succ». p:ReValue, n:ReValue, g:ReValue |-
      "re:repeat-at-least"(p, "re:count-succ"(n), g) = "re:repeat-prefix"(p, n, "re:plus"(p, g));
    «repeat-bounded». p:ReValue, low:ReValue, extra:ReValue, g:ReValue |-
      "re:repeat-bounded"(p, low, extra, g) = "re:repeat-prefix"(p, low, "re:repeat-options"(p, extra, g));
    «lower-zero». |- "re:lower"("re:zero"()) = "re:zero"();
    «lower-epsilon». |- "re:lower"("re:epsilon"()) = "re:epsilon"();
    «lower-literal». a:ReValue |- "re:lower"("re:literal"(a)) = "re:literal"(a);
    «lower-any». |- "re:lower"("re:any"()) = "re:any"();
    «lower-class». ranges:ReValue |- "re:lower"("re:class"(ranges)) = "re:class"(ranges);
    «lower-assertion». which:ReValue |- "re:lower"("re:assert"(which)) = "re:assert"(which);
    «lower-sequence». p:ReValue, q:ReValue |-
      "re:lower"("re:seq"(p, q)) = "re:seq"("re:lower"(p), "re:lower"(q));
    «lower-alternative». p:ReValue, q:ReValue |-
      "re:lower"("re:alt"(p, q)) = "re:alt"("re:lower"(p), "re:lower"(q));
    «lower-optional». p:ReValue, g:ReValue |-
      "re:lower"("re:optional"(p, g)) = "re:optional"("re:lower"(p), g);
    «lower-star». p:ReValue, g:ReValue |-
      "re:lower"("re:star"(p, g)) = "re:star"("re:lower"(p), g);
    «lower-plus». p:ReValue, g:ReValue |-
      "re:lower"("re:plus"(p, g)) = "re:plus"("re:lower"(p), g);
    «lower-capture». g:ReValue, p:ReValue |-
      "re:lower"("re:capture"(g, p)) = "re:capture"(g, "re:lower"(p));
    «lower-exact». p:ReValue, n:ReValue |-
      "re:lower"("re:repeat-exact"(p, n)) = "re:repeat-exact"("re:lower"(p), n);
    «lower-at-least». p:ReValue, n:ReValue, g:ReValue |-
      "re:lower"("re:repeat-at-least"(p, n, g)) = "re:repeat-at-least"("re:lower"(p), n, g);
    «lower-bounded». p:ReValue, low:ReValue, extra:ReValue, g:ReValue |-
      "re:lower"("re:repeat-bounded"(p, low, extra, g)) = "re:repeat-bounded"("re:lower"(p), low, extra, g);
    «compile-authored». p:ReValue |- "re:compile-authored"(p) = "re:compile-acc"("re:lower"(p));
    «compile-acc». p:ReValue |- "re:compile-acc"(p) =
      "re:code"("re:root"(), LCons("re:match"("re:end"()),
        "re:emit-acc"(p, "re:end"(), "re:root"(), LNil())));
    «emit-acc-zero». k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:zero"(), k, «at», tail) = LCons("re:fail"(«at»), tail);
    «emit-acc-epsilon». k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:epsilon"(), k, «at», tail) = LCons("re:jump"(«at», k), tail);
    «emit-acc-literal». a:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:literal"(a), k, «at», tail) = LCons("re:char"(«at», a, k), tail);
    «emit-acc-any». k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:any"(), k, «at», tail) = LCons("re:any-at"(«at», k), tail);
    «emit-acc-class». ranges:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:class"(ranges), k, «at», tail) = LCons("re:class-at"(«at», ranges, k), tail);
    «emit-acc-assertion». which:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:assert"(which), k, «at», tail) = LCons("re:assert-at"(«at», which, k), tail);
    «emit-acc-sequence». p:ReValue, q:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:seq"(p, q), k, «at», tail) =
      LCons("re:jump"(«at», "re:left"(«at»)),
        "re:emit-acc"(p, "re:right"(«at»), "re:left"(«at»),
          "re:emit-acc"(q, k, "re:right"(«at»), tail)));
    «emit-acc-alternative». p:ReValue, q:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:alt"(p, q), k, «at», tail) =
      LCons("re:split"(«at», "re:left"(«at»), "re:right"(«at»)),
        "re:emit-acc"(p, k, "re:left"(«at»), "re:emit-acc"(q, k, "re:right"(«at»), tail)));
    «emit-acc-optional-greedy». p:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:optional"(p, Greedy()), k, «at», tail) =
      LCons("re:split"(«at», "re:body"(«at»), k), "re:emit-acc"(p, k, "re:body"(«at»), tail));
    «emit-acc-optional-lazy». p:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:optional"(p, Lazy()), k, «at», tail) =
      LCons("re:split"(«at», k, "re:body"(«at»)), "re:emit-acc"(p, k, "re:body"(«at»), tail));
    «emit-acc-star-greedy». p:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:star"(p, Greedy()), k, «at», tail) =
      LCons("re:split"(«at», "re:body"(«at»), k),
        LCons("re:split"("re:loop"(«at»), "re:body"(«at»), k),
          "re:emit-acc"(p, "re:loop"(«at»), "re:body"(«at»), tail)));
    «emit-acc-star-lazy». p:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:star"(p, Lazy()), k, «at», tail) =
      LCons("re:split"(«at», k, "re:body"(«at»)),
        LCons("re:split"("re:loop"(«at»), k, "re:body"(«at»)),
          "re:emit-acc"(p, "re:loop"(«at»), "re:body"(«at»), tail)));
    «emit-acc-plus-greedy». p:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:plus"(p, Greedy()), k, «at», tail) =
      LCons("re:jump"(«at», "re:body"(«at»)),
        LCons("re:split"("re:loop"(«at»), "re:body"(«at»), k),
          "re:emit-acc"(p, "re:loop"(«at»), "re:body"(«at»), tail)));
    «emit-acc-plus-lazy». p:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:plus"(p, Lazy()), k, «at», tail) =
      LCons("re:jump"(«at», "re:body"(«at»)),
        LCons("re:split"("re:loop"(«at»), k, "re:body"(«at»)),
          "re:emit-acc"(p, "re:loop"(«at»), "re:body"(«at»), tail)));
    «emit-acc-capture». g:ReValue, p:ReValue, k:ReValue, «at»:ReValue, tail:ReValue |-
      "re:emit-acc"("re:capture"(g, p), k, «at», tail) =
      LCons("re:save"(«at», g, Start(), "re:body"(«at»)),
        LCons("re:save"("re:close"(«at»), g, End(), k),
          "re:emit-acc"(p, "re:close"(«at»), "re:body"(«at»), tail)));
  }
  rewrites {}
}

theorem authored_exact : authored = theory := rfl

def portableText : String := Text.render (Portable.sourceCodec.encode authored)

def readPortable? (source : String) : Option LanguageDef.Source :=
  (Text.read? source).bind Portable.sourceCodec.decode

theorem portable_recovery : readPortable? portableText = some theory := by
  simp [readPortable?, portableText, Portable.sourceCodec.decode_encode, authored_exact]

theorem equation_count : theory.equations.length = 58 := by decide
theorem term_count : theory.terms.length = 50 := by decide

/-- Data remains an equational theory, not installed host rewrite rules. -/
theorem no_implicit_host_rewrite : theory.rewrites = [] := rfl

theorem entry_and_repeat_paths_distinct (address : Pattern) :
    a "re:body" [address] ≠ a "re:loop" [address] := by
  simp [a]

theorem capture_closing_address_is_not_body_address (address : Pattern) :
    a "re:close" [address] ≠ a "re:body" [address] := by
  simp [a]

theorem greedy_and_lazy_have_distinct_targets :
    theory.equations[13]?.map Equation.right ≠ theory.equations[14]?.map Equation.right := by decide

end Mettapedia.GSLT.LanguageDef.ModuleFormat.RegexSelectionAuthoring

end
