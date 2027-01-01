import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgments

/-!
# Collection notation on the selected object language

Removing a declared bare head removes one zero from the address.
The element index and the optional remainder stay in the same order.
No associative, unit or idempotence equation is used at this boundary.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax CoreReduction
open ModuleGrammar

theorem represented (e : Entry) :
    ContextualApplications.language
      (normalizeSyntax (unwrapLanguage (presented e.name e.value))) = .ok e.language :=
  e.checked

theorem bare {l : LanguageDef.Source} {op : String} {k : CollType}
    (declared : (bareLabels l).lookup op = some k)
    (xs : List Pattern) (rest : Option String) (written : CollType) :
    unwrap (bareLabels l) (.apply op [.collection written xs rest]) =
      .collection k (xs.map (unwrap (bareLabels l))) rest := by
  simp [unwrap,unwrapList_eq_map,declared]

theorem retained {l : LanguageDef.Source} {op : String}
    (absent : (bareLabels l).lookup op = none)
    (xs : List Pattern) (rest : Option String) (written : CollType) :
    unwrap (bareLabels l) (.apply op [.collection written xs rest]) =
      .apply op [.collection written (xs.map (unwrap (bareLabels l))) rest] := by
  simp [unwrap,unwrapList_eq_map,absent]

theorem below (l : LanguageDef.Source) (x : Option String) (body arg : Pattern) :
    unwrap (bareLabels l) (.lambda x (.subst body arg)) =
      .lambda x (.subst (unwrap (bareLabels l) body) (unwrap (bareLabels l) arg)) := by
  rw [unwrap,unwrap]

theorem address (r : CollectionRepresentation) (i : Nat) :
    (plan r).childPath i = if i < 2 then some [0,i] else none := by
  cases r <;> rfl

def bagPair := Pattern.collection .hashBag [.fvar "x",.fvar "y"] none

def details (n : String) := (languageAt n).map fun e =>
  (bareLabels (presented e.name e.value),
    e.language.rewrites[1]?.map (·.left),
    e.language.rewrites[10]?.map (·.premises))

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem flat_view : details "Flat" =
    some ([("Items",.hashBag)],some (.apply "Expose" [bagPair]),
      some [.relationQuery "pair_ok" [.fvar "x",.fvar "y"]]) := by kernel_reflexivity

theorem wrapped_view : details "Wrapped" =
    some ([],some (.apply "Expose" [.apply "Items" [bagPair]]),
      some [.relationQuery "pair_ok" [.fvar "x",.fvar "y"]]) := by kernel_reflexivity

theorem merge : ((languageAt "SetEntry").bind fun e =>
    e.language.equations[2]?.map TypedSourceContexts.equationBody) =
    some ("Merge@1",[],.collection .hashSet [.fvar "x",.fvar "x"] none,.fvar "x") := by
  kernel_reflexivity

end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
