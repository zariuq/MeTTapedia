module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader
public import Mettapedia.GSLT.Compilation.Correctness.RequestInputControls

/-!
# Controls for changes of symbols

A permutation of declarations places the called rule before its
caller. The response still has to mention the outer binder. Separately,
an identification can make a disequality false and a nonunit act as
the empty collection. These are actual failures of transport.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural.Controls

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (mapPattern mapRewriteRule)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (Providers Rules)
open Control (ReflectsUnit splice_iff)
open RequestInputControls

def reverse : Table where
  constructors := [("Box","Container"),("Ask","Query"),("Echo","Reply"),("Yes","Answer")]
  positions := [2,1,0]

def receiver (privateName : Bool) : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Messages" [] [] []
    ([produce privateName,consume,outer].map (mapRewriteRule reverse.symbols))

theorem all_sites (privateName : Bool) :
    reverse.Admitted (exampleLanguage privateName) (receiver privateName) := by
  apply (reverse.verify_iff _ _).mp
  cases privateName <;> decide +kernel

theorem transported :
    let f := (all_sites false).presentation
    checkStep .empty (receiver false) (f.term subject) (f.rules.carry (proof false)) =
      some (f.term (under yes)) := by
  intro f
  apply (Inputs.checkStep_eq_some_iff .schematic _ _ _).mpr
  exact f.raw ((Inputs.checkStep_eq_some_iff .schematic _ _ _).mp outer_recovered)

theorem capture_still_fails :
    let f := (all_sites true).presentation
    checkStep .empty (receiver true) (f.term subject) (f.rules.carry (proof true)) = none := by
  decide +kernel

theorem wrong_position :
    ¬ ({reverse with positions := [1,2,0]} : Table).Admitted
      (exampleLanguage false) (receiver false) := by
  rw [← Table.verify_iff]
  decide +kernel

def collapse : Table := {constructors := [("Other","Unit")]}

def neq : Engine.RelationEnv where
  tuples _ args :=
    match args with
    | [a,b] => if a = b then [] else [[a,b]]
    | _ => []

theorem inequality_lost : ¬ Providers collapse.symbols neq neq := by
  intro maps
  let pair := [Pattern.apply "Other" [],Pattern.apply "Unit" []]
  have ok : pair ∈ neq.tuples "different" pair := by decide +kernel
  have wrong := maps.facts "different" pair pair ok
  exact (by decide +kernel :
    pair.map (mapPattern collapse.symbols) ∉
      neq.tuples (collapse.symbols.relation "different") (pair.map (mapPattern collapse.symbols))) wrong

theorem unit_lost : ¬ ReflectsUnit collapse.symbols (some "Unit") := by
  intro h
  have wrong := h "Other" (by decide +kernel)
  exact (by decide : some "Unit" ≠ some "Other") wrong

theorem splice_changes :
    ¬ ∀ x, (CollectionLaws.splice ⟨.hashBag,some "Unit"⟩ x).map (mapPattern collapse.symbols) =
      CollectionLaws.splice ⟨.hashBag,(some "Unit").map collapse.symbols.constructor⟩
        (mapPattern collapse.symbols x) :=
  mt (splice_iff _ _ _).mp unit_lost

/-- A raw assignment to the application marker would change its role. -/
theorem quiet_collision :
    let d := {constructors := [("App",Pattern.evalHead)] : Table}
    let raw := {d.symbols with constructor := d.constructors.rename}
    ¬ Mettapedia.GSLT.LanguageDef.SchematicTransport.Reserved raw := by
  intro d raw h
  exact (by decide +kernel :
    ¬ (raw.constructor "App" == Pattern.evalHead) = ("App" == Pattern.evalHead)) (h "App")

/-- The same spelling inside a declaration is an ordinary constructor.
Its application inside a binder is renamed without capturing an index.
An actual use of the application operator keeps its role. -/
theorem literal_application :
    let d := {constructors := [("App",Pattern.evalHead),(Pattern.evalHead,"Read")] : Table}
    let op := Pattern.literalHead Pattern.evalHead
    let x := Pattern.lambda (some "x")
      (.apply Pattern.evalHead [.fvar "body",.apply "App" [.bvar 0],.apply op [.bvar 0]])
    mapPattern d.symbols x = .lambda (some "x")
      (.apply Pattern.evalHead [.fvar "body",.apply op [.bvar 0],.apply "Read" [.bvar 0]]) ∧
      op ≠ Pattern.evalHead := by
  decide +kernel

#print axioms literal_application
#print axioms transported
#print axioms capture_still_fails
#print axioms wrong_position
#print axioms inequality_lost
#print axioms splice_changes
#print axioms quiet_collision

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural.Controls
