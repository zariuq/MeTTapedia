module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionMap
public import Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings

/-!
# Reading finite transport tables for marked equations
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open _root_.CategoryTheory
open AuthoredCompilation (Family)
open AuthoredStages.Structural (Table)
open Mettapedia.GSLT.LanguageDef (mapEquation)
open Judgments.Meaning (declIndex)

namespace Reader

variable (P Q : Stage) (f : Family.SyntaxMap P.base Q.base) (n : Nat)

def receive (v : P.program.input.family.Use) :=
  (ResolvedCollections.table Q.program.input.family.source.literals
    Q.program.input.family.reading n).find? fun u =>
    Q.program.input.family.instruction u == Family.image f (P.program.input.family.instruction v)

/-- Exact finite source inventories suffice. In an open signature the
caller can instead supply a total family map directly. -/
def movements : Bool :=
  let a := P.program.input.family
  (List.finRange a.signature.rewrites.length).all fun i =>
    match DeterminedReadings.rewrites a.source.literals a.reading i with
    | none => false
    | some xs => xs.all fun x => (receive P Q f n x).isSome

theorem available (ok : movements P Q f n) (v : P.program.input.family.Use) :
    (receive P Q f n v).isSome := by
  let a := P.program.input.family
  have known := List.all_eq_true.mp ok v.offer.position (List.mem_finRange _)
  split at known
  · contradiction
  · rename_i rows checked
    exact List.all_eq_true.mp known v ((DeterminedReadings.rewrite_mem _ _ checked v).mpr rfl)

def arrow (ok : movements P Q f n) : P.base ⟶ Q.base where
  syntaxMap := f
  frames := by constructor <;> intros <;> contradiction
  select xs := xs.map fun x => (receive P Q f n x).get (available P Q f n ok x)
  legal xs := by
    rw [Family.matches_iff]
    simp only [Family.word,List.map_map]
    erw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    have hit := Option.some_get (available P Q f n ok x)
    unfold receive at hit
    have selected := List.find?_some hit.symm
    exact beq_iff_eq.mp selected

end Reader

/-- Tables use identity defaults. Inference indices include the final
promoted rules, whereas equation indices refer to the original source. -/
structure Plan where
  symbols : Table := {}
  heads : List Nat := []
  rules : List Nat := []
  laws : List Nat := []

namespace Plan

variable (d : Plan) (P Q : Stage)

def atIndex (xs : List Nat) (i : Nat) := xs[i]?.getD i

def Declared (i : Fin P.heads.length) :=
  let k := atIndex d.heads i.val
  let head := declaration d.symbols.symbols (P.heads.get i)
  Q.heads[k]? = some head ∧
    (declIndex Q.heads head.name).map Fin.val = some k

def Legal :=
  (∀ h ∈ (language P.program.rows).equations,
    mapEquation d.symbols.symbols h ∈ (language Q.program.rows).equations) ∧
  (∀ i : Fin P.heads.length, d.Declared P Q i) ∧
  (∀ i : Fin P.original.length,
    Q.original[atIndex d.rules i.val]? = some (inference d.symbols.symbols (P.original.get i))) ∧
  (∀ i : Fin P.promoted.length, ∃ j : Fin Q.promoted.length,
    atIndex d.rules (P.original.length + i.val) = Q.original.length + j.val ∧
      Q.promoted.get j = law d.symbols.symbols (atIndex d.laws) (P.promoted.get i))

instance : Decidable (d.Legal P Q) := by unfold Legal Declared; infer_instance

def target (ok : d.Legal P Q) (i : Fin P.heads.length) : Fin Q.heads.length :=
  ⟨atIndex d.heads i.val,(List.getElem?_eq_some_iff.mp (ok.2.1 i).1).choose⟩

def assemble (ok : d.Legal P Q) (steps : P.base ⟶ Q.base)
    (same : steps.syntaxMap.symbols = d.symbols.symbols) : Arrow P Q where
  base := steps
  operations := same.symm ▸ d.symbols.operations
  structural := same.symm ▸ ok.1
  head := d.target P Q ok
  declared i := by
    rw [same]
    obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp (ok.2.1 i).1
    exact eq
  lookup name i found := by
    rw [same,← declaration_at found]
    obtain ⟨j,hit,eq⟩ := Option.map_eq_some_iff.mp (ok.2.1 i).2
    exact hit.trans (congrArg some (Fin.ext eq))
  index := atIndex d.rules
  address := atIndex d.laws
  original i r found := by
    rw [same]
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp found
    exact ok.2.2.1 ⟨i,hi⟩
  promoted := same.symm ▸ ok.2.2.2

def read (n : Nat := 0) : Option (Arrow P Q) :=
  if verified : d.symbols.verify P.base.family.signature Q.base.family.signature then
    let f := ((d.symbols.verify_iff ..).mp verified).presentation
    if ok : d.Legal P Q then
      if all : Reader.movements P Q f n then
        some (d.assemble P Q ok (Reader.arrow P Q f n all) rfl)
      else none
    else none
  else none

theorem legal {n : Nat} {f : Arrow P Q} (ok : d.read P Q n = some f) :
    d.Legal P Q ∧ f.symbols = d.symbols.symbols ∧
      f.index = atIndex d.rules ∧ f.address = atIndex d.laws := by
  unfold read at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption,rfl,rfl,rfl⟩

#print axioms Reader.available
#print axioms Reader.arrow
#print axioms assemble
#print axioms legal

end Plan

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
