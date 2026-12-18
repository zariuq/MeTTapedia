module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementAdmission
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSystems
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader
public import Mettapedia.GSLT.Control.OperationImages

/-!
# Interpreting renamed constructors by open expressions

The table uses written names. Each declared arity contributes its own
template with the variables in their original order. Constructor codes
in a checked signature are already resolved. The interpretation therefore
works directly on open subjects, even when a constructor is written like
a formal application. The same action supplies the syntax of a typed
proof transfer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural.Table

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef (mapPattern mapPatternList_eq_map)
open Control (Alphabet SyntaxAction genericApplication)
open Control.OperatorTemplates (Action OnConstructors term)
open Roots (Family Acts point)

variable (d : Table)

def actions (sig : Alphabet) : Action :=
  (SyntaxAction.symbolic d.symbols).images sig

theorem constructors_only (sig : Alphabet) : OnConstructors (d.actions sig) := by
  refine (SyntaxAction.symbolic d.symbols).constructors sig ?_
  intro c n _ different
  have known : c ∈ d.constructors.codes.map Prod.fst := by
    by_contra absent
    have same : d.symbols.constructor c = c := Names.elsewhere absent
    exact different (by simp [genericApplication,mapPattern,mapPatternList_eq_map,List.map_map,
      Function.comp_def,same])
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp known
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp m
  exact ⟨x,rfl⟩

theorem acts {sig : Alphabet} {x : Pattern} (formed : Alphabet.admits sig x) :
    term (d.actions sig) x = mapPattern d.symbols x :=
  (SyntaxAction.symbolic d.symbols).realize formed

def interpretation (A : Stage) : Roots.Interpretation :=
  ⟨d.actions (Alphabet.declared A.definition),d.symbols.sort,d.position⟩

theorem moved (A : Family) (p : A.Original) (side : Bool) :
    term (d.interpretation A.stage).images (point p side).term =
      mapPattern d.symbols (point p side).term :=
  d.acts (Alphabet.typed (Roots.formed p side))

theorem transferred (A B : Family) {pick : A.Original → B.Original}
    (ok : Acts (d.interpretation A.stage) pick) (p : A.Original) (side : Bool) :
    (point (pick p) side).term = mapPattern d.symbols (point p side).term := by
  rw [Roots.commutes ok]
  exact d.moved A p side

open ReplacementInterpretations (Selection selection)
open IndexedOperational.OperationalColimits (Test)

variable {A B : Stage} {before after : String} {m : Selection}

/-- Check whether this assignment to the declaration names represents
the same replacement on the entire source vocabulary. The comparison
runs on open applications of the declared arities. -/
def replaces (A B : Stage) (before after : String) : Bool :=
  d.verify A.definition B.definition &&
    (selection A B before after).any fun r =>
      Alphabet.equal (Alphabet.declared A.definition) (term r.image.action) (mapPattern d.symbols)

theorem replaces_iff :
    d.replaces A B before after ↔ d.Admitted A.definition B.definition ∧
      ∃ r, selection A B before after = some r ∧
        ∀ x, Alphabet.admits (Alphabet.declared A.definition) x →
          term r.image.action x = mapPattern d.symbols x := by
  simp only [replaces,Bool.and_eq_true,verify_iff]
  refine and_congr_right fun _ => ?_
  cases selection A B before after with
  | none => simp
  | some r =>
    simp only [Option.any_some,Option.some.injEq]
    refine (Alphabet.equal_iff (SyntaxAction.templates r.image.action) (SyntaxAction.symbolic d.symbols)).trans ?_
    exact ⟨fun h => ⟨r,rfl,h⟩,by rintro ⟨_,rfl,h⟩;exact h⟩

/-- A structural certificate covers the full issued execution, including
scoped and conditional rows, whenever the two interpretations agree on
the signature. The input and output are the replacement's own terms. -/
def replacementEvidence (chosen : selection A B before after = some m)
    (ok : d.replaces A B before after)
    {x y : Pattern} (first : Alphabet.admits (Alphabet.declared A.definition) x)
    (last : Alphabet.admits (Alphabet.declared A.definition) y) (kind : Test) :
    (unrestricted A).Evidence (unrestricted A).result x y kind →
      (unrestricted B).Evidence (unrestricted B).result (term m.image.action x)
        (term m.image.action y) kind := by
  have check := (d.replaces_iff).mp ok
  have same : ∀ z, Alphabet.admits (Alphabet.declared A.definition) z →
      term m.image.action z = mapPattern d.symbols z := by
    obtain ⟨r,h,e⟩ := check.2
    cases Option.some.inj (h.symm.trans chosen)
    exact e
  let f : SymbolMap (unrestricted A) (unrestricted B) := ⟨check.1.presentation,id,check.1.frames⟩
  rw [same x first,same y last]
  exact f.evidence kind

#print axioms replaces_iff
#print axioms replacementEvidence

#print axioms constructors_only
#print axioms acts
#print axioms transferred

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural.Table
