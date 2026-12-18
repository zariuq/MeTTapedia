module

public import Mettapedia.Validation.GSLT.TelescopeRecordRows
public import Mettapedia.Validation.GSLT.TelescopeRecordSignature
public import Mettapedia.Validation.GSLT.TelescopeRecordEvidence

/-!
# Checked dependent declarations as comparison records

Each line of `rows` uses the ordinary six fields of a typed family
reading. The accompanying signature retains the judgment boundaries,
the registered profiles, the site ordinals and the receipts at the
corresponding positions of the declaration ledger.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TelescopeRecord

open Lean (Json toJson)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open FamilyRecord (array tag kind)
open LbnfDecode (Decode)
open ModuleGrammar (Files)
open ModuleTelescope (Checked)

variable {raw : Files Atom} {pick : Option String} (owner : String) (c : Checked raw pick)

def signature : Decode String := do
  let fields ← header c owner
  return (Json.mkObj (fields ++ [("checks",array (Evidence.entries c))])).compress

/-- Each selected occurrence gives its own line and a checked formation
at that position. Equal lines at different positions remain distinct. -/
theorem occurrence {lines : List String} (emitted : rows owner c = .ok lines)
    (i : c.theory.Index) :
    let t := c.theory
    let site := t.original i
    ∃ row, lines[i.val]? = some row ∧ instruction owner c i = .ok row ∧
      Motion.lower t.entry t.judgments (t.advice t.entry site) site = some (t.atIndex i) ∧
      Valid t.entry (t.atIndex i).formation := by
  obtain ⟨len,read⟩ := List.forall₂_iff_get.mp (ordered owner c emitted)
  have left : i.val < (List.finRange c.theory.source.sites.length).length := by simp
  have right := left.trans_eq len
  exact ⟨_,List.getElem?_eq_getElem right,by simpa using read _ left right,
    c.theory.occurred i,c.formed.sites i⟩

#print axioms occurrence

end Mettapedia.Validation.GSLT.TelescopeRecord
