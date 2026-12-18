module

public import Mettapedia.Validation.GSLT.TelescopeRecord
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceRequests
import Mettapedia.Data.List.ExceptMapM

/-!
# Ordered readings of checked indexed rules

Each rule is observed in its own telescope, using its identity
substitution. The field types, two endpoint types and child queries
are those of the selected open citation. A source label comes from
its creating instance, even when the installed name was qualified.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedRecord

open Lean (Json toJson)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource.LbnfDecode (Decode)
open FamilyRecord (array tag)

open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)
open ModuleSource (Origin Item)
open ModuleSource.ReplacementOccurrences (asRule)

def symbols (e : Entry) : TelescopeRecord.Symbols where
  lookup c := (e.registration.profiles.lookup c).map fun profile => (c.toString,profile.arity)
  levels := e.toSource.levels

def written (k : Kind) (item : Item) : Option RewriteRule :=
  match k,item.body with
  | .step,.rewrite r => some r
  | .equation,.equation r => some (asRule r)
  | _,_ => none

variable (p : Program) (k : Kind)

def positions : List (Origin × RewriteRule) :=
  p.entry.value.entries.filterMap fun item => (written k item).map (item.origin,·)

theorem position_order : (positions p k).map Prod.snd = (p.sites k).map Rule.written := by
  rw [p.sites_exact]
  cases k <;> simp only [positions,Program.written,Source.language,ModuleSource.flattenRaw,
    List.map_filterMap]
  all_goals
    congr 1
    funext item
    unfold written
    cases item.body <;> rfl

theorem position_count : (positions p k).length = (p.sites k).length := by
  simpa only [List.length_map] using congrArg List.length (position_order p k)

abbrev Index := Fin (p.sites k).length

variable (i : Index p k)

def source : Origin × RewriteRule :=
  (positions p k).get (i.cast (position_count p k).symm)

def citation : Citation p ((p.sites k).get i).clause.frame.slots.length :=
  ⟨k,i,ids⟩

theorem origin :
    ∃ item ∈ p.entry.value.entries, item.origin = (source p k i).1 ∧
      written k item = some (citation p k i).row.written := by
  have found : source p k i ∈ positions p k := List.get_mem _ _
  obtain ⟨item,mem,hit⟩ := List.mem_filterMap.mp found
  obtain ⟨r,ok,same⟩ := Option.map_eq_some_iff.mp hit
  have eq := congrArg (fun rs => rs[i.val]?) (position_order p k)
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (i.isLt.trans_eq (position_count p k).symm),Option.map_some,
    Option.some.injEq] at eq
  change (source p k i).2 = (citation p k i).row.written at eq
  exact ⟨item,mem,congrArg Prod.fst same,ok.trans (congrArg some ((congrArg Prod.snd same).trans eq))⟩

theorem legal : (citation p k i).Legal (citation p k i).frame.context := by
  refine ⟨(citation p k i).row.result.declarations.2.1.context,fun j => ?_⟩
  simp only [citation,ids,subst_ids]
  exact .var j

def query {n : Nat} (v : TelescopeRecord.Symbols) (scope : TelescopeRecord.Scope)
    (q : Query n) : Decode Json :=
  let name := match q with
    | .step .. => "step"
    | .law .. => "equation"
    | .path .. => "path"
  TelescopeRecord.endpoints v scope name q.left.type q.right.type q.left.term q.right.term

variable (owner : String)

def instruction : Decode String := do
  let c := citation p k i
  let v := symbols p.entry
  let names := c.frame.slots.reverse.map Prod.fst
  let scope := TelescopeRecord.roles names
  let ctx ← TelescopeRecord.fields v names c.frame.context
  let head ← query v scope c.result
  let calls ← c.children.mapM fun child => do
    return tag "call" [array [],array [],← query v scope child]
  return (array [.str owner,toJson i.val,.str (source p k i).1.name,ctx,head,array calls]).compress

def rowsFor : Decode (List String) :=
  (List.finRange (p.sites k).length).mapM fun j => instruction p k j owner

theorem ordered {lines : List String} (ok : rowsFor p k owner = .ok lines) :
    List.Forall₂ (fun j s => instruction p k j owner = .ok s)
      (List.finRange (p.sites k).length) lines :=
  Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok

/-- Each child is a typed request at the original premise ordinal,
including when two requested pairs coincide. -/
theorem occurrence {lines : List String} (ok : rowsFor p k owner = .ok lines) :
    let c := citation p k i
    ∃ line, lines[i.val]? = some line ∧ instruction p k i owner = .ok line ∧
      c.result.Typed p.entry c.frame.context ∧
      ∀ j : Fin c.row.written.premises.length,
        ∃ a : Edge p.entry c.frame.context .step,
          premise p.entry p.forms c.frame.scope (c.row.written.premises.get j) = .ok a.endpoints ∧
          c.children[j.val]? = some (a.demand c.args) ∧
          (a.demand c.args).Typed p.entry c.frame.context := by
  obtain ⟨len,read⟩ := List.forall₂_iff_get.mp (ordered p k owner ok)
  have left : i.val < (List.finRange (p.sites k).length).length := by simp
  have right := left.trans_eq len
  let c := citation p k i
  have valid := legal p k i
  refine ⟨_,List.getElem?_eq_getElem right,by simpa using read _ left right,
    c.result_typed _ valid,fun j => ?_⟩
  obtain ⟨a,seen,atChild⟩ := c.premise_at j
  exact ⟨a,seen,atChild,a.typed c.args valid.1 valid.2⟩

/-- Rewrite and equation ordinals belong to separate inventories. -/
def rows (owner : String) (p : Program) : Decode (List String) := do
  return (← rowsFor p .step owner) ++ (← rowsFor p .equation owner)

#print axioms origin
#print axioms occurrence

end Mettapedia.Validation.GSLT.IndexedRecord
