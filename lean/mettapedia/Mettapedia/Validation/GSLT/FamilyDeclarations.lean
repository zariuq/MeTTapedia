module

public import Mettapedia.Validation.GSLT.FamilyRecord
import all Mettapedia.Validation.GSLT.FamilyRecord
import all Lean.Data.Json.Basic
public import Mettapedia.Validation.GSLT.TelescopeRecordSignature
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly
public import Mettapedia.Data.Except.BindOk

/-!
# The vocabulary of a checked parametric application

Source positions are array indices in each of the four namespaces.
The original formal context of a rule belongs to its scheme. A
particular contextual reading and its typed calls are reported by
`FamilyRecord.instruction`. External signatures are marked on the
suffix in which the provider check actually installed them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FamilyDeclarations

open Lean (Json toJson)
open Mettapedia.OSLF.MeTTaIL.Syntax (CarrierKind)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open ParametricDecode (Context Family Judgment Rule heads)
open FamilyRecord (array)

def carrier : CarrierKind → String
  | .ast => "ast"
  | .tokenLabel => "label"
  | .tokenRaw => "raw"
  | .tokenProof => "proofTok"
  | .tokenPath => "path"
  | .builtinInt => "Int"
  | .builtinString => "String"
  | .builtinBool => "Bool"

def family (f : Family) : Json :=
  array [.str f.head.name,toJson f.names,.str (carrier f.head.carrier)]

variable {H : Sorts} {names : List String}

def field (f : Mettapedia.GSLT.LanguageDef.Parametric.Field (Ty H (Parameter names))) : Json :=
  let ty := FamilyRecord.sort (H := H) (fun x : Parameter names => x.val)
  let binders := f.binders.map fun b => array [toJson b.1,ty b.2]
  array [.str f.name,array binders,ty f.body]

def operator (s : Scheme H Constructor) : Json :=
  array [.str s.body.label,toJson s.names,array (s.body.fields.map field),
    FamilyRecord.sort (·.val) s.body.result]

def judgment (external : Bool) (s : Scheme H Judgment) : Json :=
  let j := s.body.form
  array [.str j.label,toJson s.names,.str (TelescopeRecord.observation s.body.observation),
    array (j.inputs.map field),array (j.outputs.map field),toJson external]

def rule (s : Scheme H Rule) : Json :=
  let formals := s.body.context.map fun p => array [.str p.1,FamilyRecord.sort (·.val) p.2]
  array [.str s.body.label,toJson s.names,array formals]

variable (owner : String) (source : ParametricAssembly.Export) (c : Context)

/-- A negative premise uses the inputs of a local judgment. It introduces
no request to an external provider. -/
def denials (d : ParametricDecode.Declarations H) :=
  NegativeCalls.additions (·.body.form.label) NegativeCalls.inputs d.judgments
    (d.rules.flatMap fun r => r.body.hypotheses.flatMap NegativeCalls.asked)

def localModes (d : ParametricDecode.Declarations H) :=
  d.judgments ++ ((denials d).toOption.getD [])

def judgments :=
  let boundary := (localModes source.declarations.signature).length
  c.signature.judgments.mapIdx fun i s => judgment (decide (boundary ≤ i)) s

def header : Json :=
  Json.mkObj [("owner",.str owner),("format",.str "parametric"),("target",toJson source.target),
    ("sorts",array (c.families.map family)),
    ("operators",array (c.signature.constructors.map operator)),
    ("judgments",array (judgments source c)),("rules",array (c.signature.rules.map rule))]

def record : String := (header owner source c).compress

/-- Look up a position in the actual JSON tree. -/
def entry (column : String) (i : Nat) : Option Json :=
  ((header owner source c).getObjVal? column >>= (·.getArrVal? i)).toOption

private theorem slot (xs : List Json) (i : Nat) :
    ((array xs).getArrVal? i).toOption = xs[i]? := by
  change ((Json.arr xs.toArray).getArrVal? i).toOption = _
  rw [Json.getArrVal?,List.getElem?_toArray]
  cases xs[i]? <;> rfl

theorem at_sort (i : Nat) :
    entry owner source c "sorts" i = c.families[i]?.map family := by
  rw [← List.getElem?_map]
  exact slot _ _

theorem at_operator (i : Nat) :
    entry owner source c "operators" i = c.signature.constructors[i]?.map operator := by
  rw [← List.getElem?_map]
  exact slot _ _

theorem at_judgment (i : Nat) :
    entry owner source c "judgments" i = c.signature.judgments[i]?.map
      (judgment (decide ((localModes source.declarations.signature).length ≤ i))) := by
  exact (slot (judgments source c) i).trans List.getElem?_mapIdx

theorem at_rule (i : Nat) :
    entry owner source c "rules" i = c.signature.rules[i]?.map rule := by
  rw [← List.getElem?_map]
  exact slot _ _

variable {source c}

theorem selection {B : Type} {library : ParametricAssembly.Library}
    {spell : List B → LbnfDecode.Decode (List (ParametricExports.Action ParametricDeclarations.Block))}
    {e : ParametricAssembly.Entry B}
    (read : ParametricAssembly.assembleWith library spell e = .ok source) :
    (header owner source c).getObjVal? "target" = .ok (toJson e.target) := by
  unfold ParametricAssembly.assembleWith at read
  obtain ⟨_,_,later⟩ := Except.bind_eq_ok read
  obtain ⟨_,_,later⟩ := Except.bind_eq_ok later
  obtain ⟨_,_,result⟩ := Except.bind_eq_ok later
  cases result
  rfl

/-- The selected declarations keep their positions. The local negative
judgments precede the checked provider signatures. Only the latter are external. -/
theorem supplied (ok : ParametricRelations.supply source.declarations = .ok c) :
    ∃ ns ps js, denials source.declarations.signature = .ok ns ∧
      ParametricRelations.infer {source.declarations.signature with
        judgments := source.declarations.signature.judgments ++ ns} = .ok ps ∧
      ParametricDeclarations.checkProviders (heads source.declarations.families) ps = .ok js ∧
      (∀ i, entry owner source c "sorts" i = source.declarations.families[i]?.map family) ∧
      (∀ i, entry owner source c "operators" i =
        source.declarations.signature.constructors[i]?.map operator) ∧
      (∀ i, entry owner source c "rules" i = source.declarations.signature.rules[i]?.map rule) ∧
      (∀ i, entry owner source c "judgments" i =
        ((source.declarations.signature.judgments ++ ns).map (judgment false) ++
          js.map (judgment true))[i]?) := by
  unfold ParametricRelations.supply at ok
  obtain ⟨ns,added,rest⟩ := Except.bind_eq_ok ok
  change denials source.declarations.signature = .ok ns at added
  obtain ⟨ps,found,installed⟩ := Except.bind_eq_ok rest
  obtain ⟨js,checked,rfl⟩ := ParametricDeclarations.provider_rules installed
  refine ⟨ns,ps,js,added,found,checked,at_sort _ _ _,at_operator _ _ _,at_rule _ _ _,?_⟩
  intro i
  rw [at_judgment]
  have local_eq : localModes source.declarations.signature =
      source.declarations.signature.judgments ++ ns := by
    rw [localModes, added]
    rfl
  rw [local_eq]
  dsimp only
  generalize source.declarations.signature.judgments ++ ns = localJs
  by_cases before : i < localJs.length
  · rw [List.getElem?_append_left before,List.getElem?_append_left (by simpa using before),
      List.getElem?_map,decide_eq_false (not_le_of_gt before)]
  · have le := Nat.le_of_not_lt before
    rw [List.getElem?_append_right le,List.getElem?_append_right (by simpa using le),
      List.length_map,List.getElem?_map,decide_eq_true le]

/-- Every checked reading is still paired with the declaration at
its original ordinal and uses the same constructors and judgments.
Only the reading's own rule can gain contextual parameters. -/
theorem position (ok : ParametricRelations.supply source.declarations = .ok c)
    {i : FamilyFormation.Position c.signature} (v : ParametricVisits.Visit c.families c.signature i) :
    ∃ r, source.declarations.signature.rules[v.site.position.val]? = some r ∧
      entry owner source c "rules" v.site.position.val = some (rule r) ∧
      v.rule.body.label = r.body.label ∧ v.rule.names = r.names ∧
      (ParametricVisits.install i v.choice).constructors = c.signature.constructors ∧
      (ParametricVisits.install i v.choice).judgments = c.signature.judgments ∧
      v.replay = .ok v.groups := by
  unfold ParametricRelations.supply at ok
  obtain ⟨_,_,rest⟩ := Except.bind_eq_ok ok
  obtain ⟨_,_,installed⟩ := Except.bind_eq_ok rest
  obtain ⟨_,_,rfl⟩ := ParametricDeclarations.provider_rules installed
  obtain ⟨atI,label,parameters⟩ := v.ordinal
  refine ⟨source.declarations.signature.rules.get i,?_,?_,label,parameters,rfl,rfl,v.checked⟩
  · rw [atI,List.getElem?_eq_getElem i.isLt]
    rfl
  · rw [at_rule,atI,List.getElem?_eq_getElem i.isLt]
    rfl

#print axioms selection
#print axioms supplied
#print axioms position

end Mettapedia.Validation.GSLT.FamilyDeclarations
