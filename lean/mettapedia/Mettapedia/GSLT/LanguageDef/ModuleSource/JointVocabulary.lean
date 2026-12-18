module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JointDeclarations

/-!
# Shared names of indexed and ordinary objects

The same join checks the names introduced by ordinary object syntax
and by indexed families. Each application has its own identity.
Renaming preserves that identity. An export or replacement follows
the resolved declaration, so one directive may affect both readings.
The declaration bodies are still checked in their respective sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.JointDeclarations

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open JudgmentTelescopes (Section Library)
open LbnfDecode (Decode)
open ParametricAssembly (Link Layer Source)

inductive Symbol
  | sort (name : String)
  | term (name : String)
  deriving DecidableEq

abbrev Address := List Nat × Symbol × Role
abbrev Word := ModuleAlgebra.Entry Address Symbol Role
abbrev Vocabulary := List Word

def join (l r : Vocabulary) : Decode Vocabulary :=
  match ModuleAlgebra.orderedJoin? l r with
  | some items => .ok items
  | none => .error "incompatible object declarations in a joint theory"

theorem join_iff (l r : Vocabulary) :
    (∃ result, join l r = .ok result) ↔ ModuleAlgebra.Valid (l.toFinset ∪ r.toFinset) := by
  rw [← ModuleAlgebra.orderedJoin_isSome_iff]
  unfold join
  cases ModuleAlgebra.orderedJoin? l r <;> simp

theorem unique {l r out : Vocabulary} (ok : join l r = .ok out)
    {x y : Word} (left : x ∈ l) (right : y ∈ r) (same : x.label = y.label) :
    x.origin = y.origin ∧ x.body = y.body := by
  have valid := (join_iff l r).mp ⟨_,ok⟩
  have equal := valid x (by simp [left]) y (by simp [right]) (.inr same)
  exact ⟨congrArg ModuleAlgebra.Entry.origin equal,congrArg ModuleAlgebra.Entry.body equal⟩

def introduce (names : Vocabulary) (site : List Nat) (side : Role)
    (xs : List Symbol) : Decode Vocabulary :=
  join names (xs.map fun x => ⟨(site,x,side),x,side⟩)

def move (xs : Vocabulary) (source target : Symbol) : Vocabulary :=
  xs.map fun x => if x.label = source then {x with label := target} else x

theorem move_preserves (xs : Vocabulary) (source target : Symbol) :
    (move xs source target).map (fun x => (x.origin,x.body)) = xs.map (fun x => (x.origin,x.body)) := by
  rw [move,List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  split <;> rfl

/-- Only names are routed. A constructor replacement's actual type,
argument order and scope are checked by the readers of the affected
declaration. -/
structure Change where
  names : Vocabulary
  roles : List Role := []
  sections : List Section := []

def Change.add (st : Change) (side : Role) (s : Section) : Change :=
  {st with sections := if side = .movement then st.sections else st.sections ++ [s]}

def Change.action (st : Change) (side : Role) (b : Block) : Change :=
  {(st.add side (.objects b)) with roles := st.roles ++ [side]}

def modifyAt (st : Change) (a b : Symbol) (item : Block) : Decode Change := do
  let some seen := st.names.find? (·.label == a) | throw "unknown object declaration"
  let names ← join [] (move st.names a b)
  return ({st with names} : Change).action seen.body item

def publish (site : List Nat) (active : Role) (st : Change) (e : Export) : Decode Change := do
  let key := Symbol.sort e.sort
  if e.renamed.isNone && !(st.names.any (·.label == key)) then
    let names ← introduce st.names site active [key]
    return ({st with names} : Change).action active (.types [.plain e.sort])
  modifyAt st key (.sort (e.renamed.getD e.sort)) (.exports [e])

def present (b : Block) (active : Role) : Role × List Symbol :=
    match b with
    | .types ss => (active,ss.map fun a => .sort a.name)
    | .terms ts _ => (active,ts.map fun t => .term t.label)
    | .presentation rows =>
      (active,(rows.filterMap PresentationRows.Row.rule?).map fun t => .term t.label)
    | .operations ds => (.inference,ds.map fun d => .term d.name)
    | .inductives fs => (.inference,fs.flatMap fun f =>
      .sort f.name :: f.constructors.map fun c => .term c.name)
    | _ => (active,[])

def visit (site : List Nat) (active : Role) (st : Change) : Section → Decode Change
  | .judgments js => .ok (st.add .inference (.judgments js))
  | .inferences rs => .ok (st.add .inference (.inferences rs))
  | .objects (.exports es) => es.foldlM (publish site active) st
  | .objects (.replacements rs) => rs.foldlM (fun acc r =>
      modifyAt acc (.term r.old) (.term r.rule.label) (.replacements [r])) st
  | .objects b => do
    let (side,new) := present b active
    let names ← introduce st.names site side new
    return ({st with names} : Change).add side (.objects b)

theorem action_retained (st : Change) (b : Block) (r : Role) :
    (st.action r b).roles[st.roles.length]? = some r ∧
      (r ≠ .movement → (st.action r b).sections[st.sections.length]? = some (.objects b)) := by
  cases r <;> simp [Change.action,Change.add]

#print axioms unique
#print axioms move_preserves
#print axioms action_retained

end Mettapedia.GSLT.LanguageDef.ModuleSource.JointDeclarations
