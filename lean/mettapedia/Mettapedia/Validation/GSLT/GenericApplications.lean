module

public import Mettapedia.GSLT.Compilation.Correctness.GenericApplications
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Generic theory application controls

The formal theory Streams imports its two parameter theories. Its
client defines another Names in its own scope. Resolving Streams there
would change the signature. Applying it to the actual argument would
collide with the independently declared Out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.GenericApplications

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Commands

Module Bases {
  Theory Names() { Types { Name; } Terms { A . |- "a" : Name; } }
  Theory Tags() { Types { Tag; } Terms { T . |- "t" : Tag; } }
}

Module FormalModules {
  Theory Channels(n: parent.Names) {
    n Terms { Out . c:Name |- c "!" : Proc; }
  }
  Theory Streams(ch: Channels, tags: parent.Tags) {
    (ch \/ tags) Terms { At . p:Proc, t:Tag |- p "@" t : Proc; }
  }
  Theory Behavior(ch: Channels) { ch Rewrites { Stay : (Out x) ~> (Out x); } }
  Theory Text(ch: Channels) { ch Terms { comment "--"; } }
  Theory Published(ch: Channels) { ch Exports { Name; } }
  Theory Laws(ch: Channels) { ch Equations { (Out x) == (Out x); } }
  Theory Unknown(ch: Channels) { ch Terms { Extra . q:Port |- "extra" q : Proc; } }
}

Module Client {
  Theory Names() { Types { Local; } }
  Theory Built() {
    Types { Name; Tag; Port; }
    Terms {
      A . |- "a" : Name;
      Out . c:Name |- c "!" : Proc;
      T . |- "t" : Tag;
      At . p:Proc, t:Tag |- p "@" t : Proc;
      Zero . |- "0" : Proc;
      Extra . q:Port |- "extra" q : Proc;
    }
  }
  Theory More() { Built() Rewrites { Stay : (Out x) ~> (Out x); } }
  Theory Exported() { Built() Exports { Name; } }
  Theory Changed() { Built() Rewrites { Stay : (Out x) ~> (Zero); } }
  Theory Uses(c: formal.Streams) { c Rewrites { Emit : (Out x) ~> (Zero); } }
  Theory Acts(c: formal.Behavior) { c }
  Theory Reads(c: formal.Text) { c }
  Theory Publishes(c: formal.Published) { c }
  Theory RequiresLaw(c: formal.Laws) { c }
  Theory Mentions(c: formal.Unknown) { c }
  theory Uses(Built())
}

def formals : ModuleData :=
  { FormalModules.module with imports := [⟨"Bases.module","parent"⟩] }

def client : ModuleData :=
  { Client.module with imports := [⟨"FormalModules.module","formal"⟩] }

def library := [("FormalModules.module",formals),("Bases.module",Bases.module)]

def files (library : List (String × ModuleData)) (main : ModuleData) : Files Document :=
  ⟨library.map (fun x => (x.1,⟨x.2,[]⟩)),⟨main,[]⟩⟩

def view (v : Value) := v.entries.map fun e => (e.origin.name,e.origin.inst)

def generic (stamp : Nat) : Except Error (List (String × Nat) × Nat) := do
  let ts ← theoriesOf library (library.length+1) client .staticInclusion
  let c ← lookupTheory {theories := ts} ["formal","Streams"]
  let (v,next) ← c.generic.run stamp
  return (view v,next)

def selected (policy : ApplicationPolicy) :=
  (Entry.choose (files library client) policy).map fun e =>
    (e.value.instanceOf,view e.value,e.language.rewrites.map (·.name))

def apply (label actual : String) (policy : ApplicationPolicy) :=
  applyTheory library client [label] [.apply [actual] []] policy

def refused (label actual : String) (policy : ApplicationPolicy) : Bool :=
  match apply label actual policy with
  | .error (.notInstance ..) => true
  | _ => false

def collision : Bool := Id.run do
  let .ok ts := theoriesOf library (library.length+1) client .staticInclusion | return false
  let .ok formal := lookupTheory {theories := ts} ["formal","Channels"] | return false
  let .ok (_,actual) := applyTheory library client ["Built"] [] | return false
  let .error (.collision _) := formal.run [actual] 1 | return false
  return true

def signatureOnly (label : String) : Bool := Id.run do
  let .ok ts := theoriesOf library (library.length+1) client .staticInclusion | return false
  let .ok formal := lookupTheory {theories := ts} ["formal",label] | return false
  let .ok required := formal.generic.run' 0 | return false
  let .ok (_,actual) := applyTheory library client ["Built"] [] | return false
  return StaticInterface.check (represent label required) (represent "Built" actual)

theorem private_origins :
    (generic 7).toOption = some
      ([("Name",7),("A",7),("Out",8),("Tag",9),("T",9),("At",10)],11) ∧ collision := by
  decide +kernel

theorem actual_origins :
    let actual := some (["Client.Uses","Client.Built"],
      [("Name",0),("Tag",0),("Port",0),("A",0),("Out",0),("T",0),("At",0),
        ("Zero",0),("Extra",0),("Emit",1)],["Emit"])
    selected .staticInclusion = actual ∧ selected .positiveInclusion = actual ∧
      selected .nominal = none := by
  decide +kernel

theorem metadata :
    ["Text","Published","Unknown"].all signatureOnly ∧
    ["Reads","Publishes","RequiresLaw","Mentions"].all (fun req =>
      refused req "Built" .staticInclusion && refused req "Built" .positiveInclusion) ∧
    (apply "Publishes" "Exported" .staticInclusion).toOption.isSome := by
  decide +kernel

theorem operational :
    (apply "Acts" "More" .positiveInclusion).toOption.isSome ∧
      refused "Acts" "More" .staticInclusion ∧ refused "Acts" "Built" .positiveInclusion ∧
      refused "Acts" "Changed" .positiveInclusion := by
  decide +kernel

/-- Exercise the two independently parsed source modules through the
same selector used by the compiler. -/
def check (source bad : ModuleData) : Except String Unit := do
  for policy in [ApplicationPolicy.staticInclusion,.positiveInclusion] do
    let some e := Entry.choose (files [] source) policy
      | throw "the generic instance failed"
    unless e.value.instanceOf ==
        ["GenericInstance.Processes","GenericInstance.Built","GenericInstance.Names"] &&
        view e.value == [("Name",0),("A",0),("Out",1),("Zero",1),("Emit",2)] &&
        e.language.rewrites.map (·.name) == ["Emit"] do
      throw "the generic check changed the actual presentation or its origins"
    let .error (.notInstance _ "n" "NotInstance.Names") := withEntry [] bad
        (fun _ _ => .ok ()) policy | throw "the wrong source argument passed"
  if (Entry.choose (files [] source) .nominal).isSome then
    throw "the independent argument was given a nominal brand"

#print axioms private_origins
#print axioms actual_origins
#print axioms metadata
#print axioms operational

end Mettapedia.Validation.GSLT.GenericApplications
