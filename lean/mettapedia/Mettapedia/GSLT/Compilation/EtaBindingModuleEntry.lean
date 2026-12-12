module

public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingModuleRows

/-! # An opt-in module entry for compatible raw binder addresses

The ordinary public module entry has first priority. A binding-address
failure can be recovered only at the same selected module value, with its
actual inferred relation program and a checked output for every rewrite and
equation. Unresolved modules keep the original diagnostic.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EtaBindingModuleEntry
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.ModuleSource
open LanguageDef.ModuleSource.EtaModuleRead (preEta ordered_origins Installed)

def addressDiagnostic : Error → Bool
  | .binding (.notAdmitted _) | .binding (.misdeclared _) => true
  | _ => false

structure ValueResult (key : String) (v : Value) where
  total : LanguageDef.LogicExtension.layer.Total
  evidence : ∃ typed : LanguageDef.LogicExtension.layer.Total,
    BinderArity.first? (flattenRaw key v) = none ∧ inferSorts (represent key v) = .ok typed ∧
    Installed (preEta key v) typed.1 typed.2.1.relationDeclarations total.1 ∧ total.2.1 = typed.2.1

def onOk {E A B : Type} (source : Except E A) (useValue : ∀ a, source = .ok a → Option B) : Option B :=
  match source with | .error _ => none | .ok a => useValue a rfl

private theorem onOk_success {E A B : Type} {source : Except E A} {a : A} (eq : source = .ok a)
    (useValue : ∀ a, source = .ok a → Option B) : onOk source useValue = useValue a eq := by
  subst source
  rfl

def recoveredValue? (key : String) (v : Value) : Option (ValueResult key v) :=
  if arity : BinderArity.first? (flattenRaw key v) = none then
    onOk (inferSorts (represent key v)) fun input hs =>
      let program := input.2.1
      onOk (EtaModuleRead.install (preEta key v) input.1 program.relationDeclarations (ordered_origins hs)) fun out hi =>
        let evidence := EtaModuleRead.installed (ordered_origins hs) hi
        some ⟨⟨out,program,(evidence.admissible program).trans input.2.2⟩,input,arity,hs,evidence,rfl⟩
  else none

private theorem total_eq {x y : LanguageDef.LogicExtension.layer.Total} (lang : x.1 = y.1) (p : x.2.1 = y.2.1) : x = y := by
  obtain ⟨lx,px⟩ := x
  obtain ⟨ly,py⟩ := y
  obtain rfl : lx = ly := lang
  have e : px = py := Subtype.ext p
  cases e; rfl

private theorem value_eq {k : String} {v : Value} {x y : ValueResult k v} (h : x.total = y.total) : x = y := by
  cases x; cases y; cases h; rfl

def selected (lib : ModuleProgram.Library) (src : Module) (policy : ApplicationPolicy) :=
  withEntry lib src (fun key value => .ok (key,value)) policy

def recovered? (lib : ModuleProgram.Library) (src : Module) (policy : ApplicationPolicy) :
    Option ModuleProgram.Entry := do
  let (key,v) ← (selected lib src policy).toOption
  let result ← recoveredValue? key v
  return ⟨result.total,v.operations,v.lexical.map LexicalEntry.row⟩

/-- Select and check one authored module using the ordinary application
policy. The returned entry works with the existing downstream compilers. -/
def read (lib : ModuleProgram.Library) (src : Module) (policy : ApplicationPolicy := .nominal) :
    Except Error ModuleProgram.Entry :=
  match ModuleProgram.read lib src policy with
  | .ok e => .ok e
  | .error why => if addressDiagnostic why then (recovered? lib src policy).elim (.error why) Except.ok else .error why

theorem existing {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy} {e : ModuleProgram.Entry}
    (accepted : ModuleProgram.read lib src policy = .ok e) : read lib src policy = .ok e := by simp [read,accepted]

theorem original_error {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy} {why : Error}
    (failed : ModuleProgram.read lib src policy = .error why) (other : addressDiagnostic why = false) :
    read lib src policy = .error why := by simp [read,failed,other]

theorem errors_exact {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy} {why : Error}
    (rejected : read lib src policy = .error why) : ModuleProgram.read lib src policy = .error why := by
  cases h : ModuleProgram.read lib src policy with
  | ok e => simp [read,h] at rejected
  | error old =>
    cases filter_ : addressDiagnostic old <;> cases candidate : recovered? lib src policy <;>
      simp [read,h,filter_,candidate] at rejected <;> exact congrArg Except.error rejected

/-- Evidence for one newly admitted module. Its operation and lexical
metadata come from the selected value, while its relation program comes
from public sort inference on that value’s represented syntax. -/
structure Recovery (lib : ModuleProgram.Library) (src : Module) (policy : ApplicationPolicy) (e : ModuleProgram.Entry) where
  key : String
  value : Value
  typed : LanguageDef.LogicExtension.layer.Total
  selection : withEntry lib src (fun k v => .ok (k,v)) policy = .ok (key,value)
  arity : BinderArity.first? (flattenRaw key value) = none
  inference : inferSorts (represent key value) = .ok typed
  rows : Installed (preEta key value) typed.1 typed.2.1.relationDeclarations e.language
  implementation : e.total.2.1 = typed.2.1
  operations : e.operations = value.operations
  lexical : e.lexical = value.lexical.map LexicalEntry.row

private theorem certificate {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy} {e : ModuleProgram.Entry}
    (recovered : recovered? lib src policy = some e) : Nonempty (Recovery lib src policy e) := by
  unfold recovered? at recovered
  cases choose : selected lib src policy with
  | error err => simp [choose,Except.toOption] at recovered
  | ok kv =>
    obtain ⟨key,v⟩ := kv
    cases value : recoveredValue? key v with
    | none => simp [choose,Except.toOption,value] at recovered
    | some result =>
      obtain rfl : e = ⟨result.total,v.operations,v.lexical.map LexicalEntry.row⟩ := by
        simpa [choose,Except.toOption,value,eq_comm] using recovered
      obtain ⟨typed,arity,inferred,proof,relations⟩ := result.evidence
      exact ⟨⟨key,v,typed,choose,arity,inferred,proof,relations,rfl,rfl⟩⟩

theorem recovered_entry {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy}
    {why : Error} {e : ModuleProgram.Entry}
    (failed : ModuleProgram.read lib src policy = .error why) (built : read lib src policy = .ok e) :
    addressDiagnostic why = true ∧ Nonempty (Recovery lib src policy e) := by
  cases kind : addressDiagnostic why <;> cases candidate : recovered? lib src policy <;>
    simp [read,failed,kind,candidate] at built
  obtain rfl := built
  exact ⟨rfl,certificate candidate⟩

/-- The selected source, its actual inferred types, and the per-row evidence
are sufficient as well as necessary for a newly admitted complete entry. -/
theorem recovery_iff {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy}
    {why : Error} {e : ModuleProgram.Entry} (failed : ModuleProgram.read lib src policy = .error why) :
    read lib src policy = .ok e ↔ addressDiagnostic why = true ∧ Nonempty (Recovery lib src policy e) := by
  refine ⟨recovered_entry failed,?_⟩
  rintro ⟨eligible,⟨h⟩⟩
  let v : ValueResult h.key h.value := ⟨e.total,h.typed,h.arity,h.inference,h.rows,h.implementation⟩
  have candidate : recoveredValue? h.key h.value = some v := by
    have built := h.rows.builds
    rw [recoveredValue?,dite_eq_left h.arity,onOk_success h.inference]
    dsimp only
    rw [onOk_success built]
    apply congrArg some
    apply value_eq
    exact total_eq rfl h.implementation.symm
  have picked : selected lib src policy = .ok (h.key,h.value) := h.selection
  have ready : recovered? lib src policy = some e := by
    simp only [recovered?,picked,Except.toOption,candidate,bind,Option.bind,pure]
    cases e with
    | mk total ops lex =>
      have op := h.operations
      have lx := h.lexical
      change some (ModuleProgram.Entry.mk total h.value.operations (h.value.lexical.map LexicalEntry.row)) = _
      rw [←op,←lx]
  simp [read,failed,eligible,ready]

#print axioms recovery_iff
#print axioms existing
#print axioms errors_exact
#print axioms recovered_entry
end Mettapedia.GSLT.Compilation.EtaBindingModuleEntry
