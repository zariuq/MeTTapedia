module

public import Mettapedia.GSLT.Compilation.IndexedDataFormation
public import Mettapedia.GSLT.LanguageDef.DependentSignatures
public import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecSource

/-! # Reading the Nat/Vec formation program from an indexed module

The selected, rule-free module supplies the names for the six roles. Its
two family declarations and four constructor telescopes must have exactly
the displayed dependencies, including the payload parameter on both vector
constructors. Both comparison and lexical scope are checked before code
is returned. Constructor labels and local field names may be renamed.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedDataFormation

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions
open InductiveSyntax (Term Family Binder)

/-- Fixed machine tags are internal. Inputs use these six labels of their
own module, plus its universe spelling `Type`. -/
structure Labels where
  natName : String
  zeroName : String
  succName : String
  vecName : String
  nilName : String
  consName : String
  deriving DecidableEq, Repr

def Labels.names (l : Labels) := ["Type",l.natName,l.zeroName,l.succName,l.vecName,l.nilName,l.consName]

/-- Indexing by position in this catalog is the source-to-row encoding.
Applications retain their argument order and can be partially applied;
the emitted rules decide whether that expression has the proposed type. -/
def Labels.read (l : Labels) : Term → Option Expr
  | .name s => (l.names.idxOf? s).map Expr.sym
  | .app f x => return .app (← l.read f) (← l.read x)
  | _ => none

structure Program where
  labels : Labels
  schemas : List Executable.Schema

def apps (s : String) (xs : List Term) : Term := xs.foldl Term.app (.name s)

/-- These are the six telescope profiles whose formation and introduction
rules the machine implements. Parameters precede local fields as they do
in `DependentSignatures.declarations`. -/
def profiles (l : Labels) (prior parameter index length element tail : String) : List DependentSignatures.Declaration :=
  let ty := Term.name "Type"
  let n := Term.name l.natName
  let a := Term.name parameter
  let param : Binder := ⟨parameter,ty⟩
  let family := fun k => apps l.vecName [a,k]
  [⟨l.natName,[],ty⟩,⟨l.zeroName,[],n⟩,⟨l.succName,[⟨prior,n⟩],n⟩,
   ⟨l.vecName,[param,⟨index,n⟩],ty⟩,
   ⟨l.nilName,[param],family (.name l.zeroName)⟩,
   ⟨l.consName,[param,⟨length,n⟩,⟨element,a⟩,⟨tail,family (.name length)⟩],
        family (apps l.succName [.name length])⟩]

/-- The actual lexical names used by the source telescopes. -/
structure TelescopeNames where
  labels : Labels
  predecessor : String
  parameter : String
  index : String
  length : String
  element : String
  tail : String

def TelescopeNames.profiles (s : TelescopeNames) :=
  IndexedDataFormation.profiles s.labels s.predecessor s.parameter s.index s.length s.element s.tail

def TelescopeNames.scopeNames (s : TelescopeNames) : IndexedNatVecSource.Names :=
  ⟨s.labels.natName,s.labels.zeroName,s.labels.succName,s.labels.vecName,s.parameter⟩

/-- The declarations identify the roles by position in the canonical
Nat-then-Vec presentation. No file or module name enters admission. -/
def telescopeNames (n v : Family) : Option TelescopeNames := do
  let [z,s] := n.constructors | none
  let [emptyV,consV] := v.constructors | none
  let [prior] := s.fields | none
  let [param] := v.parameters | none
  let [index] := v.indices | none
  let [length,elem,tail] := consV.fields | none
  return ⟨⟨n.name,z.name,s.name,v.name,emptyV.name,consV.name⟩,
    prior.name,param.name,index.name,length.name,elem.name,tail.name⟩

def roles (source : ModuleSource.Module) (n v : Family) : Option Labels := do
  let slots ← telescopeNames n v
  if slots.labels.names.Nodup && IndexedNatVecSource.check slots.scopeNames source &&
      (DependentSignatures.declarations n ++ DependentSignatures.declarations v == slots.profiles) then
    some slots.labels else none

/-- Every returned role assignment accounts for the complete actual
family and constructor declarations and passes the existing scoped
indexed admission check. -/
theorem roles_iff (source : ModuleSource.Module) (n v : Family) (labels : Labels) :
    roles source n v = some labels ↔ ∃ slots, telescopeNames n v = some slots ∧ slots.labels = labels ∧
      slots.labels.names.Nodup ∧ IndexedNatVecSource.check slots.scopeNames source = true ∧
      DependentSignatures.declarations n ++ DependentSignatures.declarations v = slots.profiles := by
  cases hs : telescopeNames n v with
  | none => simp [roles,hs]
  | some slots =>
    simp [roles,hs]
    grind

def install (source : ModuleSource.Module) : Option Program := do
  let (n,v) ← IndexedNatVecSource.select source
  return ⟨← roles source n v,program⟩

theorem install_iff (source : ModuleSource.Module) (p : Program) :
    install source = some p ↔ ∃ n v l, IndexedNatVecSource.select source = some (n,v) ∧
      roles source n v = some l ∧ p = ⟨l,program⟩ := by
  cases h : IndexedNatVecSource.select source with
  | none => simp [install,h]
  | some nv =>
    obtain ⟨n,v⟩ := nv
    cases hs : roles source n v with
    | none => simp [install,h,hs]
    | some l => simp [install,h,hs,eq_comm]

/-- Unknown symbols and syntax outside the constructor fragment have no
reading. A well-spelled invalid index or field receives `some false`. -/
def Program.answer? (p : Program) (term type : Term) : Option Bool := do
  let t ← p.labels.read term
  let ty ← p.labels.read type
  return runWith p.schemas (budget t) (pending t ty done)

theorem answer_iff {p : Program} {source : ModuleSource.Module} (h : install source = some p)
    (term type : Term) : p.answer? term type = some true ↔
    ∃ t ty, p.labels.read term = some t ∧ p.labels.read type = some ty ∧ Forms t ty := by
  obtain ⟨n,v,l,_,_,rfl⟩ := (install_iff _ _).mp h
  cases ht : l.read term with
  | none => simp [Program.answer?,ht]
  | some t =>
    cases hty : l.read type with
    | none => simp [Program.answer?,ht,hty]
    | some ty => simpa [Program.answer?,ht,hty,check,run] using check_iff t ty

end Mettapedia.GSLT.Compilation.IndexedDataFormation
