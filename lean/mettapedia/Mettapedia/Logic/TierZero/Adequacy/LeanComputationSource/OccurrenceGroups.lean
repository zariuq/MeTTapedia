module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OccurrenceDeclarations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedOccurrences
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicQuestions

/-!
# Public dependencies inside an inductive group

The local presentation of every recursive call uses a bound family
variable. Its indices and field domains use only the public addresses
of the previous library. The source binder order and the actual
local typing comparisons determine this without a check of any
generated definition.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (T)
open Files (Names)
open Mettapedia.OSLF.Binding (Var)
open UnseenValues (expr)
open FamilyControls (Directory)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open Lean4Lean (VLevel)
open FormationSpine (Header wrap)
open Elimination (block)
open Determined (Telescope)
open ScopedConstructors (Owners readFields liftOwners)
open FamilyReading (Layout atMembers Sites Outside Scoped Row)
open _root_.Lean (Name DefinitionSafety)

namespace PrintedNames

noncomputable section

variable {N : Type} {d : Directory N} {past : List N} {t : Theory} {s : DefinitionSafety}
    {U k j : Nat} {Γ xs is : List Expr} {P : Name → Prop}
    {Ω Δ : List (Ty H Empty)} {env src : Scope (Names N) Ω}
    {h : Header (Names N) Ω Δ} {tys : List InductiveType}
    {decl : InductDecl} {a : Features} {fs : List Spec.Field} {us : List VLevel}
    {ns : Owners Ω} {x : Var Ω expr} {ts : Telescope (Names N) Ω}

theorem Represents.subset {w : T (Names N) Ω expr} {e : Expr} (root : Represents d env)
    (word : env.write e = some w) (within : Within d past e) : used w ⊆ past := by
  rw [written root word]
  exact within

/-- Simple directories have one label for each name at every arity.
A generated directory needs the right label only at typed arities. -/
inductive SupportedContext (past : List N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (Γ : List Expr) : Prop
  | printed {d : Directory N} : Represents d env → Signature d past t s →
      Context d past (Γ.map LocalDecl.cdecl) → SupportedContext past t U s env Γ
  | generated {P : Name → Prop} : Supported past t U s env → TypeGeneration.Generation t s →
      ReadbackTerms.Entered .introduced U P t s (Γ.map LocalDecl.cdecl) → SupportedContext past t U s env Γ

theorem SupportedContext.level (ready : SupportedContext past t U s env Γ) (l : VLevel) :
    used (env.universeAt l) = [] := by
  cases ready with
  | printed root | generated root => exact root.level _

theorem SupportedContext.term {w : T (Names N) Ω expr} {e A : Expr}
    (ready : SupportedContext past t U s env Γ)
    (typed : familyJ t s U Γ e e A) (word : env.write e = some w) : used w ⊆ past := by
  cases ready with
  | printed root sig ctx => exact root.subset word (sig.terms typed ctx).1
  | generated root ok ctx => exact root.typed ok ctx typed word

theorem SupportedContext.bind {e : Expr} {l : VLevel} (ready : SupportedContext past t U s env Γ)
    (typed : familyJ t s U Γ e e (.sort l)) : SupportedContext past t U s env.push (e :: Γ) := by
  cases ready with
  | printed root sig ctx => exact .printed root.bind sig (ctx.cdecl (sig.terms typed ctx).1)
  | generated root ok ctx => exact .generated root.bind ok (.formed ctx typed)

theorem header (shape : Layout U P env h xs tys) (ctx : SupportedContext past t U s env Γ)
    (typed : (familyJ t s).TelWF U Γ xs) :
    SupportedContext past t U s (atMembers h env) (xs.reverse ++ Γ) ∧
      ∀ tail : T (Names N) Δ block, used tail ⊆ past → used (wrap h tail) ⊆ past := by
  induction shape generalizing Γ with
  | stop => exact ⟨ctx,fun _ subset => subset⟩
  | parameter read _ ih | former _ read _ ih =>
    obtain ⟨⟨_,head⟩,rest⟩ := typed
    obtain ⟨later,finish⟩ := ih (Γ := _ :: Γ) (ctx.bind head) rest
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨later,fun tail subset => List.append_subset.mpr ⟨ctx.term head read.word,
      List.append_subset.mpr ⟨finish tail subset,List.nil_subset _⟩⟩⟩

theorem row (given : Row t U s decl a j is k Γ fs us)
    (ctx : SupportedContext past t U s env Γ) (sites : Sites decl.ntypes k src env ns)
    (address : ns[j]? = some x) (inputs : ∀ f ∈ fs, Outside U P f) (indices : ∀ z ∈ is, Scoped U P z)
    (printed : readFields is src ns fs = some ts) : used (ts.expression x) ⊆ past := by
  induction given generalizing Ω with
  | result last =>
    rw [readFields,Option.map_eq_some_iff] at printed
    obtain ⟨_,args,rfl⟩ := printed
    have read := sites.call address indices (ScopedConstructors.aligned args)
    exact ctx.term last read.word
  | field _ typed _ _ ih =>
    rw [readFields] at printed
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at printed
    obtain ⟨w,here,tail,rest,eq⟩ := printed
    cases eq
    have read := sites.field (inputs _ List.mem_cons_self) here
    have next : (liftOwners ns)[j]? = some (.succ x) := by
      rw [liftOwners,List.getElem?_map,address]; rfl
    have more := ih (ctx.bind typed) sites.push next (fun _ m => inputs _ (.tail _ m)) rest
    refine List.append_subset.mpr ⟨?_,List.append_subset.mpr ⟨more,List.nil_subset _⟩⟩
    exact ctx.term typed read.word

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
