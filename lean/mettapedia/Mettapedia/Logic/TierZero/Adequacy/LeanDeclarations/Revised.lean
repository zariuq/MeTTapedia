module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Source
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionReplay

/-!
# Declaration premises in the permission-sensitive theory

The input is a reconstructed event. The theory interpreting its premises
is fixed before any change takes place. For a family, hypotheses for
constructors, recursor types and computation equations see progressively
larger signatures. None sees the proposed equations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised

open Mettapedia.Languages.Lean.Spec
open Revision Revision.Theory Revision.Layout
open Revision.Core (Event)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

def Classified (t : Theory) (U : Nat) (s : DefinitionSafety) (A : Expr) :=
  ∃ u, Revision.Derives t U s [] A A (.sort u)

/-- The four ordinary kinds have different obligations. In particular
a proof must inhabit the very proposition shown to have level zero.
A constructor record supplied on its own has no introduction here. -/
def ordinary (p : AxiomPolicy) (t : Theory) (ci : ConstInfo) : String → Prop
  | "namesFree" => t.env.lookup ci.name = none
  | "unreserved" => isQuotFamily ci.name = false
  | "typeLevels" => ci.type.LevelWF ci.uvars
  | k => match ci with
    | .axiomInfo n U A risk => match k with
      | "axiomPolicy" => axiomAllowed p n risk
      | "canonical" => p.allowedAxioms.isSome = true → canonical t.revision t.env n U A
      | "typeFormed" => Classified t U (if risk then .unsafe else .safe) A
      | _ => False
    | .defnInfo _ U A v s => match k with
      | "definitionPolicy" => s ≠ .unsafe ∧ (s = .partial → p.allowPartial = true)
      | "valueLevels" => v.LevelWF U
      | "typeFormed" => Classified t U .safe A
      | "valueTyped" => Revision.Derives t U .safe [] v v A
      | _ => False
    | .thmInfo _ U A v => match k with
      | "proofLevels" => v.LevelWF U
      | "proposition" => ∃ u : VLevel, Revision.Derives t U .safe [] A A (.sort u) ∧ u ≈ VLevel.zero
      | "valueTyped" => Revision.Derives t U .safe [] v v A
      | _ => False
    | .opaqueInfo _ U A v risk => match k with
      | "opaquePolicy" => risk = true → p.allowUnsafe = true
      | "opaqueScope" => A.LevelWF U ∧ v.LevelWF U
      | "typeFormed" => Classified t U .safe A
      | "valueTyped" => Revision.Derives t U .safe [] v v A
      | _ => False
    | _ => False

def recursion (p : AxiomPolicy) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (ds : List MutualDef) : String → Prop
  | "recursionPolicy" => s ≠ .safe ∧ (s = .unsafe → p.allowUnsafe = true) ∧
      (s = .partial → p.allowPartial = true)
  | "nonempty" => ds ≠ []
  | "namesFree" => ∀ ci ∈ mutualInfos U s ds, t.env.lookup ci.name = none
  | "unreserved" => ∀ ci ∈ mutualInfos U s ds, isQuotFamily ci.name = false
  | "distinct" => ((mutualInfos U s ds).map ConstInfo.name).Nodup
  | "memberScope" => ∀ d ∈ ds, d.type.LevelWF U ∧ d.value.LevelWF U ∧
      d.value.ClosedN 0 ∧ t.permitted d.value
  | "domains" => ∀ d ∈ ds, Revision.Derives t U s [] d.type d.type (.sort d.level)
  | "bodiesUnderHeaders" => ∀ d ∈ ds,
      Revision.Marked.Body (t.append (mutualInfos U s ds)) U s [] d.value d.type
  | _ => False

def family (p : AxiomPolicy) (t : Theory) (r : Request) : String → Prop
  | "familyPolicy" => r.isUnsafe = true → p.allowUnsafe = true
  | "namesFree" => ∀ ci ∈ r.records, t.env.lookup ci.name = none
  | "unreserved" => ∀ ci ∈ r.records, isQuotFamily ci.name = false
  | "distinct" => (r.records.map ConstInfo.name).Nodup
  | "layout" => r.Matches .v438
  | "inherited" => r.Inherited t.index
  | "indexed" => r.known (r.extend t.index)
  | "formation" => Formation .v438 (familyJ t r.safety) (Available t r.safety)
      (familyJ (t.append (Block.typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe ∧
      Block.LaidOut (Available t r.safety) r.d
  | "recursorsBeforeUse" => ∀ ci ∈ r.recs, ci.type.LevelWF ci.uvars ∧
      Classified (t.append r.base) ci.uvars r.safety ci.type
  | "lawsBeforeUse" => ∀ df ∈ r.computations, RuleTyped (signature t r) df
  | _ => False

def premise (p : AxiomPolicy) (t : Theory) (k : String) : Event → Prop
  | .constant ci => ordinary p t ci k
  | .simultaneous U s ds => recursion p t U s ds k
  | .family r => family p t r k
  | .quotient => match k with
    | "quotientRequest" => t.revision = .v438
    | "uninitialized" => t.env.quotInit = false
    | "equalityInstalled" => EqInstalled t.env
    | "namesFree" => ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none
    | "quotientLaw" => RuleTyped (quotientSignature t) quotEqn
    | _ => False

def Admits (p : AxiomPolicy) (t : Theory) (d : Event) := Answers (premise p t) d

variable {p : AxiomPolicy} {t u : Theory} {ci : ConstInfo} {U : Nat} {s : DefinitionSafety}
  {ds : List MutualDef} {r : Request}

theorem simultaneous_iff :
    Admits p t (.simultaneous U s ds) ↔ Mutual p t U s ds := by
  simp [Admits,answers_iff,alternatives,premise,recursion]
  constructor
  · rintro ⟨⟨a,b,c⟩,d,e,f,g,h,i,j⟩
    exact ⟨d,a,b,c,f,e,g,h,i,j⟩
  · rintro ⟨d,a,b,c,f,e,g,h,i,j⟩
    exact ⟨⟨a,b,c⟩,d,e,f,g,h,i,j⟩

theorem family_iff :
    Admits p t (.family r) ↔ Family p t r ∧
      ∀ df ∈ r.computations, RuleTyped (signature t r) df := by
  simp [Admits,answers_iff,alternatives,premise,family]
  constructor
  · rintro ⟨risk,free,names,nd,layout,inheritance,known,⟨formation,laid⟩,recs,laws⟩
    exact ⟨⟨layout,inheritance,known,risk,free,nd,names,formation,laid,recs⟩,laws⟩
  · rintro ⟨⟨layout,inheritance,known,risk,free,nd,names,formation,laid,recs⟩,laws⟩
    exact ⟨risk,free,names,nd,layout,inheritance,known,⟨formation,laid⟩,recs,laws⟩

theorem quotient_iff :
    Admits p t .quotient ↔ t.revision.Ready t.env ∧
      LawChecked (quotientSignature t) .quotient quotEqn := by
  simp [Admits,answers_iff,alternatives,premise]
  constructor
  · rintro ⟨rev,init,eq,free,typed⟩
    have ready : t.revision.Ready t.env := ⟨init,eq,free⟩
    exact ⟨ready,typed,rev,ready.installed,rfl⟩
  · rintro ⟨⟨init,eq,free⟩,typed,enabled⟩
    exact ⟨enabled.1,init,eq,free,typed⟩

theorem constant_iff :
    Admits p t (.constant ci) ↔ t.env.lookup ci.name = none ∧
      isQuotFamily ci.name = false ∧ Single p t ci := by
  constructor
  · cases ci <;> simp [Admits,answers_iff,alternatives,premise,ordinary]
    · rintro pol free reserved std lev ⟨u,ty⟩
      exact ⟨free,reserved,.assumption pol std lev ty⟩
    · rintro safe pol free reserved lev vals ⟨u,ty⟩ body
      exact ⟨free,reserved,.definition safe pol lev vals ty body⟩
    · rintro vals free reserved lev u ty prop body
      exact ⟨free,reserved,.proof lev vals ty prop body⟩
    · rintro pol free reserved lev vals ⟨u,ty⟩ body
      exact ⟨free,reserved,.opaqueValue pol lev vals ty body⟩
  · rintro ⟨free,names,h⟩
    cases h with
    | assumption pol std lev ty =>
      simp [Admits,answers_iff,alternatives,premise,ordinary]
      exact ⟨pol,free,names,std,lev,_,ty⟩
    | definition safe pol lev vals ty body =>
      simp [Admits,answers_iff,alternatives,premise,ordinary]
      exact ⟨⟨safe,pol⟩,free,names,lev,vals,⟨_,ty⟩,body⟩
    | proof lev vals ty prop body =>
      simp [Admits,answers_iff,alternatives,premise,ordinary]
      exact ⟨vals,free,names,lev,⟨_,ty,prop⟩,body⟩
    | opaqueValue pol lev vals ty body =>
      simp [Admits,answers_iff,alternatives,premise,ordinary]
      exact ⟨pol,free,names,⟨lev,vals⟩,⟨_,ty⟩,body⟩

/-- Agreement at the level of extensions. No equation or record is
supplied separately from the input interpreted by the page. -/
theorem step_iff : Revision.Step p t u ↔ ∃ e : Event, Admits p t e ∧ u = e.commit t := by
  constructor
  · intro step
    cases step with
    | single free names ok => exact ⟨_,constant_iff.mpr ⟨free,names,ok⟩,rfl⟩
    | mutualDefs ok => exact ⟨_,simultaneous_iff.mpr ok,rfl⟩
    | quotient ready checked => exact ⟨_,quotient_iff.mpr ⟨ready,checked⟩,rfl⟩
    | inductiveBlock ok laws => exact ⟨_,family_iff.mpr ⟨ok,laws⟩,rfl⟩
  · rintro ⟨e,h,rfl⟩
    cases e with
    | constant ci =>
      obtain ⟨free,names,ok⟩ := constant_iff.mp h
      exact .single free names ok
    | simultaneous => exact .mutualDefs (simultaneous_iff.mp h)
    | quotient => exact .quotient (quotient_iff.mp h).1 (quotient_iff.mp h).2
    | family => exact .inductiveBlock (family_iff.mp h).1 (family_iff.mp h).2

/-- A successful reference check supplies the premises of the very event
requested. Equality of the resulting environments would be too weak. -/
theorem of_check {e : Event} {eqL : List Equation} {fuel : Nat} {catalog : List Request}
    (prior : Valid t) (laws : ∀ df ∈ eqL, t.equations df)
    (yes : e.check p t eqL fuel catalog) : Admits p t e := by
  cases e with
  | constant ci =>
    simp only [Event.check,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at yes
    exact constant_iff.mpr ⟨yes.1.1,(Check.isQuotFamily_eq _).trans yes.1.2,
      Revision.Core.ordinary_sound laws yes.2⟩
  | simultaneous => exact simultaneous_iff.mpr (Revision.Core.simultaneous_sound laws yes)
  | quotient =>
    rw [Event.check,Bool.and_eq_true,Revision.Core.ready_iff,Revision.Core.quotientData_eq] at yes
    exact quotient_iff.mpr ⟨yes.1,Revision.Core.targets_sound (eqL := [])
      (fun _ m => nomatch m) yes.2,prior.revision,yes.1.installed,rfl⟩
  | family r =>
    simp only [Event.check,Revision.Core.checkBlock,Bool.and_eq_true,List.all_eq_true,
      Revision.Core.insert_eq] at yes
    have formed := Revision.Core.family_sound laws yes.1
    exact family_iff.mpr ⟨formed,fun df mem =>
      Revision.Core.targets_sound (fun df m => (formed.grows prior).laws (laws df m)) (yes.2 df mem)⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised
