module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedSearch

/-!
# Replay of a revised history in the common term fragment

The profile determines the quotient and its axiom statement. An
inductive request contains its feature choices and its entire record
vector. The checker carries forward exactly the equations that have
been checked. Its positive result gives a typed history. Failure can
also mean incomplete search or a term needing an extended rule.

A record of an arbitrary kind cannot be inserted as an ordinary
constant. A single unsafe definition uses the mutual constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Core

open Theory Layout Check
open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

variable {p : AxiomPolicy} {t : Theory} {eqL : List Equation} {fuel U : Nat}
    {ci : ConstInfo} {defs : List MutualDef} {s : DefinitionSafety} {r : Request}

def canonicalB (v : Revision) (E : Env) (n : Name) (U : Nat) (type : Expr) :=
  if nameEqB n quotSoundName then v.checkSound E U type else stdCanonicalB E n U type

theorem canonicalB_iff (v : Revision) (E : Env) (n : Name) (U : Nat) (type : Expr) :
    canonicalB v E n U type = true ↔ canonical v E n U type := by
  by_cases same : n = quotSoundName <;>
    simp [canonicalB,canonical,nameEqB_iff,same,checkSound_iff,stdCanonicalB_iff]

def ordinary (p : AxiomPolicy) (t : Theory) (eqL : List Equation) (fuel : Nat) :
    ConstInfo → Bool
  | .axiomInfo n U A risk =>
    axiomAllowedB p n risk &&
    (p.allowedAxioms.isNone || canonicalB t.revision t.env n U A) &&
    levelWFB U A &&
    (sortChecked false t.guard t.visible eqL [] U (if risk then .unsafe else .safe)
      fuel A).isSome
  | .defnInfo _ U A value s =>
    safetyAllowedB p s && decide (s ≠ .unsafe) && levelWFB U A && levelWFB U value &&
    (sortChecked false t.guard t.visible eqL [] U .safe fuel A).isSome &&
    check false t.guard t.visible eqL [] U .safe fuel [] value value A
  | .thmInfo _ U A value =>
    levelWFB U A && levelWFB U value &&
    (sortChecked false t.guard t.visible eqL [] U .safe fuel A).any (fun u => decide (u ≈ VLevel.zero)) &&
    check false t.guard t.visible eqL [] U .safe fuel [] value value A
  | .opaqueInfo _ U A value risk =>
    (!risk || p.allowUnsafe) && levelWFB U A && levelWFB U value &&
    (sortChecked false t.guard t.visible eqL [] U .safe fuel A).isSome &&
    check false t.guard t.visible eqL [] U .safe fuel [] value value A
  | _ => false

private theorem type_sound {A : Expr} {u : VLevel} (laws : ∀ df ∈ eqL, t.equations df)
    (yes : sortChecked false t.guard t.visible eqL [] U s fuel A = some u) :
    Derives t U s [] A A (.sort u) :=
  lift (sortChecked_sound (arithL := []) laws (fun _ m => nomatch m) yes)

theorem ordinary_sound (laws : ∀ df ∈ eqL, t.equations df)
    (yes : ordinary p t eqL fuel ci) : Single p t ci := by
  cases ci <;> try contradiction
  case axiomInfo =>
    simp only [ordinary,Bool.and_eq_true,Bool.or_eq_true,canonicalB_iff,Option.isSome_iff_exists] at yes
    obtain ⟨⟨⟨allowed,statement⟩,scope⟩,u,ty⟩ := yes
    refine .assumption (axiomAllowed_of_B allowed) ?_ (levelWF_of_B scope) (type_sound laws ty)
    intro required
    exact statement.resolve_left (by intro h; rw [Option.isNone_iff_eq_none.mp h] at required; cases required)
  case defnInfo =>
    simp only [ordinary,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at yes
    obtain ⟨⟨⟨⟨⟨safety,mode⟩,a⟩,b⟩,u,ty⟩,value⟩ := yes
    exact .definition mode (safetyAllowed_of_B safety).2
      (levelWF_of_B a) (levelWF_of_B b) (type_sound laws ty) (typed laws value)
  case thmInfo =>
    simp only [ordinary,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at yes
    obtain ⟨⟨⟨a,b⟩,u,ty,prop⟩,value⟩ := yes
    exact .proof (levelWF_of_B a) (levelWF_of_B b) (type_sound laws ty) prop (typed laws value)
  case opaqueInfo =>
    simp only [ordinary,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Option.isSome_iff_exists] at yes
    obtain ⟨⟨⟨⟨risk,a⟩,b⟩,u,ty⟩,value⟩ := yes
    exact .opaqueValue (fun h => risk.resolve_left (by simp [h])) (levelWF_of_B a)
      (levelWF_of_B b) (type_sound laws ty) (typed laws value)

def simultaneous (p : AxiomPolicy) (t : Theory) (eqL : List Equation) (fuel U : Nat)
    (s : DefinitionSafety) (defs : List MutualDef) : Bool :=
  let cs := mutualInfos U s defs
  let next := insert t cs
  !defs.isEmpty && decide (s ≠ .safe) && safetyAllowedB p s &&
  cs.all (fun ci => !quotNameB ci.name && (t.env.lookup ci.name).isNone) &&
  namesNodupB (cs.map ConstInfo.name) &&
  defs.all fun d => levelWFB U d.type && levelWFB U d.value &&
    decide (d.value.ClosedN 0) && t.permitted d.value &&
    check false t.guard t.visible eqL [] U s fuel [] d.type d.type (.sort d.level) &&
    check false next.guard next.visible eqL [] U s fuel [] d.value d.value d.type

theorem simultaneous_sound (laws : ∀ df ∈ eqL, t.equations df)
    (yes : simultaneous p t eqL fuel U s defs) : Mutual p t U s defs := by
  simp only [simultaneous,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,Option.isNone_iff_eq_none,insert_eq] at yes
  obtain ⟨⟨⟨⟨⟨members,mode⟩,risk⟩,names⟩,distinct⟩,checked⟩ := yes
  have fresh (ci) (m : ci ∈ mutualInfos U s defs) := (names ci m).2
  have nd := nodup_of_namesNodupB distinct
  have grows := grows_append fresh nd
  exact ⟨(by intro e; rw [e] at members; cases members),mode,(safetyAllowed_of_B risk).1,(safetyAllowed_of_B risk).2,
    fun ci m => (isQuotFamily_eq ci.name).trans (names ci m).1,fresh,nd,
    fun d m => by
      obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,v⟩,_⟩,_⟩ := checked d m
      exact ⟨levelWF_of_B a,levelWF_of_B b,c,v⟩,
    fun d m => typed laws (checked d m).1.2,
    fun d m => Marked.checked (fun df mem => grows.laws (laws df mem)) (checked d m).2⟩

inductive Event
  | constant (ci : ConstInfo)
  | simultaneous (U : Nat) (s : DefinitionSafety) (defs : List MutualDef)
  | quotient
  | family (r : Request)

def Event.commit (t : Theory) : Event → Theory
  | .constant ci => t.append [ci]
  | .simultaneous U s ds => t.append (mutualInfos U s ds)
  | .quotient => addQuotient t
  | .family r => addFamily t r

def quotientData (t : Theory) : Theory :=
  { t with env := { t.revision.quotientConstants.foldl extendN t.env with quotInit := true } }

theorem quotientData_eq (t : Theory) : quotientData t = quotientSignature t := by
  rw [quotientData,extendN_eq]
  rfl

/-- Name comparisons use the existing computable name equality even
when checked by reduction in the host kernel. -/
def Event.next (t : Theory) : Event → Theory
  | .constant ci => insert t [ci]
  | .simultaneous U s ds => insert t (mutualInfos U s ds)
  | .quotient => (quotientData t).register .quotient [quotEqn]
  | .family r => { insert t r.records with index := r.extend t.index }.contribute (incoming t r)

theorem Event.next_eq (t : Theory) (e : Event) : e.next t = e.commit t := by
  cases e <;> simp only [Event.next,insert_eq,quotientData_eq] <;> rfl

def Event.rules (t : Theory) : Event → List Equation
  | .quotient => [quotEqn]
  | .family r => r.published (r.extend t.index)
  | _ => []

def ready (t : Theory) : Bool :=
  !t.env.quotInit && eqInstalledB t.env &&
  t.revision.quotientConstants.all fun ci => (t.env.lookup ci.name).isNone

theorem ready_iff : ready t = true ↔ t.revision.Ready t.env := by
  simp only [ready,Ready,Bool.and_eq_true,Bool.not_eq_true',eqInstalledB_iff,
    List.all_eq_true,Option.isNone_iff_eq_none,and_assoc]

def Event.check (p : AxiomPolicy) (t : Theory) (eqL : List Equation)
    (fuel : Nat) (catalog : List Request) : Event → Bool
  | .constant ci =>
    (t.env.lookup ci.name).isNone && !quotNameB ci.name && ordinary p t eqL fuel ci
  | .simultaneous U s ds => Core.simultaneous p t eqL fuel U s ds
  | .quotient => ready t && targets (quotientData t) [] fuel quotEqn
  | .family r => checkBlock p t eqL fuel r catalog

variable {e : Event} {events : List Event} {catalog : List Request}

theorem Event.sound (prior : Valid t) (laws : ∀ df ∈ eqL, t.equations df)
    (yes : e.check p t eqL fuel catalog) : Step p t (e.next t) := by
  rw [Event.next_eq]
  cases e with
  | constant ci =>
    simp only [Event.check,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at yes
    exact .single yes.1.1 ((isQuotFamily_eq _).trans yes.1.2) (ordinary_sound laws yes.2)
  | simultaneous => exact .mutualDefs (simultaneous_sound laws yes)
  | quotient =>
    rw [Event.check,Bool.and_eq_true,ready_iff,quotientData_eq] at yes
    exact quotient_sound prior yes.1 yes.2
  | family => exact block_sound prior laws yes

def Complete (t : Theory) (eqL : List Equation) := ∀ df, df ∈ eqL ↔ t.equations df

theorem Complete.laws (table : Complete t eqL) : ∀ df ∈ eqL, t.equations df :=
  fun df => (table df).mp

private theorem append_table (prior : Valid t) (table : Complete t eqL)
    {cs : List ConstInfo} (more : Grows t (t.append cs)) :
    Complete (t.append cs) eqL := by
  intro df
  rw [table]
  exact ⟨more.laws,fun ⟨o,h,_⟩ => ⟨o,h,prior.active h⟩⟩

/-- The list supplied to equation search contains exactly the
eligible laws after every successful check. -/
theorem Event.table (prior : Valid t) (earlier : Complete t eqL)
    (yes : e.check p t eqL fuel catalog) : Complete (e.next t) (e.rules t ++ eqL) := by
  have move := e.sound prior earlier.laws yes
  obtain ⟨more,ok⟩ := move.preserves prior
  rw [Event.next_eq] at more ok ⊢
  cases e with
  | constant | simultaneous => exact append_table prior earlier more
  | family r =>
    obtain ⟨checked,_⟩ := Bool.and_eq_true_iff.mp (show checkBlock p t eqL fuel r catalog = true from yes)
    intro df
    rw [Event.commit,Event.rules,List.mem_append,earlier,
      family_equations prior (family_sound earlier.laws checked) ok,or_comm]
  | quotient =>
    intro df
    rw [Event.rules,List.mem_append,List.mem_singleton,earlier]
    constructor
    · rintro (rfl | m)
      · have member : (addQuotient t).registered .quotient quotEqn := .inr ⟨rfl,List.mem_cons_self⟩
        exact ⟨_,member,ok.active member⟩
      · exact more.laws m
    · rintro ⟨o,(m | ⟨_,m⟩),_⟩
      · exact .inr ⟨o,m,prior.active m⟩
      · exact .inl (List.mem_singleton.mp m)

def Event.remember (prior : List Request) : Event → List Request
  | .family r => r :: prior
  | _ => prior

def replayFrom (p : AxiomPolicy) (fuel : Nat) :
    Theory → List Equation → List Request → List Event → Bool
  | _,_,_,[] => true
  | t,eqL,prior,e::more => e.check p t eqL fuel prior &&
      replayFrom p fuel (e.next t) (e.rules t ++ eqL) (e.remember prior) more

def replay (p : AxiomPolicy) (fuel : Nat) (t : Theory) (eqL : List Equation) :=
  replayFrom p fuel t eqL []

def result (t : Theory) (events : List Event) := events.foldl Event.next t

def rulesFrom : Theory → List Equation → List Event → List Equation
  | _,eqs,[] => eqs
  | t,eqs,e::es => rulesFrom (e.next t) (e.rules t ++ eqs) es

def rulesAfter (eqL : List Equation) (events : List Event) (t : Theory := Theory.empty) :=
  rulesFrom t eqL events

theorem replay_sound (prior : History p t) (table : Complete t eqL)
    (yes : replayFrom p fuel t eqL catalog events) :
    History p (result t events) ∧ Grows t (result t events) ∧
      Complete (result t events) (rulesAfter eqL events t) := by
  induction events generalizing t eqL catalog with
  | nil => exact ⟨prior,.refl _,table⟩
  | cons e more ih =>
    rw [replayFrom,Bool.and_eq_true] at yes
    have move := e.sound prior.valid table.laws yes.1
    have extended := e.table prior.valid table yes.1
    obtain ⟨accepted,growth,laws⟩ := ih (prior.step move) extended yes.2
    exact ⟨accepted,(move.preserves prior.valid).1.trans growth,laws⟩

theorem from_empty (yes : replay p fuel Theory.empty [] events) :
    History p (result Theory.empty events) ∧
    Complete (result Theory.empty events) (rulesAfter [] events) := by
  have start : Complete Theory.empty [] := by
    intro df
    constructor
    · intro m
      contradiction
    · rintro ⟨_,h,_⟩
      contradiction
  have checked := replay_sound (catalog := []) .empty start yes
  exact ⟨checked.1,checked.2.2⟩

end Mettapedia.Languages.Lean.Spec.Revision.Core
