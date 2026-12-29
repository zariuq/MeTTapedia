module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardSession
public import Mettapedia.Validation.Lean.PeTTa.StatementSource
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading the same declaration in the two presentations

Resolve the binders in a written library statement. The typing and permissions of the resulting term come from the selected library, including the quotient level fixed by the release.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace StandardTransfer

open Mettapedia.Validation.Lean.PeTTa
open StatementText (Standard)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ThreeFamilies (Base Host)
open Spec (Revision ConstInfo Env)
open _root_.Lean (Name)
open StandardInstallation (extended finalTheory)
open StandardSession (Granted)
open EarlierStandard (afterAssumptions withQuotient)
open Ordinary (params)
open QuotientAdmission (SafeEqDecl)

noncomputable section

/-- The order comes from the seven-entry article. It is also a
legal serial order for the three independent contributions. -/
def extend (v : Revision) (E : Env) :=
  let P := E.extend (.axiomInfo Spec.propextName 0 Spec.canonicalPropextType false)
  let S := P.extend (.axiomInfo Spec.quotSoundName 1 v.soundType false)
  S.extend (.axiomInfo Spec.choiceName 1 Spec.canonicalChoiceType false)

def before : Revision → Env
  | .v436 => Revision.install .v436 CanonicalGroupReplay.stAll436.1
  | .v438 => extended.env

def after : Revision → Env
  | .v436 => afterAssumptions
  | .v438 => finalTheory.env

theorem records (v : Revision) : after v = extend v (before v) := by
  cases v
  · rfl
  · simp only [after,finalTheory,Spec.Revision.Core.result,StandardInstallation.assumptions,
      List.foldl_cons,List.foldl_nil,Spec.Revision.Core.Event.next,Spec.Revision.Core.insert_eq]
    rfl

theorem lookup (v : Revision) (r : Standard) :
    (after v).lookup r.name =
      some (.axiomInfo r.name r.arity (Standard.statement v r) false) := by
  rw [records]
  cases r <;> simp [extend,Spec.Env.lookup_extend,Standard.name,Standard.arity,Standard.statement,
    Spec.ConstInfo.name,Spec.propextName,Spec.choiceName,Spec.quotSoundName]

theorem agrees (v : Revision) (r : Standard) {e : Spec.Expr} {U : Nat} :
    (after v).lookup r.name = some (.axiomInfo r.name U e false) ↔
      U = r.arity ∧ r.phrase.read v [] = some e := by
  rw [lookup,Standard.read,Option.some.injEq,Option.some.injEq]
  simp [eq_comm,and_comm]

/-- The revised history grants each premise in the quoted
declarations, with safe equality and no assumption about a user
supplied interpretation of the three global names. -/
theorem installed {F : Host} {l : T Base (params 1) level}
    (selection : Granted F .v438 l) :
    SafeEqDecl extended.env ∧ (∀ r, Standard.installed .v438 extended.env r) ∧
    (∀ r : Standard, Spec.axiomAllowed .standard r.name false) := by
  have families := StandardFormation.three F .v438
  have old := (ThreeFamilies.canonical families).exact_library.1.valid
  obtain ⟨eq,iff,ne⟩ := StandardInstallation.signatures families
  obtain ⟨added,q,_⟩ := StandardInstallation.install families
  have more := (added.step.preserves old).1.names
  obtain ⟨props,quot,choice⟩ := StandardInstallation.permissions selection.1
  have safety := eq.mono more
  refine ⟨safety,?_,?_⟩
  · intro r
    cases r with
    | propext => exact ⟨safety.eqInstalled,more.lookup iff.1,more.lookup iff.2⟩
    | choice => exact ⟨more.lookup ne.1,more.lookup ne.2⟩
    | sound => exact q
  · intro r
    cases r with
    | propext => exact props
    | choice => exact choice
    | sound => exact quot

/-- From a written statement to the actual typed assumption step.
Only the declarations needed by this particular statement are used. -/
theorem issue {t : Revision.Theory} {α : Spec.AxiomPolicy} {r : Standard} {e : Spec.Expr} {U : Nat}
    (read : r.phrase.read t.revision [] = some e) (arity : U = r.arity)
    (ready : Standard.installed t.revision t.env r)
    (safe : r ≠ .choice → SafeEqDecl t.env)
    (permits : Spec.axiomAllowed α r.name false) (fresh : t.env.lookup r.name = none) :
    let ci := ConstInfo.axiomInfo r.name U e false
    Revision.Single α t ci ∧ Revision.Step α t (t.append [ci]) := by
  have canonical := r.canonical.mpr ⟨arity,read,ready⟩
  rw [Standard.read] at read
  cases read
  subst U
  have one : Revision.Single α t (.axiomInfo r.name r.arity (Standard.statement t.revision r) false) := by
    cases r with
    | propext =>
      exact .assumption permits (fun _ => canonical) PropextAdmission.propextType_levelWF
        (PropextAdmission.propextType_typed (safe (by decide)) ready.2)
    | choice =>
      exact .assumption permits (fun _ => canonical) ChoiceAdmission.choiceType_levelWF
        (ChoiceAdmission.choiceType_typed ready)
    | sound =>
      obtain ⟨_,ty⟩ := QuotientAdmission.soundType_typed (t := t) ready
        ((safe (by decide)).eqAllowed .safe)
      exact .assumption permits (fun _ => canonical) (QuotientAdmission.soundType_levelWF _) ty
  exact ⟨one,.single fresh (ReservedNames.separate r.occurs) one⟩

def issuer (pg : Spec.ProjGuardPolicy) : Revision → Revision.Theory
  | .v436 => .legacy pg (before .v436) withQuotient
  | .v438 => extended

theorem same_release (pg : Spec.ProjGuardPolicy) (v : Revision) :
    (issuer pg v).revision = v := by cases v <;> rfl

theorem earlier_basis (pg : Spec.ProjGuardPolicy) :
    SafeEqDecl (before .v436) ∧ (∀ r, Standard.installed .v436 (before .v436) r) ∧
    (∀ r : Standard, (before .v436).lookup r.name = none) := by
  obtain ⟨⟨eq,iff,ne,flag,freshP,freshS,freshC⟩,_⟩ := InstalledSignatures.controls_prefix pg
  have ready : Revision.Ready .v436 CanonicalGroupReplay.stAll436.1 :=
    eq.ready _ flag HistoricalGroups.available
  have more := ready.grows
  refine ⟨eq.mono more,?_,?_⟩
  · intro r
    cases r with
    | propext => exact ⟨(eq.mono more).eqInstalled,more.lookup iff.1,more.lookup iff.2⟩
    | choice => exact ⟨more.lookup ne.1,more.lookup ne.2⟩
    | sound => exact ready.installed
  · intro r
    have other : r.name ∉ Revision.v436.quotientConstants.map ConstInfo.name := by
      change r.name ∉ ReservedNames.reserved
      intro bad
      have := ReservedNames.identifies.mp bad
      rw [ReservedNames.separate r.occurs] at this
      contradiction
    change (Revision.v436.quotientConstants.foldl Env.extend CanonicalGroupReplay.stAll436.1).lookup _ = none
    rw [Env.lookup_foldl_extend_of_not_mem other]
    cases r
    · exact freshP
    · exact freshC
    · exact freshS

variable {F : Host} {l : T Base (params 1) level} {v : Revision}

/-- Independent of the order among the other two assumptions:
each one is already a safe, typed step at the common prefix. -/
theorem first (pg : Spec.ProjGuardPolicy) (selection : Granted F v l) (r : Standard)
    {e : Spec.Expr} {U : Nat} (bound : U = r.arity)
    (read : r.phrase.read v [] = some e) :
    let ci := ConstInfo.axiomInfo r.name U e false
    Revision.Single .standard (issuer pg v) ci ∧
    Revision.Step .standard (issuer pg v) ((issuer pg v).append [ci]) ∧
    (after v).lookup r.name = some ci := by
  suffices data : SafeEqDecl (issuer pg v).env ∧ Standard.installed (issuer pg v).revision
      (issuer pg v).env r ∧ Spec.axiomAllowed .standard r.name false ∧
      (issuer pg v).env.lookup r.name = none by
    obtain ⟨safe,ready,permit,newName⟩ := data
    obtain ⟨one,next⟩ := issue (t := issuer pg v) (r := r)
      (by rw [same_release]; exact read) bound ready (fun _ => safe) permit newName
    exact ⟨one,next,(agrees v r).mpr ⟨bound,read⟩⟩
  cases v with
  | v436 =>
    obtain ⟨safe,ready,fresh⟩ := earlier_basis pg
    refine ⟨safe,ready r,?_,fresh r⟩
    refine ⟨ReservedNames.separate r.occurs,?_,?_⟩
    · intro h
      cases h
    · cases r <;> simp [Spec.AxiomPolicy.standard,Standard.name]
  | v438 =>
    obtain ⟨safe,ready,permit⟩ := installed selection
    have fresh := StandardInstallation.remaining (StandardFormation.three F .v438) (n := r.name)
        (by cases r <;> simp [Standard.name])
    exact ⟨safe,ready r,permit r,fresh⟩

theorem recognized_iff (selection : Granted F v l) (pg : Spec.ProjGuardPolicy) (r : Standard)
    {e : Spec.Expr} {U : Nat} :
    (after v).lookup r.name = some (.axiomInfo r.name U e false) ↔
      (U = r.arity ∧ r.phrase.read v [] = some e) ∧
      Revision.Single .standard (issuer pg v) (.axiomInfo r.name U e false) := by
  refine ⟨fun h => ?_,fun h => (agrees v r).mpr h.1⟩
  have same := (agrees v r).mp h
  exact ⟨same,(first pg selection r same.1 same.2).1⟩

theorem different_quotient {w : Revision} (change : v ≠ w) :
    (after v).lookup Spec.quotSoundName ≠
      some (.axiomInfo Spec.quotSoundName 1 w.soundType false) := by
  intro seen
  have wrong := ((agrees v .sound).mp seen).2
  rw [Standard.read] at wrong
  have same := Option.some.inj wrong
  cases v <;> cases w <;> first | exact change rfl | cases same

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (Invokes)
open AxiomGate (Profile goal batch constant)

/-- The name chosen for a successful publication requests the very
statement present in the selected article's environment. Revision
and role are fixed before resolving the quoted term. This theorem
does not identify the result of an arbitrary rendering function with
that term. -/
theorem transfer (selection : Granted F v l) (pg : Spec.ProjGuardPolicy)
    {p : Program} {s t : Effects.State} {c ps ty claims i j ks : Atom}
    (source : StatementSource.Code p) (formation : CheckedAssumptions.Code p)
    (library : LibraryRole.Code p) (reservations : ReservedNames.Code p)
    (reader : ProofPublication.Code p)
    (pending : s.cells "&kernel:asked" = some (goal c ps ty claims))
    (ok : Invokes p s "kernel:hear-with" [Profile.standard.name,ProofPublication.Syntax.proof i j ks]
      t [accepted]) :
    ∃ checked afterClaims height afterDeclare receipt cleared,
      Invokes p s "kernel:sort-of" [i,ty] checked [height] ∧
      Serial.Gives p checked (("_l",height)::CheckedAssumptions.Syntax.opened c ps ty
        (CheckedAssumptions.Syntax.initial c ps ty claims i j ks))
        CheckedAssumptions.Syntax.obligations afterClaims (Effects.boolean true) ∧
      Invokes p afterDeclare "kernel:ask" [.symbol "Nothing"] t [cleared] ∧
      ∀ {table name}, Intern.Holds table afterClaims → Intern.Path table (Intern.parts name) c →
        ∃ r : Standard, ∃ d q start mid review,
          let ci := ConstInfo.axiomInfo name r.arity d false
          name = r.name ∧ Intern.Extension table afterClaims q start ∧
          Invokes p start "kernel:from-library" [c,number r.arity,r.phrase.print] mid [constant c ps ty] ∧
          (∀ a ∈ r.requires, ∃ left right,
            Invokes p left "kernel:do" [.symbol "Installed",a] right [Effects.boolean true]) ∧
          Invokes p review "kernel:declare" [batch c ps ty false] afterDeclare [receipt] ∧
          r.phrase.read v [] = some d ∧
          (after v).lookup name = some ci ∧
          Revision.Step .standard (issuer pg v) ((issuer pg v).append [ci]) := by
  obtain ⟨checked,look,h,inserted,receipt,cleared,sort,valid,reset,read⟩ :=
    StatementSource.requests source formation library reservations reader pending ok
  refine ⟨checked,look,h,inserted,receipt,cleared,sort,valid,reset,?_⟩
  intro table name holds named
  obtain ⟨r,q,start,mid,review,rfl,more,ask,need,declare⟩ := read holds named
  obtain ⟨_,step,found⟩ := first pg selection r rfl (r.read v)
  exact ⟨r,_,q,start,mid,review,rfl,more,ask,need,declare,r.read v,found,step⟩

end

end StandardTransfer
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
