module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyTable
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopePublication

/-!
# The public formation question over a mixed prefix

A displayed group contains only syntax, name and universe-scope
checks. For any number of members and any number of constructors,
its formation question is equivalent to reference comparisons in
the original library with the displayed binders entered as locals.
The elimination and fresh-head questions of admission stay separate.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open CoreReadback (Book)
open FamilyFormation
open FamilyFormation.WrittenOut (T)
open FieldIndices (Scope)
open Files (Names Issued)
open Ordinary (From params context)
open MixedReadback (Correspondence)
open EquationPermission (policy)
open InductiveFiles (Family body)
open FormationSpine (Header enter lift)
open HeaderScope (owners)
open FamilyDomains (staged Uniform)
open Lean4Lean (VLevel)

namespace FamilyReading

noncomputable section

def binders (d : InductDecl) := d.params ++ staged 0 d.types

structure Display {N : Type} {U : Nat} (R : Book N U) (d : InductDecl)
    (mark : Nat → Option Bool) {Δ : List (Ty H Empty)}
    (h : Header (Names N) (params U) Δ) (ms : List (Family (Names N) Δ)) : Prop where
  plain : d.norig = d.ntypes
  parameters : ∀ a ∈ d.params, Scoped U R.names a
  formers : ∀ ty ∈ d.types, Scoped U R.names (ProductFormation.signature ty)
  constructors : Inputs U R.names d
  level : d.resultLevel.WF U
  header : PublicHeader.render R.root d = some ⟨Δ,h⟩
  members : MemberRendering.rows (HeaderScope.push h R.root) (owners h) mark d = some ms

structure Questions {N : Type} {U : Nat} (R : Book N U) (d : InductDecl)
    (mark : Nat → Option Bool) (a : Features) : Prop where
  telescope : (Revision.familyJ R.theory R.safety).TelWF U [] (binders d)
  levels : Uniform U d.resultLevel d.types
  markers : Markers a mark d
  constructors : Bodies R d a (binders d).reverse

variable {N : Type} {U : Nat} {R : Book N U}
    {D : ReadbackScope.Reader N U R.names} {Ω Δ : List (Ty H Empty)}
    {d : InductDecl} {mark : Nat → Option Bool}
    {h : Header (Names N) (params U) Δ} {ms : List (Family (Names N) Δ)}

theorem lift_policy (header : Header (Names N) Ω Δ) (a : Features) :
    lift header (policy .v438 a) = policy .v438 a := by
  induction header with
  | stop => rfl
  | parameter _ _ ih | former _ _ ih =>
    rw [lift,policy_under]
    exact ih

theorem lift_level (header : Header (Names N) Ω Δ) (env : Scope (Names N) Ω) (v : VLevel) :
    lift header (env.universeAt v) = (atMembers header env).universeAt v := by
  induction header with
  | stop => rfl
  | parameter _ _ ih | former _ _ ih => exact ih env.push

variable (display : Display R d mark h ms)
include display

theorem Display.layout :
    Layout U R.names R.root h (binders d) d.types ∧
      Sites d.ntypes 0 (HeaderScope.push h R.root) (atMembers h R.root) (owners h) := by
  have header := display.header
  rw [PublicHeader.render,display.plain,InductDecl.ntypes,List.take_length] at header
  exact initial display.parameters display.formers header

omit display in
theorem formation_parts (a : Features) :
    From (Issued R.old) ⟨params U,context N U,BlockFormation.formed
      (R.root.universeAt d.resultLevel) (policy .v438 a) (body h ms)⟩ ↔
      FormationSpine.Ready (Issued R.old) h (context N U) (R.root.universeAt d.resultLevel) ∧
      (∀ m ∈ ms, m.Checks (Issued R.old) (enter h (context N U))
        ((atMembers h R.root).universeAt d.resultLevel) (policy .v438 a)) ∧
      From (Issued R.old) ⟨Δ,enter h (context N U),UnseenValues.sameLevel
        ((atMembers h R.root).universeAt d.resultLevel) ((atMembers h R.root).universeAt d.resultLevel)⟩ := by
  have visible := FormationSpine.visible h (fun j m => (InductiveFiles.levels N U j m).2)
  have formation := FormationSpine.ordinary_iff (A := Issued R.old)
    (fun j m => (InductiveFiles.prior_lines j m).1) (fun j m => (InductiveFiles.levels N U j m).1)
    h (R.root.universeAt d.resultLevel) (policy .v438 a) (ms.map Family.row)
  rw [lift_level,lift_policy,List.forall_mem_map] at formation
  refine formation.trans (and_congr (Iff.rfl) (and_congr ?_ Iff.rfl))
  exact forall_congr' fun m => forall_congr' fun _ => InductiveFiles.row_iff m _ visible _ _

theorem Display.issue (book : MixedReadback.Forward R)
    (closed : EnvClosed R.theory.visible R.theory.equations)
    (a : Features) (checks : Questions R d mark a) :
    From (Issued R.old) ⟨params U,context N U,BlockFormation.formed
      (R.root.universeAt d.resultLevel) (policy .v438 a) (body h ms)⟩ := by
  have listed := HeaderScope.listed h (fun j m => (InductiveFiles.levels N U j m).2)
  have start := Context.initial book
  have ctx := display.layout.1.context start checks.telescope
  rw [List.append_nil] at ctx
  exact (formation_parts (R := R) (d := d) a).mpr
    ⟨display.layout.1.issue start book closed display.level checks.telescope checks.levels,
      written_rows book ctx display.layout.2 listed a display.level display.constructors display.members
        ⟨checks.markers,checks.constructors⟩,
      (ctx.forward_levels book).equal display.level display.level rfl⟩

variable (book : Correspondence R D) (closed : EnvClosed R.theory.visible R.theory.equations)
include book closed

theorem Display.formation (a : Features) :
    From (Issued R.old) ⟨params U,context N U,BlockFormation.formed
      (R.root.universeAt d.resultLevel) (policy .v438 a) (body h ms)⟩ ↔ Questions R d mark a := by
  refine ⟨?_,display.issue book.forward closed a⟩
  intro test
  obtain ⟨first,all,_⟩ := (formation_parts (R := R) (d := d) (h := h) (ms := ms) a).mp test
  obtain ⟨tel,common⟩ := (display.layout.1.ready (.start book) book closed display.level).mp first
  have ctx := display.layout.1.context (.start book) tel
  rw [List.append_nil] at ctx
  have listed := HeaderScope.listed h (fun j m => (InductiveFiles.levels N U j m).2)
  obtain ⟨marks,typed⟩ := (rows book ctx display.layout.2 listed a display.level
    display.constructors display.members).mp all
  exact ⟨tel,common,marks,typed⟩

theorem Display.allows (a : Features) (r : T (Names N) (params U) DeclaredFeatures.recTy)
    (C : GuardedPremises.Interpretation (Names N)) (p : Articles.Policy) :
    DeclarationOrder.Allows C p R.old (LevelTransport.publish (InductiveAdmission.declaration
      (R.root.universeAt d.resultLevel) (policy .v438 a) r (body h ms))) ↔
      Questions R d mark a ∧
      From (Issued R.old) ⟨params U,context N U,Elimination.ask (R.root.universeAt d.resultLevel)
        (body h ms) (policy .v438 a)⟩ ∧
      InductiveAdmission.Method (From (Issued R.old)) (context N U) r (body h ms) :=
  (TelescopePublication.allows C _).trans ((InductiveFiles.allows_iff C _ _ _ _).trans
    (and_congr (display.formation book closed a) Iff.rfl))

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
