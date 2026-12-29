module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyFields

/-!
# Constructor formation questions at the local type formers

The source chooses a universe for each field. All choices remain
visible in the result. The terminal question has the actual family
variable and its supplied indices. Thus the local reference test is
independent of how a search happens to choose universes.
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
open Mettapedia.OSLF.Binding (Var)
open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open CoreReadback (Book)
open FamilyFormation
open FieldIndices (Scope)
open Articles (Judged)
open Files (Names Issued)
open Ordinary (From)
open GuardedPremises (Facts)
open UnseenValues (expr sameLevel)
open MixedReadback (Correspondence)
open EquationPermission (policy)
open Elimination (inside under)
open ScopedConstructors (Owners liftOwners readFields)
open Determined (Telescope)
open ConstructorFields (Obligations)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

namespace FamilyReading

noncomputable section

def Permits (a : Features) (u v : VLevel) := u ≤ v ∨ a.k = false ∧ a.impredicative = true

inductive Row (t : Theory) (U : Nat) (s : DefinitionSafety) (d : InductDecl)
    (a : Features) (j : Nat) (is : List Expr) :
    Nat → List Expr → List Spec.Field → List VLevel → Prop
  | result {k Γ} :
      familyJ t s U Γ (localCall d j k is) (localCall d j k is) (.sort d.resultLevel) →
      Row t U s d a j is k Γ [] []
  | field {k Γ f fs u us} :
      VLevel.WF U u → familyJ t s U Γ (localField d k f) (localField d k f) (.sort u) →
      Permits a u d.resultLevel →
      Row t U s d a j is (k+1) (localField d k f :: Γ) fs us →
      Row t U s d a j is k Γ (f::fs) (u::us)

variable {N : Type} {U : Nat} {R : Book N U}
    {D : ReadbackScope.Reader N U R.names} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env src : Scope (Names N) Ω}
    {Γ : List Expr} {u v : VLevel} {j k : Nat} {d : InductDecl} {is : List Expr}
    {ns : Owners Ω} {x : Var Ω expr} {fs : List Spec.Field} {ts : Telescope (Names N) Ω}

theorem Levels.maximum (ctx : Levels R env hs) (u v : VLevel) :
    env.universeAt (.max u v) = FieldLevels.sup (env.universeAt u) (env.universeAt v) := by
  cases ctx.scale with
  | atDepth _ _ eq => rw [eq]; rfl

theorem Levels.permits (ctx : Levels R env hs) (left : u.WF U) (right : v.WF U) (a : Features) :
    From (Issued R.old) ⟨Ω,hs,FieldLevels.ask (env.universeAt u) (env.universeAt v)
      (policy .v438 a)⟩ ↔ Permits a u v := by
  have clean : ∀ j, Issued R.old j → FieldLevels.Clear j := by rintro _ ⟨_,_,rfl⟩; nofun
  have quiet : ∀ j ∈ hs, FieldLevels.Clear j := by
    intro j mem
    cases ctx.locals _ mem <;> unfold FieldLevels.Clear <;> nofun
  obtain ⟨free,current⟩ := FieldLevels.declared_tag (B := Names N) (Ω := Ω) a
  have bound := ctx.same (u := .max u v) ⟨left,right⟩ right
  rw [ctx.maximum,FieldLevels.max_iff] at bound
  constructor
  · intro test
    rcases (FieldLevels.syntax_iff clean quiet _).mp test with low | ⟨_,unbounded | ⟨past,_⟩⟩
    · exact .inl (bound.mp low)
    · exact .inr (free.mp unbounded)
    · exact (current past).elim
  · intro test
    apply (FieldLevels.syntax_iff clean quiet _).mpr
    rcases test with low | large
    · exact .inl (bound.mpr low)
    exact .inr ⟨ctx.equal left left rfl,.inl (free.mpr large)⟩

theorem policy_under (a : Features) :
    under (B := Names N) (Ω := Ω) (policy .v438 a) = policy .v438 a := by
  unfold policy EquationPermission.annotate EquationPermission.kind
  cases a.k <;> cases a.impredicative <;> cases a.large <;> rfl

theorem written_row (book : MixedReadback.Forward R) (ctx : Context R env hs Γ)
    (sites : Sites d.ntypes k src env ns) (address : ns[j]? = some x)
    (a : Features) (result : d.resultLevel.WF U)
    (inputs : ∀ f ∈ fs, Outside U R.names f) (indices : ∀ t ∈ is, Scoped U R.names t)
    (written : readFields is src ns fs = some ts)
    (formed : ∃ us, Row R.theory U R.safety d a j is k Γ fs us) :
    Obligations (Issued R.old) hs x (env.universeAt d.resultLevel) (policy .v438 a) ts := by
  obtain ⟨us,row⟩ := formed
  induction row generalizing Ω with
  | result typed =>
    rw [readFields,Option.map_eq_some_iff] at written
    obtain ⟨_,args,rfl⟩ := written
    exact ctx.issue_level book (sites.call address indices (ScopedConstructors.aligned args)) result typed
  | field wf typed bound _ ih =>
    rw [readFields] at written
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at written
    obtain ⟨w,here,tail,rest,eq⟩ := written
    cases eq
    have read := sites.field (inputs _ List.mem_cons_self) here
    have next : (liftOwners ns)[j]? = some (.succ x) := by
      rw [liftOwners,List.getElem?_map,address]; rfl
    refine ⟨⟨_,ctx.issue_level book read wf typed,
      ((ctx.forward_levels book).permits wf result a).mpr bound⟩,?_⟩
    rw [policy_under]
    exact ih (ctx.bind read typed) sites.push next (fun _ m => inputs _ (.tail _ m)) rest

theorem questions (book : Correspondence R D) (ctx : Context R env hs Γ)
    (sites : Sites d.ntypes k src env ns) (address : ns[j]? = some x)
    (a : Features) (result : d.resultLevel.WF U)
    (inputs : ∀ f ∈ fs, Outside U R.names f) (indices : ∀ t ∈ is, Scoped U R.names t)
    (written : readFields is src ns fs = some ts) :
    Obligations (Issued R.old) hs x (env.universeAt d.resultLevel) (policy .v438 a) ts ↔
      ∃ us, Row R.theory U R.safety d a j is k Γ fs us := by
  refine ⟨?_,written_row book.forward ctx sites address a result inputs indices written⟩
  induction fs generalizing Ω k Γ with
  | nil =>
    rw [readFields,Option.map_eq_some_iff] at written
    obtain ⟨_,args,rfl⟩ := written
    have read := sites.call address indices (ScopedConstructors.aligned args)
    exact fun answer => ⟨[],.result ((ctx.at_level book read result).mp answer)⟩
  | cons f fs ih =>
    rw [readFields] at written
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at written
    obtain ⟨w,here,tail,rest,eq⟩ := written
    cases eq
    have read := sites.field (inputs _ List.mem_cons_self) here
    have next : (liftOwners ns)[j]? = some (.succ x) := by
      rw [liftOwners,List.getElem?_map,address]; rfl
    rintro ⟨⟨_,domain,bound⟩,remaining⟩
    obtain ⟨u,wf,rfl,typed⟩ := ctx.domain book read domain
    rw [policy_under] at remaining
    obtain ⟨us,row⟩ := ih (ctx.bind read typed) sites.push next (fun _ m => inputs _ (.tail _ m)) rest remaining
    exact ⟨u::us,.field wf typed (((ctx.universes book).permits wf result a).mp bound) row⟩

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
