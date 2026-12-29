module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSlots
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordOrigins

/-!
# The only marked row of a scheduled library

The explicit marker has to originate at a public position of a
particular family. Only the equivalence record has a marker, and its
constructor is applied to exactly the same two parameters as its
type. The result is a statement about raw terms beneath binders.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Layout (Request)
open Revision

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (after)
open Files (Names)
open FieldIndices (Scope)
open NameCoverage (Active)
open Lean4Lean (VLevel)
open FamilyFormation.WrittenOut (T noSorts)
open UnseenValues (head)
open PublicPage (Page)
open ValueWords (reading)
open CanonicalSchedule (Item)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {a : N} {e : Entry} {g : Subject} {i : Item} {U other : Nat}
    {us : List VLevel} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {h : T (Names N) Ω head}

open NumeralHeader (named)
open SelectedSpine (TermAt)
open ConstructorLookup (first)
open CodedDerivations
open Mettapedia.GSLT.LanguageDef
open HeadInstantiation (inContext)

variable {t : Theory} {r : Request}

open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration)
open DeclaredFeatures (recTy)
open RecursorAdmission (marking)
open RecursorSubstitution (apply)
open LevelTransport (assignment)

variable {l : T (Names N) Ω UnseenValues.level} {mode : T (Names N) Ω elimination}
    {mark : T (Names N) Ω recTy} {b : T (Names N) Ω block}

open ConstructorLookup (pos seqTy marker ctor flag)
open RecordOrigins (Declared)
open ReadbackRecords (Head)
open QuotientMembers (member constructorOf)
open EquivalenceRecord (pair constructor)
open ContainerInstance (Consumes)
open JudgmentsWithProofs (constant)

variable {j : Nat} {t₁ t₂ t₃ : TermAt N Ω} {c : T (Names N) Ω Articles.name}
    {slot : T (Names N) Ω pos} {guard : Option (T (Names N) Ω UnseenValues.level)}

theorem marked_family {v : Bool} (family : subject large e = some g)
    (inside : j < g.request.d.ntypes) (found : RowPermissions.marker g.request j = some v) :
    e = .standard .equivalence ∧ g = .standard .iff ∧ j = 0 ∧ v = true := by
  obtain ⟨a,rest,explicit,_⟩ := g.actual.2
  rw [RowPermissions.marker] at found
  obtain ⟨features,choice,marked⟩ := Option.bind_eq_some_iff.mp found
  have chosen : features = g.features := g.common features (by
    rw [RowPermissions.choices,explicit] at choice
    rw [explicit]
    exact List.mem_of_getElem? choice)
  rw [chosen] at marked
  have on : g.features.projections = true := by
    split at marked
    · assumption
    · cases marked
  cases e with
  | family => cases family; contradiction
  | standard i =>
    cases i <;> cases family
    · contradiction
    · have range : j < 1 := inside
      have m : some true = some v := marked
      exact ⟨rfl,rfl,by omega,Option.some.inj m.symm⟩
    · contradiction
    · cases large <;> contradiction

theorem iff_body (page : Page M t .v438 (Subject.standard .iff).request)
    (text : page.line = line f large (.standard .equivalence))
    (env : Scope (Names N) Ω) :
    apply (assignment env.universeAt [] 0) page.text = PropextAdmission.iffBlock (flag true) := by
  have opened := LevelTransport.applied env.universeAt [] rfl page.header
  change LevelTransport.image env.universeAt [] page.header = inContext Ω page.line at opened
  rw [text] at opened
  have body {l l' : T (Names N) Ω UnseenValues.level} {e e' : T (Names N) Ω elimination}
      {m m' : T (Names N) Ω recTy} {b b' : T (Names N) Ω block}
      (eq : declaration l e m b = declaration l' e' m' b') : b = b' := by cases eq; rfl
  exact body (l := apply (assignment env.universeAt [] 0) page.result)
    (e := apply (assignment env.universeAt [] 0) page.mode)
    (m := apply (assignment env.universeAt [] 0) (marking (Subject.standard .iff).request.d))
    (l' := UnseenValues.zeroAt noSorts)
    (e' := EquationPermission.policy .v438 Revision.Controls.dataRecord)
    (m' := DeclaredFeatures.simpleAt noSorts) opened

variable [DecidableEq N]

variable {old : DeclarationOrder.Library N} {current : Theory}
    (prior : Continued M D f large xs old current)
    (ctx : ReadbackScope.State M U (Active current) env hs Γ
      (reading (snapshot M (directory f large xs D) old current U) other))
include prior ctx

theorem all_declared : Declared old hs := by
  intro h l e r b path
  cases open_family (other := other) prior ctx path with
  | issued page _ _ _ _ _ _ _ => exact ⟨_,_,_,page.granted,rfl⟩

theorem record_view (view : Head old hs t₁ c slot t₂ t₃ guard) :
    let a := f (.inl .equivalence)
    let h := member (named (Δ := Ω) a) first
    Entry.standard .equivalence ∈ published xs ∧ c = constant a ∧ slot = first ∧ guard = none ∧
      ∃ p q, t₁ = pair h p q ∧ t₂ = pair (constructorOf h first) p q ∧
        t₃ = constructor p q (pair h p q) := by
  intro a h
  obtain ⟨rfl,g,l,mode,mark,init,args,b,cs,w,z,lineAt,supplied,left,builder,name,opened,selected⟩ :=
    RecordOrigins.header M ctx.locals (all_declared (other := other) prior ctx) view
  cases open_family (other := other) prior ctx lineAt with
  | @issued e g t page us used family _ text _ _ size =>
    obtain ⟨count,j,rfl,inside,v,read,rfl⟩ := PublicSlots.recordAt page g.direct ctx.locals
      (assignment env.universeAt us g.request.d.uvars) supplied opened selected
    obtain ⟨rfl,rfl,rfl,rfl⟩ := marked_family family inside read
    obtain rfl := List.length_eq_zero_iff.mp (show us.length = 0 from size)
    have label := (RecordOpening.name_iff (by rintro _ ⟨_,_,rfl⟩; constructor <;> nofun)
      (by intro j hit; cases ctx.locals _ hit <;> constructor <;> nofun)
      env.universeAt a [] c).mp name
    change Consumes (apply (assignment env.universeAt [] 0) page.text) args b at supplied
    rw [iff_body page text env] at supplied
    have length : args.length = 2 := count
    cases args with
    | nil => cases length
    | cons p ps =>
      obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj length)
      obtain rfl := supplied.unique (EquivalenceRecord.supplied p q)
      obtain rfl := opened.unique (EquivalenceRecord.opened (named a) p q)
      let w := constructor p q (pair h p q)
      have found := (RecordOpening.after_iff noParameters M MemberBounds.isolated
        (MemberBounds.clear ctx.locals) [⟨some true,[w]⟩] 0 (marker (flag true) (ctor t₃ z))).mp selected
      have head {v y : TermAt N Ω} {r r' : T (Names N) Ω seqTy}
          (eq : marker (flag true) (ctor v r) = marker (flag true) (ctor y r')) : v = y := by
        cases eq
        rfl
      exact ⟨used,label,rfl,rfl,p,q,left,builder,head (y := w) (r' := ConstructorLookup.stop ConstructorLookup.done)
        found.2⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
