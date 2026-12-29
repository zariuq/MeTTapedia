module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleLinks

/-!
# Recovering the line behind a specialization

The operation and binder count can be read from each publication
without inspecting a typing judgment. The classification also rules
out the text-literal operations for this entire class of articles.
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
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open PublicPage (Page)
open ValueWords (reading)
open CanonicalSchedule (Item)
open HeadLevels (spine)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {a : N} {e : Entry} {g : Subject} {i : Item} {U other : Nat}
    {us : List VLevel} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {h : T (Names N) Ω head}

open IssuedVocabulary (Lines)
open ReadbackOrigins (Path)
open ConstructorLookup (first)
open CodedDerivations
open Mettapedia.GSLT.LanguageDef
open ReadbackOrigins (Restriction tag)
open ReadbackSpine (Depth)
open HeadInstantiation (Opens inContext)
open UnseenValues (saysOperation levelsOperation)
open Articles (scheme)
open DeclarationOrder (Library)
open _root_.Lean (Name)

variable {S : Files.Says N} {out : T (Names N) Ω scheme} {t : Theory} {r : Request}

def familyTag : Nat := operationNames.idxOf "Inductive"

def terminal : Entry → Nat
  | .standard .quotient => QuotientAdmission.quotientOpId
  | .standard .propositions | .standard .classes | .standard .choice => saysOperation
  | _ => familyTag

def arity (large : Bool) (e : Entry) : Nat :=
  match subject large e with
  | some g => g.request.d.uvars
  | none => if key e = .inl .propositions then 0 else 1

theorem terminal_family (family : subject large e = some g) : terminal e = familyTag := by
  cases e with
  | family => rfl
  | standard i => cases i <;> first | rfl | cases family

theorem page_depth (page : Page M t .v438 r) :
    Depth familyTag r.d.uvars page.line :=
  Depth.publish (.terminal (by decide +kernel) (by intro _ _; rfl))

theorem line_depth (M : Places N) (D : Index N) (f : Key → N) (large : Bool) (e : Entry) :
    Depth (terminal e) (arity large e) (line f large e) := by
  rw [arity]
  cases family : subject large e with
  | some g =>
    obtain ⟨_,page,_,eq,_⟩ := g.page M D.book (alphabet f)
    rw [terminal_family family,(described family f).2,← eq]
    exact page_depth page
  | none =>
    cases e with
    | family => cases family
    | standard i =>
      cases i with
      | equality | equivalence | existence | natural => cases family
      | quotient =>
        rw [quotient_line]
        exact .abstract (.terminal (by decide +kernel) (by intro _ _; rfl))
      | propositions => exact .terminal (by decide +kernel) (by intro _ _; rfl)
      | classes | choice =>
        exact .abstract (.terminal (by decide +kernel) (by intro _ _; rfl))

variable [DecidableEq N]

theorem line_at (there : (a,S) ∈ after [] (article f large xs)) :
    ∃ e ∈ published xs, a = f (key e) ∧ S = line f large e := by
  rw [library_lines,List.append_nil] at there
  obtain ⟨e,used,eq⟩ := List.mem_map.mp there
  exact ⟨e,List.mem_reverse.mp used,Prod.mk.inj eq.symm⟩

theorem no_text (M : Places N) (D : Index N) (f : Key → N) (large : Bool) (xs : List Command) :
    Restriction ReadbackOwnerGuards.strings (after [] (article f large xs)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro a S there
  obtain ⟨e,_,rfl,rfl⟩ := line_at there
  refine ⟨terminal e,?_,(line_depth M D f large e).ends⟩
  cases e with
  | family => exact (by decide +kernel : familyTag ∉ ReadbackOwnerGuards.strings)
  | standard i => cases i <;> decide +kernel

theorem lines (M : Places N) (D : Index N) (one : Distinct f xs) (good : ordered [] xs = true)
    (large : Bool) (U : Nat) : Lines (account M D f large xs U) := by
  intro a S there
  obtain ⟨e,used,rfl,rfl⟩ := line_at (f := f) (xs := xs) (large := large) there
  have ends := (line_depth M D f large e).ends
  cases e with
  | family => exact .header (by decide +kernel : familyTag ≠ saysOperation) ends
  | standard i =>
    cases i with
    | propositions => exact proposition_link M D one good large U used
    | classes => exact sound_link M D one good large U used
    | choice => exact choice_link M D one good large U used
    | equality | equivalence | existence | natural | quotient => exact .header (by decide +kernel) ends

/-- Additional ordinary declarations cannot introduce a family,
quotient or other primitive head, even after opening their levels. -/
def DirectSuffix (f : Key → N) (large : Bool) (xs : List Command) (old : Library N) :=
  ∀ ⦃i S⦄, (i,S) ∈ old →
    (i,S) ∈ after [] (article f large xs) ∨ ReadbackOrigins.Ends saysOperation S

theorem specialization (M : Places N) (D : Index N)
    {P : Name → Prop} {R : ReadbackScope.Reader N U P} {old : Library N}
    (ctx : ReadbackScope.State M U P env hs Γ R)
    (direct : DirectSuffix f large xs old)
    (seen : Path old hs h out) (stop : tag out ≠ some levelsOperation)
    (special : tag out ≠ some saysOperation) :
    ∃ e ∈ published xs, ∃ us : List VLevel, HeadDirectory.Good U us ∧ us.length = arity large e ∧
      h = spine env.universeAt (f (key e)) us ∧ tag out = some (terminal e) ∧
      Opens env.universeAt (inContext Ω (line f large e)) us.reverse out := by
  obtain ⟨a,S,us,there,wf,rfl,opened⟩ := ReadbackSpine.levels ctx seen
  have scheduled := (direct there).resolve_right (fun ending =>
    special ((IssuedVocabulary.terminal (ending.rename _) opened).now.resolve_left stop))
  obtain ⟨e,used,rfl,rfl⟩ := line_at scheduled
  obtain ⟨size,kind⟩ := ((line_depth M D f large e).move _).finished opened stop
  exact ⟨e,used,us,wf,List.length_reverse.symm.trans size,rfl,kind,opened⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
