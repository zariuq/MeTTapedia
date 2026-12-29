module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSlots

/-!
# Locating the marker of an instantiated public record

The argument list consumed by the container rule must match the
parameter telescope exactly. Once a row has been selected, its
permission comes from the declaration at that precise member number.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation.WrittenOut (T noSorts)
open UnseenValues (head)
open RecursorSubstitution (Map apply)
open Files (Names)
open FieldIndices (Scope)
open Spec

open Spec.Revision
open Spec.Revision.Layout (Request)
open ScopedConstructors (Owners Width)
open FieldIndices.Scope (position)
open Elimination (block paramAt)
open UnseenValues (expr)
open SelectedSpine (TermAt)
open ConstructorLookup (Row tableOfRows)
open CodedDerivations (Places)
open PublicPage (Page)

namespace PublicSlots

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl} {src : Scope (Names N) Γ}
    {ns : Owners Γ} {j n : Nat} {mark : Nat → Option Bool} {ps : List Expr}
    {b : T (Names N) Γ block} {rs : List (Row (Names N) Γ)} {t : Theory} {r : Request}
    {M : Places N}

open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (Library)
open Files (Issued)
open Ordinary (From)
open ContextualAssumptions (Locals)
open ContainerInstance (Consumes)
open ConstructorLookup (first pos seqTy eta marker ctor flag done)
open CodedDerivations

variable {xs : List (TermAt N Δ)} {h : T (Names N) Δ head} {p : T (Names N) (head :: Δ) expr}
    {rest : T (Names N) Δ block} {cs z : T (Names N) Δ seqTy} {k : T (Names N) Δ pos}
    {w : T (Names N) Δ eta} {v : TermAt N Δ} {hs : Facts Judged (Names N) Δ} {old : Library N}

theorem consumed (plain : d.norig = d.ntypes) (bound : d.Scoped)
    (width : Width src n) (enough : n + ps.length = d.nparams)
    (read : NestedOpening.write d mark d.types src ps = some b)
    (σ : Map (Names N) Γ Δ) (supplied : Consumes (apply σ b) xs rest)
    (opened : RecordOpening.Opens h p first rest cs) :
    xs.length = ps.length ∧
      ∃ rs, cs = tableOfRows rs ∧ rs.length = d.ntypes ∧ Labels mark rs := by
  induction ps generalizing Γ n xs with
  | nil =>
    have size : n = d.nparams := enough
    rw [size] at width
    obtain ⟨_,ready⟩ := formers plain bound width (ns := []) rfl (Nat.zero_add _) read
    obtain ⟨_,rs,_,chosen,_,lengths,labels⟩ := ready σ h p
    cases xs with
    | nil =>
      change apply σ b = rest at supplied
      rw [← supplied] at opened
      have countRows : rs.length = d.ntypes := by
        simpa only [List.length_map,count] using congrArg List.length lengths
      exact ⟨rfl,rs,opened.unique chosen,countRows,labels⟩
    | cons x xs =>
      obtain ⟨a,body,eq,_⟩ := supplied
      exact (chosen.saturated a body eq).elim
  | cons arg ps ih =>
    rw [NestedOpening.write] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨a,_,tail,more,rfl⟩ := read
    change Consumes (paramAt noSorts (apply σ a) (apply (RecursorSubstitution.push σ) tail)) xs rest at supplied
    cases xs with
    | nil => exact (opened.saturated _ _ (Eq.symm supplied)).elim
    | cons x xs =>
      obtain ⟨_,_,eq,next⟩ := supplied
      cases eq
      rw [RecursorSubstitution.instantiate] at next
      rw [List.length_cons] at enough
      obtain ⟨length,rows⟩ := ih width.push (by omega) more _ next
      exact ⟨congrArg Nat.succ length,rows⟩

theorem marked (M : Places N) (locals : Locals hs) {rows : List (Row (Names N) Δ)}
    (labels : Labels mark rows)
    (hit : From (Issued old)
      ⟨Δ,hs,ConstructorLookup.after k (tableOfRows rows) (marker w (ctor v z))⟩) :
    ∃ j, k = position j ∧ j < rows.length ∧ ∃ b, mark j = some b ∧ w = flag b := by
  obtain ⟨j,rfl⟩ := MemberBounds.after_position M locals hit
  obtain ⟨le,view⟩ := (RecordOpening.after_iff noParameters M MemberBounds.isolated
    (MemberBounds.clear locals) rows j _).mp hit
  have inside : j < rows.length := by
    refine Nat.lt_of_le_of_ne le ?_
    intro equal
    rw [equal,List.drop_length] at view
    cases view
  have atRow := List.getElem?_eq_getElem inside
  obtain ⟨⟨b,markAt,flagAt⟩,_⟩ := (RecordOpening.marked noParameters M MemberBounds.isolated
    (MemberBounds.clear locals) (tail := done) atRow w v).mp ⟨z,hit⟩
  exact ⟨j,rfl,inside,b,(labels atRow).symm.trans markAt,flagAt⟩

theorem recordAt (page : Page M t .v438 r) (direct : MemberReferences.Direct r.d)
    (locals : Locals hs) (σ : Map (Names N) (Ordinary.params r.d.uvars) Δ)
    (supplied : Consumes (apply σ page.text) xs rest)
    (opened : RecordOpening.Opens h p first rest cs)
    (hit : From (Issued old) ⟨Δ,hs,ConstructorLookup.after k cs (marker w (ctor v z))⟩) :
    xs.length = r.d.nparams ∧ ∃ j, k = position j ∧ j < r.d.ntypes ∧
      ∃ b, RowPermissions.marker r j = some b ∧ w = flag b := by
  have read := page.written
  rw [NestedDeclaration.text,DisplayedRecursor.fixed direct.canonical] at read
  obtain ⟨length,rows,rfl,size,labels⟩ := consumed direct.plain page.input.header.scope
    (PublicRecursion.width r page.src) (Nat.zero_add _) read σ supplied opened
  have found := marked M locals labels hit
  rw [size] at found
  exact ⟨length,found⟩

end
end PublicSlots
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
