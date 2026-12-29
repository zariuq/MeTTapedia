module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorHeads
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IssuedDirectory
public import Mettapedia.Languages.Lean.Spec.DisplayedRecursor
public import Mettapedia.Languages.Lean.Spec.SignatureSupport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Changing the recursor directory at publication

A declaration is prepared with an abstract target sort. The caller supplies only the universes licensed by its policy. The directory can be changed without affecting its type because the signature is independent of every recursor being introduced.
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

namespace RecursorScope

open CodedDerivations (Places)
open Files (Names)
open Ordinary (params)
open Lean4Lean (VLevel)
open _root_.Lean (Name)
open Spec Expr Revision
open MotiveSpecialization (target arguments)
open PublicPage (Page)
open PublicPage.Page (owner)
open PublicAnswers (familyScope record)
open IssuedDirectory (atOwner)
open SignatureSupport (recursors)
open CanonicalRecursion (display)

variable {N : Type} {M : Places N} {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}
    {Ω : List (Ty H Empty)} {src dst : Scope (Names N) Ω} {ns : List Name}

structure Outside (ns : List Name) (src dst : Scope (Names N) Ω) : Prop where
  locals : src.localAt = dst.localAt
  levels : src.universeAt = dst.universeAt
  constants : ∀ c, c ∉ ns → src.constantAt c = dst.constantAt c
  fields : src.recordAt = dst.recordAt
  literals : src.literalAt = dst.literalAt

theorem Outside.push (same : Outside ns src dst) : Outside ns src.push dst.push where
  locals := by simp only [Scope.push,same.locals]
  levels := by simp only [Scope.push,same.levels]
  constants c clean := by simp only [Scope.push,same.constants c clean]
  fields := by simp only [Scope.push,same.fields]
  literals := by simp only [Scope.push,same.literals]

set_option smartUnfolding true in
theorem Outside.write (same : Outside ns src dst) {e : Expr} (free : e.mentions ns = false) :
    src.write e = dst.write e := by
  induction e generalizing Ω with
  | bvar => rw [Scope.write,Scope.write,same.locals]
  | sort => rw [Scope.write,Scope.write,same.levels]
  | lit => rw [Scope.write,Scope.write,same.literals]
  | const c us =>
    rw [mentions,any_nameEqB] at free
    have clean : c ∉ ns := fun h => Bool.false_ne_true (free.symm.trans (List.contains_iff_mem.mpr h))
    rw [Scope.write,Scope.write,same.constants c clean]
  | proj _ _ _ ih => rw [Scope.write,Scope.write,same.fields,ih same free]
  | app _ _ left right =>
    rw [mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write,Scope.write,left same free.1,right same free.2]
  | lam _ _ dom body | forallE _ _ dom body =>
    rw [mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write,Scope.write,dom same free.1,body same.push free.2]
  | letE _ _ _ dom val body =>
    simp only [mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write,Scope.write,dom same free.1.1,val same free.1.2,body same.push free.2]

variable (page : Page M t v r) (a : N) (u : VLevel) {i : Nat}

include page in
theorem distinct : (PublishedNames.names r.d).Nodup := by
  rw [PublishedNames.records page.input.shape]
  exact page.input.distinct

include page in
theorem prepared (args : ContainerParameters.Available r.d) :
    SignatureSupport.Input (recursors (display r.d)) (display r.d) := by
  have original := page.external
  have hidden : PublishedNames.names (display r.d) = PublishedNames.names r.d := by
    rw [PublishedNames.names,PublishedNames.displayed_entries]
    rfl
  have owners : PublishedNames.Partition (display r.d) := by
    unfold PublishedNames.Partition
    rw [CanonicalRecursion.ntypes,CanonicalRecursion.container,CanonicalRecursion.norig]
    exact PublishedNames.partition page.input.header
  apply SignatureSupport.earlier (hidden.symm ▸ distinct page) owners
    (ContainerAuthority.displayed page.input.earlier) (ContainerParameters.displayed args)
  · rw [hidden]
    exact original.parameters
  · rw [hidden]
    intro t mem
    obtain ⟨prior,present,rfl⟩ := List.mem_map.mp mem
    exact (SignatureSupport.telescope.mp (original.indices prior present)).1
  · rw [hidden]
    exact (DisplayBlock.typed original).outside
  · rw [hidden]
    exact (DisplayBlock.typed original).returns

theorem clear (args : ContainerParameters.Available r.d) (inside : i < r.d.ntypes) :
    (PublicAnswers.signature page u i).mentions (recursors r.d) = false := by
  have fits := DisplayedRecursor.canonical r.d
  have earlier := SignatureSupport.excludes (prepared page args)
    (CanonicalRecursion.scope page.input.header.scope) fits page.policy
    (show i < (display r.d).ntypes by rwa [CanonicalRecursion.ntypes])
    (arguments (display r.d) page.policy u)
  unfold recursors at earlier
  rw [CanonicalRecursion.ntypes,CanonicalRecursion.recursor] at earlier
  exact earlier

noncomputable section

/-- After publication the target universe comes from the actual
arguments. Inside the generic type there is no recursive call. -/
def issued : Scope (Names N) (params r.d.uvars) :=
  { familyScope page a .zero with
    constantAt := fun c ls =>
      match BlockNames.find c (PublishedNames.entries r.d) with
      | some (.recursor j) =>
        (atOwner (.family r.d (distinct page) page.policy) M r.d.uvars a
          (.part (.recursor j)) ls).getD (page.src.constantAt c ls)
      | _ => (familyScope page a .zero).constantAt c ls }

theorem called (inside : i < r.d.ntypes) :
    (issued page a).constantAt (r.d.recNameOf i) (arguments r.d page.policy u) =
      record page a u i := by
  simp only [issued,PublishedNames.recursor_at (distinct page) inside]
  have ok := IssuedDirectory.family (distinct page) page.policy M r.d.uvars a
    (VLevel.params r.d.uvars) u (.recursor i)
  change atOwner _ _ _ _ _ (arguments r.d page.policy u) = _ at ok
  rw [ok,Option.getD_some]
  unfold record PublicAnswers.destination
  rw [page.levels]
  rfl

theorem outside : Outside (recursors r.d) (familyScope page a u) (issued page a) where
  locals := rfl
  levels := rfl
  fields := rfl
  literals := rfl
  constants c clean := by
    funext ls
    simp only [issued,familyScope,MotiveInstance.actual,MotiveInstance.choose,PublishedNames.template]
    cases found : BlockNames.find c (PublishedNames.entries r.d) with
    | none => rfl
    | some role =>
      cases role with
      | member j => simp only [MotiveInstance.member,BlockEnvironment.denote]
      | ctor j k => simp only [MotiveInstance.constructor,BlockEnvironment.denote]
      | recursor j =>
        obtain ⟨inside,rfl⟩ := (PublishedNames.recursor_iff (distinct page)).mp found
        exact (clean (List.mem_map.mpr ⟨j,List.mem_range.mpr inside,rfl⟩)).elim

theorem signature (args : ContainerParameters.Available r.d) (inside : i < r.d.ntypes) :
    (issued page a).write (PublicAnswers.signature page u i) =
      (familyScope page a u).write (PublicAnswers.signature page u i) :=
  ((outside page a u).write (clear page u args inside)).symm

/-- Two distinct input lists cannot represent the same published
recursor at the same target. In particular swapping unequal universes
is observable even when both applications have the required length. -/
theorem faithful {ls ms : List VLevel} (left : HeadDirectory.Good r.d.uvars ls)
    (right : HeadDirectory.Good r.d.uvars ms)
    {h : T (Names N) (params r.d.uvars) UnseenValues.head}
    (seen : atOwner (.family r.d (distinct page) page.policy) M r.d.uvars a
      (.part (.recursor i)) ls = some h)
    (other : atOwner (.family r.d (distinct page) page.policy) M r.d.uvars a
      (.part (.recursor i)) ms = some h) : ls = ms :=
  (HeadDirectory.across (fun _ => rfl) left right seen other).2

end

end RecursorScope
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
