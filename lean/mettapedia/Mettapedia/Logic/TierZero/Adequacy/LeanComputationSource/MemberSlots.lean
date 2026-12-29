module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberBounds
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Exact public ordinal ranges through parameter telescopes

Former selection stops before a nested type. Constructor selection
uses the actual rows, which can include copied groups. Each parameter
opens a fresh binder before either question is asked.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Path tag reached)
open UnseenValues (const primitive defined)
open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration typeOfAt recursorAt)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open ConstructorMember (ctorName)
open RecursorConclusions (demand)
open QuotientMembers (member quotientSchemeRaw classSortAt quotHead classHead liftHead indHead
  quotType classType liftType indType)

open FieldIndices.Scope (position)
open ConstructorLookup (first following nth after seqTy Row tableOfRows chosen)
open ConstructorLookup.Written (Skip Pick)
open RecordSources (rows)
open Elimination (paramAt whereAt formerAt)

namespace MemberBounds

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {h e : T (Names N) Ω head} {k i : T (Names N) Ω pos}
    {p : T (Names N) (head :: Ω) expr} {b : T (Names N) Ω block}
    {g z : T (Names N) Ω seqTy} {t : TermAt N Ω}

open BlockFormation (nestedAt)
open InductiveAdmission (memberAt)

inductive Formers (h : T (Names N) Ω head) (p : T (Names N) (head :: Ω) expr) :
    Nat → T (Names N) Ω block → List (TermAt N Ω) → Prop where
  | finish {j cs} : Formers h p j (whereAt noSorts cs) []
  | nested {j f A body} : Formers h p j (nestedAt noSorts f A body) []
  | next {j A body ts} :
      Formers h p (j+1) (substitute body (substitute p (memberAt noSorts h (position j)))) ts →
      Formers h p j (formerAt noSorts A body) (A::ts)

variable {j n : Nat} {ts : List (TermAt N Ω)}

theorem Formers.saturated (layout : Formers h p j b ts) (a : TermAt N Ω)
    (tail : T (Names N) (expr :: Ω) block) : b ≠ paramAt noSorts a tail := by
  intro eq
  subst b
  cases layout

theorem Formers.asked (layout : Formers h p j b ts) (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,FamilyMember.former h k (position j) p b t⟩ ↔
      ∃ offset, k = position (j+offset) ∧ ts[offset]? = some t := by
  induction layout generalizing k t with
  | finish | nested =>
    rw [former locals]
    constructor
    · intro step; cases step
    · rintro ⟨_,_,bad⟩; simp at bad
  | @next j A body ts tail ih =>
    rw [former locals]
    constructor
    · intro step
      cases step with
      | here => exact ⟨0,rfl,rfl⟩
      | later _ _ _ _ _ _ _ proof =>
        obtain ⟨off,eq,hit⟩ := ih.mp proof
        exact ⟨off+1,by rw [show j+(off+1) = j+1+off by omega]; exact eq,hit⟩
    · rintro ⟨_|off,rfl,hit⟩
      · obtain rfl := Option.some.inj hit
        exact .here _ _ _ _ _
      · exact .later _ _ _ _ _ _ _ ((ih (k := position (j+(off+1)))).mpr
          ⟨off,by rw [show j+(off+1) = j+1+off by omega],hit⟩)

theorem Formers.selected (layout : Formers h p 0 b ts) (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,FamilyMember.lookup h (memberAt noSorts h k) p b t⟩ ↔
      ∃ index, k = position index ∧ ts[index]? = some t := by
  rw [member locals]
  have selected := layout.asked (old := old) (k := k) (t := t) locals
  simp only [Nat.zero_add] at selected
  constructor
  · intro step
    cases step with
    | param => cases layout
    | typeAt _ _ _ _ _ read => exact selected.mp read
  · exact fun hit => .typeAt _ _ _ _ _ (selected.mpr hit)

/-- The lists of visible type formers and constructor counts are
read after supplying the head to each of the block's binders. -/
inductive Slots (N : Type) :
    {Δ : List (Ty H Empty)} → T (Names N) Δ head → T (Names N) (head :: Δ) expr →
      T (Names N) Δ block → Nat → List Nat → Prop where
  | opened {Δ : List (Ty H Empty)} {h : T (Names N) Δ head}
      {p : T (Names N) (head :: Δ) expr} {b : T (Names N) Δ block}
      {ts : List (TermAt N Δ)} {rs : List (Row (Names N) Δ)} :
      Formers h p 0 b ts → RecordOpening.Opens h p first b (tableOfRows rs) →
      Slots N h p b ts.length (rs.map (fun r => r.fields.length))
  | param {Δ : List (Ty H Empty)} {h : T (Names N) Δ head} {p : T (Names N) (head :: Δ) expr}
      {a : TermAt N Δ} {tail : T (Names N) (expr :: Δ) block} {count : Nat} {widths : List Nat} :
      Slots N (under h) (MethodInstances.supplied p) tail count widths →
      Slots N h p (paramAt noSorts a tail) count widths

theorem position_under (n : Nat) :
    under (position (B := Names N) (Ω := Ω) n) = position n :=
  FamilyIndices.position (fun _ x => .succ x) n

theorem position_before (eq : under k = position n) : k = position n :=
  ScopeReflection.cancel (eq.trans (position_under _).symm)

variable {widths : List Nat}

theorem Slots.former (slots : Slots N h p b n widths) (locals : Locals hs)
    (answer : From (Issued old) ⟨Ω,hs,FamilyMember.lookup h (memberAt noSorts h k) p b t⟩) :
    ∃ j, k = position j ∧ j < n := by
  induction slots with
  | opened typed _ =>
    obtain ⟨j,rfl,hit⟩ := (typed.selected locals).mp answer
    exact ⟨j,rfl,(List.getElem?_eq_some_iff.mp hit).choose⟩
  | param _ ih =>
    obtain ⟨_,_,proof⟩ := (parameter locals).mp answer
    obtain ⟨j,eq,lt⟩ := ih (k := under k) (locals.below expr) proof
    exact ⟨j,position_before eq,lt⟩

theorem Slots.constructorAt (M : Places N) (slots : Slots N h p b n widths) (locals : Locals hs)
    (answer : From (Issued old) ⟨Ω,hs,FamilyMember.lookup h (ctorName h k i) p b t⟩) :
    ∃ j l size, k = position j ∧ i = position l ∧ widths[j]? = some size ∧ l < size := by
  induction slots with
  | opened _ rows =>
    obtain ⟨j,l,r,rfl,rfl,row,hit⟩ := (constructor_iff M locals rows).mp answer
    exact ⟨j,l,r.fields.length,rfl,rfl,by rw [List.getElem?_map,row]; rfl,
      (List.getElem?_eq_some_iff.mp hit).choose⟩
  | param _ ih =>
    obtain ⟨_,_,proof⟩ := (parameter locals).mp answer
    obtain ⟨j,l,size,eq,ei,found,lt⟩ := ih (k := under k) (i := under i) (locals.below expr) proof
    exact ⟨j,l,size,position_before eq,position_before ei,found,lt⟩

theorem Slots.former_exists (slots : Slots N h p b n widths) (locals : Locals hs) (lt : j < n) :
    ∃ t, From (Issued old) ⟨Ω,hs,FamilyMember.lookup h (memberAt noSorts h (position j)) p b t⟩ := by
  induction slots with
  | @opened _ _ _ _ ts _ layout _ =>
    exact ⟨ts[j],(layout.selected locals).mpr ⟨j,rfl,List.getElem?_eq_getElem lt⟩⟩
  | @param _ _ _ a _ _ _ _ ih =>
    obtain ⟨u,proof⟩ := ih (locals.below expr) lt
    refine ⟨field a u,(parameter locals).mpr ⟨u,rfl,?_⟩⟩
    change From _ ⟨_,_,FamilyMember.lookup _ (memberAt noSorts _ (under (position j))) _ _ _⟩
    rw [position_under]
    exact proof

theorem Slots.constructor_exists (M : Places N) (slots : Slots N h p b n widths) (locals : Locals hs)
    {size l : Nat} (found : widths[j]? = some size) (lt : l < size) :
    ∃ t, From (Issued old) ⟨Ω,hs,FamilyMember.lookup h (ctorName h (position j) (position l)) p b t⟩ := by
  induction slots with
  | @opened _ _ _ _ _ rs _ rows =>
    rw [List.getElem?_map] at found
    obtain ⟨r,row,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨r.fields[l],(constructor_iff M locals rows).mpr ⟨j,l,r,rfl,rfl,row,List.getElem?_eq_getElem lt⟩⟩
  | @param _ _ _ a _ _ _ _ ih =>
    obtain ⟨u,proof⟩ := ih (locals.below expr) found
    refine ⟨field a u,(parameter locals).mpr ⟨u,rfl,?_⟩⟩
    change From _ ⟨_,_,FamilyMember.lookup _ (ctorName _ (under (position j)) (under (position l))) _ _ _⟩
    rw [position_under,position_under]
    exact proof

end
end MemberBounds
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
