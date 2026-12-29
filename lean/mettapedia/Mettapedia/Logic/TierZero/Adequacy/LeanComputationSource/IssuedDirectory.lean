module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclaringNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLicence
public import Mettapedia.Languages.Lean.Spec.PublicRoles
import all Init.Data.Repr
import all Lean.Level

/-!
# Owners for a mixed library

The first public type owns the declaration. Constructor ordinals are paired with member positions. Auxiliary recursors have public addresses even when the copied types have none.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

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

namespace IssuedDirectory

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations (Places)
open Files (Names)
open Ordinary (params)
open HeadDirectory (Address Arrangement Site Target)
open PublicDirectory (Book Shared Has)
open DeclaringNames (Assigned Compatible)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Revision
open _root_.Lean (Name)
open Lean4Lean (VLevel)

inductive Owner : Name → Type
  | plain (c : Name) : Owner c
  | family (d : InductDecl) (distinct : (PublishedNames.names d).Nodup)
      (policy : Recursors.Policy) : Owner (d.typeName 0)
  | quotient : Owner quotName

variable {N : Type} {c n : Name} {s : Site}

def quotRole (n : Name) : Option Site :=
  if n = quotName then some (.part (.member 0))
  else if n = quotMkName then some (.part (.ctor 0 0))
  else if n = quotLiftName then some (.part (.recursor 0))
  else if n = quotIndName then some .quotientInduction
  else none

def Owner.select : Owner c → Name → Option Site
  | .plain _, _ => none
  | .family d _ _, n => (BlockNames.find n (PublishedNames.entries d)).map Site.part
  | .quotient, n => quotRole n

def Owner.resolve : Owner c → Site → Option Name
  | _, .ordinary => some c
  | .family d _ _, .part r => PublicRoles.resolve d r
  | .quotient, .part (.member 0) => some quotName
  | .quotient, .part (.ctor 0 0) => some quotMkName
  | .quotient, .part (.recursor 0) => some quotLiftName
  | .quotient, .quotientInduction => some quotIndName
  | _, _ => none

def Owner.mode : Owner c → Nat → Target
  | .family _ _ policy, _ => if policy.large then .first else .fixed
  | .quotient, 0 => .second
  | _, _ => .fixed

theorem Owner.selected (o : Owner c) (found : o.select n = some s) : o.resolve s = some n := by
  cases o with
  | plain => cases found
  | family d distinct _ =>
    obtain ⟨r,h,rfl⟩ := Option.map_eq_some_iff.mp found
    exact (PublicRoles.inverse distinct).mpr h
  | quotient =>
    rw [select,quotRole] at found
    split at found
    · subst n; cases found; rfl
    split at found
    · subst n; cases found; rfl
    split at found
    · subst n; cases found; rfl
    split at found
    · subst n; cases found; rfl
    cases found

/-- Position zero also spells the owner's name. A fallback reference
without a field directory therefore cannot collide with a different
first member. -/
theorem Owner.primary (o : Owner c) (found : o.select n = some (.part (.member 0))) : c = n := by
  cases o with
  | plain => cases found
  | family d distinct _ =>
    obtain ⟨r,h,eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact ((PublishedNames.member_iff distinct).mp h).2
  | quotient => exact Option.some.inj (Owner.selected .quotient found)

abbrev Registry (refer : N → Name) := ∀ i, Owner (refer i)

/-- The table of raw names and the candidate publication per name
are distinct. A candidate is used only if the publication owns that
exact name. A name outside the table can still be mentioned in a
request, but that gives no typing judgment. -/
structure Routing (N : Type) where
  raw : Name → N
  locate : Name → N
  numbers : N
  texts : N

variable {refer : N → Name} (R : Registry refer) (D : Routing N)

def address (n : Name) : Address N :=
  match (R (D.locate n)).select n with
  | some site => (D.locate n,site)
  | none => (D.raw n,.ordinary)

def places (n : Name) : N × Nat :=
  match (R (D.locate n)).select n with
  | some (.part (.member j)) => (D.locate n,j)
  | _ => (D.raw n,0)

def book : Book N where
  names := ⟨D.raw,places R D,D.numbers,D.texts⟩
  address := address R D
  target i := (R i).mode

def spell (a : Address N) := (R a.1).resolve a.2

def field (a : N × Nat) :=
  if a.2 = 0 then some (refer a.1) else (R a.1).resolve (.part (.member a.2))

theorem label {a : Address N} (used : Assigned D.raw refer n) (has : Has (book R D) n a) :
    spell R a = some n := by
  have raw : spell R (D.raw n,.ordinary) = some n := by
    change some (refer (D.raw n)) = _
    rw [used]
  rcases has with eq | eq
  · rw [← eq]
    change spell R (address R D n) = _
    rw [address]
    split
    · exact Owner.selected _ (by assumption)
    · exact raw
  · rw [← eq]; exact raw

theorem projection (used : Assigned D.raw refer n) : field R (places R D n) = some n := by
  rw [places]
  split
  · rename_i j result
    cases j with
    | zero => exact congrArg some (Owner.primary _ result)
    | succ => exact Owner.selected _ result
  · exact congrArg some used

theorem share (E : Routing N) :
    Shared (Assigned D.raw refer) (Assigned E.raw refer) (book R D) (book R E) where
  label _ _ _ a b x y := Option.some.inj ((label R D a x).symm.trans (label R E b y))
  target _ _ _ _ _ _ _ := rfl
  field c d a b eq := by
    change places R D c = places R E d at eq
    exact Option.some.inj ((projection R D a).symm.trans
      ((congrArg (field R) eq).trans (projection R E b)))


theorem original {D E : Routing N} {U : Nat}
    {x y : Expr} {w : T (Names N) (params U) expr} {M : Places N}
    (left : x.LevelWF U) (right : y.LevelWF U)
    (first : x.NamesIn (Assigned D.raw refer)) (second : y.NamesIn (Assigned E.raw refer))
    (a : ((book R D).scope M U).write x = some w)
    (b : ((book R E).scope M U).write y = some w) : x = y :=
  PublicDirectory.original (share R D E) left right first second a b

theorem changed_arguments {U : Nat} {ls ms : List VLevel} (M : Places N)
    (known : Assigned D.raw refer n) (left : HeadDirectory.Good U ls)
    (right : HeadDirectory.Good U ms) (different : ls ≠ ms) :
    (book R D).atName M U n ls ≠ (book R D).atName M U n ms := by
  intro collapse
  exact different ((share R D D).constant known known left right collapse).2

theorem compatible (M : Places N) (E : Routing N) :
    Compatible ((book R D).scope M) ((book R E).scope M) D.raw E.raw refer refer :=
  DeclaringNames.books M (share R D E)

theorem same_file [DecidableEq N] {p : Articles.Policy} {ss : OriginalArticle.Steps N p}
    {cs ds : List ConstInfo} {E : Routing N} {M : Places N}
    (left : ArticleEncoding.File ((book R D).scope M) D.raw refer p ss cs)
    (right : ArticleEncoding.File ((book R E).scope M) E.raw refer p ss ds) :
    cs = ds := DeclaringNames.received M (share R D E) left right (fun _ _ => rfl)

/-- The selected role is used whenever it has the required universe
arguments. With a missing argument the reader keeps the raw name. -/
theorem selected {s : Site} (M : Places N) (U : Nat) (ls : List VLevel)
    (found : (R (D.locate n)).select n = some s) :
    (book R D).atName M U n ls =
      (HeadDirectory.render M U (book R D).target (D.locate n,s) ls).getD
        (HeadLevels.spine (LevelFacts.read M U) (D.raw n) ls) := by
  have here : (book R D).address n = (D.locate n,s) := by
    change address R D n = _
    rw [address,found]
  rw [Book.atName,here]
  rfl



section
variable {d : InductDecl} {U : Nat}

/-- A checked block registers exactly the members, constructor slots
and recursors in the original records, including auxiliary recursors. -/
theorem records {v : Revision} {r : Revision.Layout.Request} (matched : r.Matches v)
    (unique : (r.records.map ConstInfo.name).Nodup) (policy : Recursors.Policy) :
    let distinct : (PublishedNames.names r.d).Nodup := (PublishedNames.records matched).symm ▸ unique
    (∃ site, (Owner.family r.d distinct policy).select n = some site) ↔
      n ∈ r.records.map ConstInfo.name := by
  intro distinct
  rw [← PublicRoles.all_records matched unique]
  constructor
  · rintro ⟨site,seen⟩
    obtain ⟨role,h,_⟩ := Option.map_eq_some_iff.mp seen
    exact ⟨role,(PublicRoles.inverse distinct).mpr h⟩
  · rintro ⟨role,h⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨role,(PublicRoles.inverse distinct).mp h,rfl⟩⟩

noncomputable def atOwner (o : Owner c) (M : Places N) (U : Nat)
    (i : N) (site : Site) (us : List VLevel) :=
  HeadDirectory.render M U (fun _ => o.mode) (i,site) us

theorem read (M : Places N) (U : Nat) (ls : List VLevel)
    (found : (R (D.locate n)).select n = some s)
    {h : T (Names N) (params U) UnseenValues.head}
    (spelled : atOwner (R (D.locate n)) M U (D.locate n) s ls = some h) :
    ((book R D).scope M U).constantAt n ls = h := by
  change (book R D).atName M U n ls = _
  rw [selected R D M U ls found]
  have same : HeadDirectory.order (book R D).target (D.locate n) s =
      HeadDirectory.order (fun _ => (R (D.locate n)).mode) (D.locate n) s := by
    cases s with
    | ordinary | quotientInduction => rfl
    | part r => cases r <;> rfl
  change (HeadDirectory.render _ _ _ _ _).getD _ = h
  unfold HeadDirectory.render
  simp only [same]
  exact congrArg (fun z => z.getD (HeadLevels.spine (LevelFacts.read M U) (D.raw n) ls)) spelled

open HeadLevels (spine)
open QuotientMembers (member constructorOf recursor)

def arguments (policy : Recursors.Policy) (us : List VLevel) (l : VLevel) : List VLevel :=
  if policy.large then l::us else us

/-- Agreement with the interpretation used in the recursor type and
equation proofs. The motive follows its revision's policy. -/
theorem family (distinct : (PublishedNames.names d).Nodup) (policy : Recursors.Policy)
    (M : Places N) (U : Nat)
    (i : N) (ls : List VLevel) (l : VLevel) (r : BlockNames.Role) :
    let us := match r with
      | .recursor _ => arguments policy ls l
      | _ => ls
    atOwner (.family d distinct policy) M U i (.part r) us =
      some (BlockEnvironment.denote (spine (LevelFacts.read M U) i ls)
        (LevelFacts.read M U (MotiveSpecialization.target policy l)) r) := by
  cases r with
  | member | ctor => rfl
  | recursor j =>
    by_cases large : policy.large
    · simp only [atOwner,arguments,MotiveSpecialization.target,HeadDirectory.render,HeadDirectory.order,
        Owner.mode,large,ite_true]
      rfl
    · simp only [atOwner,arguments,MotiveSpecialization.target,HeadDirectory.render,HeadDirectory.order,
        Owner.mode,ite_eq_right large]
      rfl

theorem lift (M : Places N) (U : Nat) (i : N) (l m : VLevel) :
    atOwner .quotient M U i (.part (.recursor 0)) [l,m] =
      some (QuotientMembers.liftHead (spine (LevelFacts.read M U) i [l]) (LevelFacts.read M U m)) :=
  rfl

theorem induction_head (M : Places N) (U : Nat) (i : N) (l : VLevel) :
    atOwner .quotient M U i .quotientInduction [l] =
      some (QuotientMembers.indHead (spine (LevelFacts.read M U) i [l])) :=
  rfl

theorem missing_target (M : Places N) (U : Nat) (i : N) (l : VLevel) :
    atOwner .quotient M U i (.part (.recursor 0)) [l] = none := rfl

theorem switched (M : Places N) (i : N) {l m : VLevel} (left : l.WF U) (right : m.WF U)
    (different : l ≠ m) :
    atOwner .quotient M U i (.part (.recursor 0)) [l,m] ≠
      atOwner .quotient M U i (.part (.recursor 0)) [m,l] := by
  rw [lift,lift]
  intro eq
  have wrong := (HeadDirectory.recursor_parts (Option.some.inj eq)).2
  exact different (HeadDirectory.levels M left right wrong.symm)

end

end IssuedDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
