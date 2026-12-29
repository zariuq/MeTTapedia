module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeReflection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientMembers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BlockEnvironment
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BinderOrder
public import Mettapedia.Languages.Lean.Spec.Versions.PublishedNames
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the arguments of a public head

The order of the declaration parameters is fixed by the file. A recursor can have a separate target universe. The position of that argument belongs to the public declaration.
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

namespace HeadDirectory

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open CodedDerivations (Places)
open Files (Names)
open Ordinary (params)
open UnseenValues (head declared atLevel)
open HeadLevels (fromOutside spine)
open Lean4Lean (VLevel)
open Spec.Revision.BlockNames (Role)
open FieldIndices.Scope (position)
open QuotientMembers (member constructorOf recursor inductionAt)

variable {N : Type} {M : Places N} {U : Nat}
    {Ω : List (Ty H Empty)} {l m : VLevel} {ls ms : List VLevel} {a b : N}

theorem levels (M : Places N) (left : l.WF U) (right : m.WF U)
    (same : LevelFacts.read M U l = LevelFacts.read M U m) : l = m := by
  apply LocalSyntax.universe_injective (n := 0)
  rw [← BinderOrder.level_read M left,← BinderOrder.level_read M right,same]

theorem symbol (eq : (constant a : T (Names N) Ω Articles.name) = constant b) : a = b := by
  cases eq
  rfl

abbrev Good (U : Nat) (ls : List VLevel) := ∀ l ∈ ls, l.WF U

theorem arguments (M : Places N) (left : Good U ls) (right : Good U ms)
    (eq : spine (LevelFacts.read M U) a ls = spine (LevelFacts.read M U) b ms) :
    a = b ∧ ls = ms := by
  have code := congrArg (HeaderContexts.atTerm M) eq
  rw [BinderOrder.spine M a left,BinderOrder.spine M b right] at code
  obtain ⟨same,rev⟩ := LocalSyntax.head_unique code
  exact ⟨M.injective same,List.reverse_injective rev⟩

theorem member_parts {f g : T (Names N) Ω head} {i j : Nat}
    (same : member f (position i) = member g (position j)) : f = g ∧ i = j := by
  have split {m n : T (Names N) Ω pos} (h : member f m = member g n) : f = g ∧ m = n := by
    cases h
    exact ⟨rfl,rfl⟩
  exact ⟨(split same).1,ProjectionTrace.positions (split same).2⟩

theorem ctor_parts {f g : T (Names N) Ω head} {i j : Nat}
    (same : constructorOf f (position i) = constructorOf g (position j)) : f = g ∧ i = j := by
  have split {m n : T (Names N) Ω pos} (h : constructorOf f m = constructorOf g n) :
      f = g ∧ m = n := by
    cases h
    exact ⟨rfl,rfl⟩
  exact ⟨(split same).1,ProjectionTrace.positions (split same).2⟩

theorem recursor_parts {f g : T (Names N) Ω head} {x y : T (Names N) Ω level}
    (same : recursor f x = recursor g y) : f = g ∧ x = y := by
  cases same
  exact ⟨rfl,rfl⟩

open BlockEnvironment (denote)

theorem role {f g : T (Names N) Ω head} {x y : T (Names N) Ω level} {r s : Role}
    (same : denote f x r = denote g y s) :
    f = g ∧ r = s ∧ (∀ j, r = .recursor j → x = y) := by
  cases r <;> cases s
  · obtain ⟨rfl,rfl⟩ := member_parts same
    exact ⟨rfl,rfl,by nofun⟩
  · cases same
  · cases same
  · cases same
  · obtain ⟨outer,rfl⟩ := ctor_parts same
    obtain ⟨rfl,rfl⟩ := member_parts outer
    exact ⟨rfl,rfl,by nofun⟩
  · cases same
  · cases same
  · cases same
  · obtain ⟨outer,levels⟩ := recursor_parts same
    obtain ⟨rfl,rfl⟩ := member_parts outer
    exact ⟨rfl,rfl,fun _ _ => levels⟩

/-- Only the result universe can be omitted from an eliminator.
It is always zero in the fixed case. Quotient lift has its motive
after its domain, whereas an ordinary large recursor has it first. -/
inductive Target
  | fixed
  | first
  | second
  deriving DecidableEq

def Target.split : Target → List VLevel → Option (List VLevel × VLevel)
  | .fixed, us => some (us,.zero)
  | .first, u::us => some (us,u)
  | .second, v::u::us => some (v::us,u)
  | _, _ => none

/-- Reassemble the list in the order of the declaration. Reject
a nonzero target at a fixed recursor and a lift without its domain. -/
def Target.restore : Target → List VLevel × VLevel → Option (List VLevel)
  | .fixed, (us,.zero) => some us
  | .first, (us,u) => some (u::us)
  | .second, (v::us,u) => some (v::u::us)
  | _, _ => none

theorem Target.restore_split {mode : Target} {us : List VLevel}
    (seen : mode.split ls = some (us,l)) : mode.restore (us,l) = some ls := by
  cases mode with
  | fixed => cases seen; rfl
  | first => cases ls <;> cases seen; rfl
  | second =>
    match ls with
    | [] | [_] => cases seen
    | _::_::_ => cases seen; rfl

theorem Target.split_restore {mode : Target} {us : List VLevel}
    (seen : mode.restore (us,l) = some ls) : mode.split ls = some (us,l) := by
  cases mode with
  | fixed => cases l <;> cases seen; rfl
  | first => cases seen; rfl
  | second => cases us <;> cases seen; rfl

theorem Target.unique {mode : Target} {us : List VLevel}
    (x : mode.split ls = some (us,l)) (y : mode.split ms = some (us,l)) : ls = ms :=
  Option.some.inj ((restore_split x).symm.trans (restore_split y))

theorem Target.good {mode : Target} {us : List VLevel}
    (wf : Good U ls) (out : mode.split ls = some (us,l)) : Good U us ∧ l.WF U := by
  cases mode with
  | fixed => cases out; exact ⟨wf,trivial⟩
  | first =>
    cases ls with
    | nil => cases out
    | cons => cases out; simp only [Good,List.forall_mem_cons] at wf; exact wf.symm
  | second =>
    match ls with
    | [] | [_] => cases out
    | _::_::_ =>
      cases out
      simp only [Good,List.forall_mem_cons] at wf ⊢
      exact ⟨⟨wf.1,wf.2.2⟩,wf.2.1⟩


inductive Site
  | ordinary
  | part (r : Role)
  | quotientInduction
  deriving DecidableEq

noncomputable section

def Site.finish (h : T (Names N) Ω head) (u : T (Names N) Ω level) :
    Site → T (Names N) Ω head
  | .ordinary => h
  | .part r => denote h u r
  | .quotientInduction => inductionAt noSorts (member h first)

abbrev call (M : Places N) (U : Nat) (i : N) (s : Site) (ls : List VLevel) (l : VLevel) :=
  Site.finish (spine (LevelFacts.read M U) i ls) (LevelFacts.read M U l) s

end

theorem bare (f : VLevel → T (Names N) Ω level) {us : List VLevel}
    {h : T (Names N) Ω head} {u : T (Names N) Ω level} {s : Site}
    (same : spine f a us = Site.finish h u s) : s = .ordinary := by
  unfold spine at same
  generalize eq : us.reverse = vs at same
  cases s with
  | ordinary => rfl
  | part role =>
    cases role <;> cases vs <;> cases same
  | quotientInduction => cases vs <;> cases same

theorem induction_parts {f g : T (Names N) Ω head}
    (same : inductionAt noSorts f = inductionAt noSorts g) : f = g := by
  cases same
  rfl

theorem positions {s s' : Site} (M : Places N) (left : Good U ls) (right : Good U ms)
    (same : call M U a s ls l = call M U b s' ms m) :
    a = b ∧ ls = ms ∧ s = s' ∧
      (∀ j, s = .part (.recursor j) → LevelFacts.read M U l = LevelFacts.read M U m) := by
  cases s with
  | ordinary =>
    have rightBare := bare (LevelFacts.read M U) (us := ls) (a := a)
      (s := s') (h := spine (LevelFacts.read M U) b ms) (u := LevelFacts.read M U m) same
    subst s'
    obtain ⟨eq,es⟩ := arguments M left right same
    exact ⟨eq,es,rfl,by nofun⟩
  | quotientInduction =>
    cases s' with
    | ordinary =>
      have bad := bare (LevelFacts.read M U) (us := ms) (a := b)
        (s := .quotientInduction) (h := spine (LevelFacts.read M U) a ls)
        (u := LevelFacts.read M U l) same.symm
      cases bad
    | part r => cases r <;> cases same
    | quotientInduction =>
      have both := induction_parts same
      have fix {f g : T (Names N) (params U) head} (eq : member f first = member g first) : f = g := by
        cases eq
        rfl
      obtain ⟨eq,es⟩ := arguments M left right (fix both)
      exact ⟨eq,es,rfl,by nofun⟩
  | part r =>
    cases s' with
    | ordinary =>
      have bad := bare (LevelFacts.read M U) (us := ms) (a := b)
        (s := .part r) (h := spine (LevelFacts.read M U) a ls)
        (u := LevelFacts.read M U l) same.symm
      cases bad
    | quotientInduction => cases r <;> cases same
    | part r' =>
      obtain ⟨headEq,rfl,used⟩ := role (r := r) (s := r') (f := spine (LevelFacts.read M U) a ls)
        (g := spine (LevelFacts.read M U) b ms) (x := LevelFacts.read M U l)
        (y := LevelFacts.read M U m) same
      obtain ⟨eq,es⟩ := arguments M left right headEq
      exact ⟨eq,es,rfl,fun _ h => used _ (Site.part.inj h)⟩


abbrev Arrangement (N : Type) := N → Nat → Target
abbrev Address (N : Type) := N × Site

def order (plan : Arrangement N) (a : N) : Site → Target
  | .part (.recursor j) => plan a j
  | _ => .fixed

noncomputable def render (M : Places N) (U : Nat) (plan : Arrangement N)
    (whereAt : Address N) (us : List VLevel) : Option (T (Names N) (params U) head) :=
  ((order plan whereAt.1 whereAt.2).split us).map fun pair =>
    call M U whereAt.1 whereAt.2 pair.1 pair.2

theorem across {atL atR : Address N} {plan other : Arrangement N}
    (shared : atL = atR → order plan atL.1 atL.2 = order other atR.1 atR.2)
    {h : T (Names N) (params U) head}
    (left : Good U ls) (right : Good U ms)
    (x : render M U plan atL ls = some h) (y : render M U other atR ms = some h) :
    atL = atR ∧ ls = ms := by
  obtain ⟨i,s⟩ := atL
  obtain ⟨j,r⟩ := atR
  obtain ⟨⟨us,u⟩,splitL,headL⟩ := Option.map_eq_some_iff.mp x
  obtain ⟨⟨vs,v⟩,splitR,headR⟩ := Option.map_eq_some_iff.mp y
  have xwf := Target.good left splitL
  have ywf := Target.good right splitR
  obtain ⟨rfl,rfl,rfl,own⟩ := positions (s := s) (s' := r) M xwf.1 ywf.1 (headL.trans headR.symm)
  have agree : order plan i s = order other i s := shared rfl
  change (order other i s).split ms = _ at splitR
  rw [← agree] at splitR
  refine ⟨rfl,?_⟩
  have targets : u = v := by
    by_cases recursor : ∃ n, s = .part (.recursor n)
    · obtain ⟨n,here⟩ := recursor
      exact levels M xwf.2 ywf.2 (own n here)
    · have fixed : order plan i s = .fixed := by
        cases s with
        | part part =>
          cases part with
          | recursor n => exact (recursor ⟨n,rfl⟩).elim
          | member | ctor => rfl
        | ordinary | quotientInduction => rfl
      change (order plan i s).split ls = _ at splitL
      rw [fixed,Target.split] at splitL splitR
      exact (congrArg Prod.snd (Option.some.inj splitL)).symm.trans (congrArg Prod.snd (Option.some.inj splitR))
  cases targets
  exact Target.unique splitL splitR

theorem decoded {atL atR : Address N} {plan : Arrangement N}
    {h : T (Names N) (params U) head}
    (left : Good U ls) (right : Good U ms)
    (x : render M U plan atL ls = some h) (y : render M U plan atR ms = some h) :
    atL = atR ∧ ls = ms :=
  across (fun eq => eq ▸ rfl) left right x y

theorem ordinary (M : Places N) (U : Nat) (plan : Arrangement N) (a : N) (ls : List VLevel) :
    render M U plan (a,.ordinary) ls = some (spine (LevelFacts.read M U) a ls) := rfl

/-- Without the declaration's arity convention the same written
recursor can be read with or without a target argument. -/
theorem ambiguous (M : Places N) (U : Nat) (a : N) (j : Nat) :
    let whereAt := (a,Site.part (.recursor j))
    (∃ h, render M U (fun _ _ => .fixed) whereAt [] = some h ∧
      render M U (fun _ _ => .first) whereAt [.zero] = some h) ∧
    render M U (fun _ _ => .first) whereAt [] = none :=
  ⟨⟨_,rfl,rfl⟩,rfl⟩

end HeadDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
