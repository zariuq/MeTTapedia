module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MinorSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AtMotive
import all Init.Data.Repr
import all Lean.Level

/-!
# The family selected by a motive

The positions of the members and the variables introduced for their
motives move together. Lookup uses the whole family applied to the
common parameters. A later method never occupies a motive slot.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace MotiveTable

open Elimination (under)
open ContainerInstance (shift substitute applyArgs)
open AppliedFamily (appAt field)
open UnseenValues (head const)
open InductiveAdmission (memberAt)
open ParametricSource (ParameterTerms)
open AtMotive (along)
open RecursorFacts (motive)
open Introductions (Clear)
open FamilyDependence (Root)
open FieldIndices.Scope (position)
open ConstructorLookup (pos)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

abbrev ArgsIn (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) :=
  List (T B Γ expr)

noncomputable section

def member (owner : T B Γ head) (i : Nat) := memberAt noSorts owner (position i)

def bare (i : Nat) : T B (head :: Γ) expr := const (member (.var .zero) i)

def former (i : Nat) (params : ArgsIn B Γ) : T B (head :: Γ) expr := along (bare i) params

def later (xs : ArgsIn B Γ) : ArgsIn B (expr :: Γ) := xs.map (fun x => under x)

end

variable {owner : T B Γ head} {params values : ArgsIn B Γ}

theorem root (i : Nat) (params : ArgsIn B Γ) : Root (former i params) :=
  Root.along_args (.member _) _

theorem member_unique {x y : T B Γ head} {i j : Nat}
    (eq : member x i = member y j) : x = y ∧ i = j := by
  have separate {k l : T B Γ pos}
      (same : memberAt noSorts x k = memberAt noSorts y l) : x = y ∧ k = l := by
    cases same
    exact ⟨rfl,rfl⟩
  obtain ⟨heads,places⟩ := separate eq
  refine ⟨heads,?_⟩
  clear eq
  induction i generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ => cases places
  | succ i ih =>
    cases j with
    | zero => cases places
    | succ j =>
      have inner {k l : T B Γ pos}
          (same : ConstructorLookup.following k = ConstructorLookup.following l) : k = l := by
        cases same; rfl
      exact congrArg Nat.succ (ih (inner places))

theorem bare_unique {i j : Nat} (eq : bare (B := B) (Γ := Γ) i = bare j) : i = j := by
  have heads {x y : T B (head :: Γ) head} (same : const x = const y) : x = y := by
    cases same; rfl
  exact (member_unique (heads eq)).2

theorem extend (i : Nat) (params xs : ArgsIn B Γ) :
    along (former i params) xs = former i (params ++ xs) := by
  simp [former,along,applyArgs]

/-- Every part of the application spine matters. In particular two
members with identical types cannot exchange motives. -/
theorem former_unique {i j : Nat} {xs ys : ArgsIn B Γ}
    (eq : former i xs = former j ys) : i = j ∧ xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys using List.reverseRecOn with
    | nil => exact ⟨bare_unique eq,rfl⟩
    | append_singleton ys a =>
      rw [former,former,AtMotive.last] at eq
      cases eq
  | append_singleton xs x ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      rw [former,AtMotive.last] at eq
      cases eq
    | append_singleton ys y =>
      rw [former,former,AtMotive.last,AtMotive.last] at eq
      obtain ⟨spine,last⟩ := AtMotive.app_injective eq
      obtain ⟨same,rfl⟩ := ih spine
      rw [AtMotive.shift_injective last]
      exact ⟨same,rfl⟩

theorem different {i j : Nat} (neq : i ≠ j) (xs ys : ArgsIn B Γ) :
    former i xs ≠ former j ys := fun same => neq (former_unique same).1

theorem after_member (owner : T B Γ head) (i : Nat) :
    under (member owner i) = member (under owner) i := by
  change memberAt noSorts (under owner) (under (position i)) = _
  unfold under weaken
  rw [FamilyIndices.position]
  rfl

theorem after_former (i : Nat) (params : ArgsIn B Γ) :
    reopenUnder expr (former i params) = former i (later params) := by
  induction params using List.reverseRecOn with
  | nil =>
    change const (memberAt noSorts (.var .zero) (reopenUnder expr (position i))) = _
    unfold reopenUnder
    rw [FamilyIndices.position]
    rfl
  | append_singleton ps a ih =>
    have next (xs : ArgsIn B Γ) (y : T B Γ expr) : former i (xs ++ [y]) =
        appAt noSorts (former i xs) (shift head y) := AtMotive.last _ _ _
    have laterAppend : later (ps ++ [a]) = later ps ++ [under a] := by simp [later]
    rw [next,laterAppend]
    change appAt noSorts (reopenUnder expr (former i ps)) (reopenUnder expr (shift head a)) = _
    rw [ih,MinorSteps.outer]
    exact (AtMotive.last _ _ _).symm

/-- The order here is the order of declaration, which is the reverse
of de Bruijn position after the last binder. -/
inductive Accounts (owner : T B Γ head) (params values : ArgsIn B Γ) : J B Γ → Prop
  | other {j} : Clear (judgment% "motive") j → Accounts owner params values j
  | entry (i : Nat) (t s : T B Γ expr) {p : T B Γ expr} :
      values[i]? = some p →
        Accounts owner params values (motive (member owner i) t (former i params) s p)

structure Table (hs : Facts Judged B Γ) (owner : T B Γ head) (params values : ArgsIn B Γ) : Prop where
  roles : RecursorFacts.Scoped hs
  sound : ∀ a ∈ hs, Accounts owner params values a
  total : ∀ i p, values[i]? = some p →
    ∃ t s, motive (member owner i) t (former i params) s p ∈ hs

theorem Table.empty (roles : RecursorFacts.Scoped hs)
    (start : ∀ a ∈ hs, Clear (judgment% "motive") a) : Table hs owner params [] :=
  ⟨roles,fun a m => .other (start a m),fun i p h => by simp at h⟩

theorem Accounts.exposes {d t f s p} (recorded : Accounts owner params values (motive d t f s p)) :
    ∃ i, values[i]? = some p ∧ d = member owner i ∧ f = former i params := by
  cases recorded with
  | other no => exact (no rfl).elim
  | entry i _ _ here => exact ⟨i,here,rfl,rfl⟩


open RecursorFacts (raiseFact fresh method)

theorem later_entry (owner : T B Γ head) (i : Nat) (params : ArgsIn B Γ) (t s p : T B Γ expr) :
    raiseFact (motive (member owner i) t (former i params) s p) =
      motive (member (under owner) i) (under t) (former i (later params)) (under s) (under p) := by
  rw [← after_member,← after_former]
  rfl

theorem Accounts.weaken {a : J B Γ} (known : Accounts owner params values a) :
    Accounts (under owner) (later params) (later values) (raiseFact a) := by
  cases known with
  | other clear => exact .other clear
  | entry i t s found =>
    rw [later_entry]
    exact .entry i _ _ (by simp [later,found])

theorem Table.weaken (tab : Table hs owner params values) :
    Table (FamilyFormation.below expr hs) (under owner) (later params) (later values) := by
  refine ⟨tab.roles.weaken,?_,?_⟩
  · intro j mem
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp mem
    exact (tab.sound a prior).weaken
  · intro i p hit
    rw [later,List.getElem?_map,Option.map_eq_some_iff] at hit
    obtain ⟨q,prior,rfl⟩ := hit
    obtain ⟨t,s,known⟩ := tab.total i q prior
    exact ⟨under t,under s,List.mem_map.mpr ⟨_,known,later_entry _ _ _ _ _ _⟩⟩

theorem Accounts.append {a : J B Γ} (known : Accounts owner params values a)
    (tail : ArgsIn B Γ) : Accounts owner params (values ++ tail) a := by
  cases known with
  | other clear => exact .other clear
  | entry i t s found =>
    have inside : i < values.length := by
      by_contra outside
      rw [List.getElem?_eq_none (by omega)] at found
      contradiction
    exact .entry i t s (by rw [List.getElem?_append_left inside,found])

/-- Introduce exactly the next motive. A nested auxiliary goes
through this same transition without gaining a public name. -/
theorem Table.add (tab : Table hs owner params values) (t s : T B Γ expr) :
    let i := values.length
    let j := motive (under (member owner i)) (under t) (reopenUnder expr (former i params))
      (under s) (.var .zero)
    Table (j :: FamilyFormation.below expr hs) (under owner) (later params)
      (later values ++ [.var .zero]) := by
  refine ⟨tab.roles.bind_motive _ _ _ _,?_,?_⟩
  · intro j mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · rw [after_member,after_former]
      exact .entry _ _ _ (by simp [later])
    · exact (tab.weaken.sound j earlier).append _
  · intro i p present
    by_cases earlier : i < (later values).length
    · rw [List.getElem?_append_left earlier] at present
      obtain ⟨a,b,known⟩ := tab.weaken.total i p present
      exact ⟨a,b,List.mem_cons_of_mem _ known⟩
    rw [List.getElem?_append_right (by omega)] at present
    cases gap : i - (later values).length with
    | zero =>
      rw [gap] at present
      cases present
      have index : i = values.length := by simp only [later,List.length_map] at *; omega
      subst i
      exact ⟨under t,under s,by rw [after_member,after_former]; exact List.mem_cons_self⟩
    | succ k =>
      rw [gap] at present
      simp at present

theorem Table.named (tab : Table hs owner params values) (d : T B Γ head) :
    Table (fresh d :: hs) owner params values := by
  refine ⟨tab.roles.introduce d,?_,?_⟩
  · intro j mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .other (by nofun)
    · exact tab.sound _ old
  · intro i p present
    obtain ⟨a,b,known⟩ := tab.total i p present
    exact ⟨a,b,List.mem_cons_of_mem _ known⟩

theorem Table.method (tab : Table hs owner params values) (c : T B Γ head)
    (f : T B (head :: Γ) expr) (d b : T B Γ expr) :
    Table (RecursorFacts.method (under c) (reopenUnder expr f) (under d) (under b) (.var .zero) ::
        FamilyFormation.below expr hs) (under owner) (later params) (later values) := by
  refine ⟨tab.roles.bind_method c f d b,?_,?_⟩
  · intro j mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .other (by nofun)
    · exact tab.weaken.sound _ old
  · intro i p present
    obtain ⟨a,u,known⟩ := tab.weaken.total i p present
    exact ⟨a,u,List.mem_cons_of_mem _ known⟩

variable [DecidableEq V] (external : FamilyDependence.External A) (active : FamilyDependence.Local hs)
  (tab : Table hs owner params values)

omit [DecidableEq V] in
theorem Table.context (ok : Table hs owner params values)
    (clean : FamilyDependence.External A) (visible : FamilyDependence.Local hs)
    {i : Nat} {p : T B Γ expr} (indexed : values[i]? = some p) :
    RecursiveArguments.Context A hs (member owner i) p (former i params) :=
  ⟨clean,fun _ m => ⟨(visible _ m).1,(visible _ m).2.1⟩,ok.roles,ok.total _ _ indexed,
    (root i params).headed⟩

include external active tab

/-- Neither the family nor the slot is an input to this lookup.
The complete application spine determines both, together with the
exact argument list applied to the motive. -/
theorem select (i : Nat) (xs : ArgsIn B Γ) {d p f} :
    From A ⟨Γ,hs,AtMotive.ask (along (former i params) xs) d p f⟩ ↔
      d = member owner i ∧ values[i]? = some p ∧ f = along (.var .zero) xs := by
  constructor
  · intro step
    obtain ⟨_,_,_,ys,mem,eq,rfl⟩ := (AtMotive.iff_spine
      (fun a h => (external a h).2.1) (fun a h => (active a h).2.1)
      (fun a h => (external a h).2.2) _ _ _ _).mp step
    obtain ⟨j,entry,rfl,rfl⟩ := (tab.sound _ mem).exposes
    rw [extend,extend] at eq
    obtain ⟨rfl,same⟩ := former_unique eq
    cases List.append_cancel_left same
    exact ⟨rfl,entry,rfl⟩
  · rintro ⟨rfl,known,rfl⟩
    obtain ⟨_,_,mem⟩ := tab.total _ _ known
    exact AtMotive.use_motive mem xs


open Determined (Telescope)
open RecursiveOccurrences (ask)
open RecursiveArguments (family)

/-- Read back the selected member through every argument of a
possibly higher-order recursive field. -/
theorem selected (i : Nat) (ts : Telescope B Γ)
    {a d p e v} (step : From A ⟨Γ,hs,ask (family ts (former i params)) a d p e v⟩) :
    d = member owner i ∧ values[i]? = some p := by
  induction ts with
  | result args =>
    change From A ⟨_,_,ask (along (former i params) args) a d p e v⟩ at step
    rw [RecursiveOccurrences.recovers_iff (fun a h => (external a h).1)
      (fun a h => (active a h).1)] at step
    generalize eq : along (former i params) args = f at step
    cases step with
    | first _ hit =>
      rw [← eq] at hit
      obtain ⟨which,slot,_⟩ := (select external active tab i args).mp hit
      exact ⟨which,slot⟩
    | more => exact (((root i params).along_args args).headed.distinct eq).elim
  | add w rest ih =>
    rw [RecursiveOccurrences.recovers_iff (fun a h => (external a h).1)
      (fun a h => (active a h).1)] at step
    rw [family,after_former] at step
    generalize eq : field (shift head w) (swapFirst (family rest (former i (later params)))) = f at step
    cases step with
    | first _ hit =>
      exact ((FamilyDependence.at_family external active hit).headed.distinct eq.symm).elim
    | more _ _ _ _ hit =>
      have same := RecursiveOccurrences.unchanged (RecursiveOccurrences.product_injective eq).2
      rw [← same] at hit
      obtain ⟨which,slot⟩ := ih active.weaken tab.weaken hit
      rw [← after_member] at which
      rw [later,List.getElem?_map,Option.map_eq_some_iff] at slot
      obtain ⟨x,prior,equal⟩ := slot
      have actual : x = p := AtMotive.shift_injective equal
      rw [actual] at prior
      exact ⟨rename_injective (Strengthener.ofWeaken (ParameterTerms Terms B) expr) which,prior⟩

theorem missing {i : Nat} (noneHere : values[i]? = none) (ts : Telescope B Γ) {a d p e v} :
    ¬ From A ⟨Γ,hs,ask (family ts (former i params)) a d p e v⟩ := by
  intro step
  cases noneHere.symm.trans (selected external active tab i ts step).2


section Positions
omit [DecidableEq V] external active tab
open FieldIndices (Scope)
open Mettapedia.Languages.Lean

/-- Count fields and methods above the motives separately. -/
def Positions (env : Scope B Γ) (above : Nat) (values : ArgsIn B Γ) :=
  ∀ ⦃i p⦄, values[i]? = some p →
    env.write (.bvar (above + (values.length - 1 - i))) = some p

variable {env : Scope B Γ} {above : Nat}

theorem Positions.start : Positions env 0 [] := by
  intro i p h
  simp at h

theorem Positions.push (layout : Positions env above values) :
    Positions env.push (above+1) (later values) := by
  intro i p found
  rw [later,List.getElem?_map,Option.map_eq_some_iff] at found
  obtain ⟨q,prior,rfl⟩ := found
  have written := layout prior
  rw [Scope.write] at written
  simp only [later,List.length_map, Nat.add_right_comm above 1]
  change (env.localAt (above + (values.length - 1 - i))).map (fun x => under x) = _
  rw [written]
  rfl

theorem Positions.add (layout : Positions env 0 values) :
    Positions env.push 0 (later values ++ [.var .zero]) := by
  intro i p found
  by_cases earlier : i < values.length
  · have prior := List.getElem?_append_left (l₂ := [(.var .zero : T B (expr :: Γ) expr)])
      (l₁ := later values) (i := i) (by simpa [later] using earlier)
    rw [prior] at found
    have old := layout.push found
    rw [List.length_append,List.length_singleton]
    have size : (later values).length = values.length := by simp [later]
    rw [show 0 + ((later values).length + 1 - 1 - i) =
      0 + 1 + ((later values).length - 1 - i) by omega]
    exact old
  · rw [List.getElem?_append_right (by simp only [later,List.length_map]; omega)] at found
    simp only [later,List.length_map] at found
    cases gap : i - values.length with
    | zero =>
      rw [gap] at found
      cases found
      simp only [List.length_append,later,List.length_map,List.length_singleton]
      rw [show 0 + (values.length + 1 - 1 - i) = 0 by omega]
      rfl
    | succ k => simp [gap] at found

theorem Positions.fields (layout : Positions env above values)
    {i : Nat} (inside : i < values.length) :
    ∃ p, values[i]? = some p ∧ env.write (.bvar (above + (values.length - 1 - i))) = some p :=
  ⟨_,List.getElem?_eq_getElem inside,layout (List.getElem?_eq_getElem inside)⟩

theorem Positions.no_alias (layout : Positions env above values)
    {i j : Nat} {p q : T B Γ expr} (one : values[i]? = some p) (two : values[j]? = some q)
    (apart : p ≠ q) :
    env.write (.bvar (above + (values.length - 1 - i))) ≠
      env.write (.bvar (above + (values.length - 1 - j))) := by
  rw [layout one,layout two]
  exact fun eq => apart (Option.some.inj eq)

end Positions

end MotiveTable
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
