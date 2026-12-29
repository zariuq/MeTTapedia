module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RepeatedTail
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Constructor restoration under a nested family

The three lists are different observations. The first is a declaration
in the fresh local context, the second is its expansion, and the third
comes from the prior container. Field formation uses the fresh view.
The expansion has the container's actual constructor and a convertible
type. All three must agree on every row boundary.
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

namespace RepeatedRows
open ConstructorLookup (done stop)
open ConstructorFormation (endAt closeAt)
open FieldFormation (fields fieldsAt five)
open UnseenValues (sortAt convertAt convert)
open Introductions (Predicate ReadingOf)

def sites : List Nat := evaluated%
  (["RepeatedConstructor","RepeatedComplete","RepeatedDone"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V)
    (l : T B Γ level) (e : T B Γ elimination) (r s x : T B Γ seqTy) : J B Γ :=
  ⟨⟨.inl (judgment% "repeated"),τ⟩,
    .cons l (.cons e (.cons r (.cons s (.cons x .nil))))⟩

def rowAt (τ : Parameter [] → Ty H V) (c a : T B Γ expr) (r : T B Γ seqTy) : T B Γ seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Repeated"),τ⟩, rfl⟩) (.cons c (.cons a (.cons r .nil)))

abbrev ask (l : T B Γ level) (e : T B Γ elimination) (r s x : T B Γ seqTy) :=
  askAt noSorts l e r s x

abbrev row (c a : T B Γ expr) (r : T B Γ seqTy) := rowAt noSorts c a r

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def entry : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("b",expr),("B",expr),("c",expr),
    ("C",expr),("D",expr),("u",level),("R",seqTy),("S",seqTy),
    ("X",seqTy)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 11))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 11))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 11))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 11))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 11))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 11))) .nil
  let d : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 11))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (7 : Fin 11))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (8 : Fin 11))) .nil
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (9 : Fin 11))) .nil
  let x : T (unknowns E) [] seqTy := .op (.inr (.mk (10 : Fin 11))) .nil
  .mk [] E ([premise [] (fields t l e),premise [] (convert a d (sortAt noSorts u)),
    premise [] (ask l e r s x)],ask l e (row b t r) (row c d s) (row c a x))

def boundary : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("R",seqTy),("S",seqTy),("X",seqTy)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 5))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 5))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (2 : Fin 5))) .nil
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (3 : Fin 5))) .nil
  let x : T (unknowns E) [] seqTy := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (ask l e r s x)],ask l e (stop r) (stop s) (stop x))

def finish : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([],ask l e done done done)

abbrev allSites := [entry,boundary,finish]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem entry_use (θ : Given entry σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 11)
    let e : T B Γ elimination := kernel! θ (1 : Fin 11)
    let b : T B Γ expr := kernel! θ (2 : Fin 11)
    let t : T B Γ expr := kernel! θ (3 : Fin 11)
    let c : T B Γ expr := kernel! θ (4 : Fin 11)
    let a : T B Γ expr := kernel! θ (5 : Fin 11)
    let d : T B Γ expr := kernel! θ (6 : Fin 11)
    let u : T B Γ level := kernel! θ (7 : Fin 11)
    let r : T B Γ seqTy := kernel! θ (8 : Fin 11)
    let s : T B Γ seqTy := kernel! θ (9 : Fin 11)
    let x : T B Γ seqTy := kernel! θ (10 : Fin 11)
    Goes C D hs entry σ θ ↔
      (D ⟨Γ,hs,fields t l e⟩ ∧ D ⟨Γ,hs,convert a d (sortAt noSorts u)⟩ ∧
        D ⟨Γ,hs,ask l e r s x⟩ → D ⟨Γ,hs,ask l e (row b t r) (row c d s) (row c a x)⟩) := by
  intro l e b t c a d u r s x
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,fieldsAt (image σ) (written t) (written l) (written e)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written a) (written d)
      (sortAt (image σ) (written u))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written l) (written e)
      (written r) (written s) (written x)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq,
        written_eq,written_eq])
  · exact .trans (b := askAt (image σ) (written l) (written e)
      (rowAt (image σ) (written b) (written t) (written r))
      (rowAt (image σ) (written c) (written d) (written s))
      (rowAt (image σ) (written c) (written a) (written x)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem boundary_use (θ : Given boundary σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 5)
    let e : T B Γ elimination := kernel! θ (1 : Fin 5)
    let r : T B Γ seqTy := kernel! θ (2 : Fin 5)
    let s : T B Γ seqTy := kernel! θ (3 : Fin 5)
    let x : T B Γ seqTy := kernel! θ (4 : Fin 5)
    Goes C D hs boundary σ θ ↔
      (D ⟨Γ,hs,ask l e r s x⟩ → D ⟨Γ,hs,ask l e (stop r) (stop s) (stop x)⟩) := by
  intro l e r s x
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written l) (written e)
      (written r) (written s) (written x)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := askAt (image σ) (written l) (written e)
      (closeAt (image σ) (written r)) (closeAt (image σ) (written s)) (closeAt (image σ) (written x)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq]; rfl)

theorem finish_use (θ : Given finish σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 2)
    let e : T B Γ elimination := kernel! θ (1 : Fin 2)
    Goes C D hs finish σ θ ↔ D ⟨Γ,hs,ask l e done done done⟩ := by
  intro l e
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (written l) (written e)
    (endAt (image σ)) (endAt (image σ)) (endAt (image σ)))
    (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq]; rfl)

end


inductive Needed (D : Predicate B) : Predicate B
  | entry {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {l e}
      (b : T B Ω expr) {t} (c : T B Ω expr) {a d u r s x} :
      D ⟨Ω,hs,fields t l e⟩ → D ⟨Ω,hs,convert a d (sortAt noSorts u)⟩ →
      D ⟨Ω,hs,ask l e r s x⟩ → Needed D ⟨Ω,hs,ask l e (row b t r) (row c d s) (row c a x)⟩
  | boundary {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {l e r s x} :
      D ⟨Ω,hs,ask l e r s x⟩ → Needed D ⟨Ω,hs,ask l e (stop r) (stop s) (stop x)⟩
  | finish {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {l e} :
      Needed D ⟨Ω,hs,ask l e done done done⟩

private def eleven {P : Fin 11 → Type}
    (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) (f : P 5)
    (g : P 6) (h : P 7) (i : P 8) (j : P 9) (k : P 10) :
    ∀ x, P x := fun
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  | 6 => g | 7 => h | 8 => i | 9 => j | 10 => k

theorem introductions : ReadingOf (B := B) (judgment% "repeated") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | entry b c p q r => exact .entry b c (lift _ p) (lift _ q) (lift _ r)
    | boundary h => exact .boundary (lift _ h)
    | finish => exact .finish
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨en,bound,last⟩ q step
      cases step with
      | @entry Ω hs l e b t c a d u r s x formed types rest =>
        exact (entry_use hs noSorts (eleven (kernel! l) (kernel! e) (kernel! b) (kernel! t)
          (kernel! c) (kernel! a) (kernel! d) (kernel! u) (kernel! r) (kernel! s) (kernel! x))).mp
            (en _ _ _ hs) ⟨formed,types,rest⟩
      | @boundary Ω hs l e r s x rest =>
        exact (boundary_use hs noSorts (five (kernel! l) (kernel! e) (kernel! r) (kernel! s)
          (kernel! x))).mp (bound _ _ _ hs) rest
      | @finish Ω hs l e =>
        exact (finish_use hs noSorts (two (kernel! l) (kernel! e))).mp (last _ _ _ hs)
    · intro step
      exact ⟨fun _ σ θ hs => (entry_use hs σ θ).mpr (fun h => step (.entry _ _ h.1 h.2.1 h.2.2)),
        fun _ σ θ hs => (boundary_use hs σ θ).mpr (fun h => step (.boundary h)),
        fun _ σ θ hs => (finish_use hs σ θ).mpr (step .finish)⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "repeated") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
    (l : T B Γ level) (e : T B Γ elimination)

include clean quiet

theorem recovers_iff (r s x : T B Γ seqTy) :
    From A ⟨Γ,hs,ask l e r s x⟩ ↔ Needed (From A) ⟨Γ,hs,ask l e r s x⟩ :=
  introductions.recover clean quiet rfl

theorem entry_iff (b t c d z a : T B Γ expr) (r s x : T B Γ seqTy) :
    From A ⟨Γ,hs,ask l e (row b t r) (row c d s) (row z a x)⟩ ↔
      c = z ∧ From A ⟨Γ,hs,fields t l e⟩ ∧
        (∃ u, From A ⟨Γ,hs,convert a d (sortAt noSorts u)⟩) ∧ From A ⟨Γ,hs,ask l e r s x⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | entry _ _ formed eq more => exact ⟨rfl,formed,⟨_,eq⟩,more⟩
  · rintro ⟨rfl,formed,⟨u,eq⟩,more⟩
    exact .entry _ _ formed eq more

section Positions
omit clean quiet

variable {α β γ : Type} {P : α → β → γ → Prop} {as : List α} {bs : List β} {cs : List γ}

/-- State correspondence by position. In particular a zip cannot
ignore surplus data on either of the other lists. -/
def Aligned (P : α → β → γ → Prop) (xs : List α) (ys : List β) (zs : List γ) :=
  xs.length = ys.length ∧ xs.length = zs.length ∧
    ∀ ⦃i : Nat⦄ ⦃x y z⦄, xs[i]? = some x → ys[i]? = some y → zs[i]? = some z → P x y z

omit [DecidableEq V] in
theorem cons_iff {a : α} {b : β} {c : γ} :
    Aligned P (a::as) (b::bs) (c::cs) ↔ P a b c ∧ Aligned P as bs cs := by
  simp only [Aligned,List.length_cons,Nat.succ.injEq]
  constructor
  · rintro ⟨len,more,ok⟩
    exact ⟨ok (i := 0) rfl rfl rfl,len,more,fun i _ _ _ hx hy hz => ok (i := i+1) hx hy hz⟩
  · rintro ⟨base,len,more,ok⟩
    refine ⟨len,more,?_⟩
    rintro (_|i) _ _ _ x y z
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at x y z
      subst_vars
      exact base
    · exact ok x y z

end Positions

abbrev Item (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) := T B Γ expr × T B Γ expr

noncomputable section

def group (xs : List (Item B Γ)) (tail : T B Γ seqTy) : T B Γ seqTy :=
  xs.foldr (fun p rest => row p.1 p.2 rest) (stop tail)

def table (groups : List (List (Item B Γ))) : T B Γ seqTy :=
  groups.foldr group done

end

def Admissible (D : Predicate B) (hs : Facts Judged B Γ) (l : T B Γ level) (e : T B Γ elimination)
    (fresh actual stored : Item B Γ) : Prop :=
  actual.1 = stored.1 ∧ D ⟨Γ,hs,fields fresh.2 l e⟩ ∧
    ∃ u, D ⟨Γ,hs,convert stored.2 actual.2 (sortAt noSorts u)⟩

theorem boundary_iff (r s x : T B Γ seqTy) :
    From A ⟨Γ,hs,ask l e (stop r) (stop s) (stop x)⟩ ↔ From A ⟨Γ,hs,ask l e r s x⟩ := by
  rw [recovers_iff clean quiet]
  exact ⟨fun step => by cases step with | boundary h => exact h, fun h => .boundary h⟩

theorem group_iff (xs ys zs : List (Item B Γ)) (r s x : T B Γ seqTy) :
    From A ⟨Γ,hs,ask l e (group xs r) (group ys s) (group zs x)⟩ ↔
      Aligned (Admissible (From A) hs l e) xs ys zs ∧ From A ⟨Γ,hs,ask l e r s x⟩ := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys <;> cases zs
    · simpa [group,Aligned] using boundary_iff clean quiet l e r s x
    all_goals
      rw [recovers_iff clean quiet]
      simp only [Aligned,List.length_nil,List.length_cons,Nat.zero_ne_add_one,and_false,false_and,
        iff_false]
      intro h
      cases h
  | cons a xs ih =>
    cases ys <;> cases zs
    case cons.cons b ys c zs =>
      change From A ⟨Γ,hs,ask l e (row a.1 a.2 (group xs r))
        (row b.1 b.2 (group ys s)) (row c.1 c.2 (group zs x))⟩ ↔ _
      rw [entry_iff clean quiet,ih,cons_iff]
      simp only [Admissible,and_assoc]
    all_goals
      rw [recovers_iff clean quiet]
      simp only [Aligned,List.length_nil,List.length_cons,Nat.succ_ne_zero,and_false,false_and,
        iff_false]
      intro h
      cases h


theorem finish_iff (s x : T B Γ seqTy) :
    From A ⟨Γ,hs,ask l e done s x⟩ ↔ s = done ∧ x = done := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .finish

omit clean quiet [DecidableEq V] in
theorem not_end (xs : List (Item B Γ)) (tail : T B Γ seqTy) : group xs tail ≠ done := by
  cases xs <;> nofun

theorem second_end (r x : T B Γ seqTy) :
    From A ⟨Γ,hs,ask l e r done x⟩ → r = done := by
  rw [recovers_iff clean quiet]
  intro step
  cases step
  rfl

theorem third_end (r s : T B Γ seqTy) :
    From A ⟨Γ,hs,ask l e r s done⟩ → r = done := by
  rw [recovers_iff clean quiet]
  intro step
  cases step
  rfl

theorem table_iff (xs ys zs : List (List (Item B Γ))) :
    From A ⟨Γ,hs,ask l e (table xs) (table ys) (table zs)⟩ ↔
      Aligned (Aligned (Admissible (From A) hs l e)) xs ys zs := by
  induction xs generalizing ys zs with
  | nil =>
    change From A ⟨Γ,hs,ask l e done (table ys) (table zs)⟩ ↔ _
    rw [finish_iff clean quiet]
    cases ys <;> cases zs <;> simp [table,not_end,Aligned]
  | cons a xs ih =>
    cases ys <;> cases zs
    case cons.cons b ys c zs =>
      rw [cons_iff,← ih ys zs]
      exact group_iff clean quiet l e a b c (table xs) (table ys) (table zs)
    all_goals
      simp only [Aligned,List.length_nil,List.length_cons,Nat.succ_ne_zero,and_false,false_and,
        iff_false]
      intro h
      apply not_end a (table xs)
      first
      | exact second_end clean quiet l e _ _ h
      | exact third_end clean quiet l e _ _ h

theorem constructor_at {xs ys zs : List (List (Item B Γ))}
    (ok : From A ⟨Γ,hs,ask l e (table xs) (table ys) (table zs)⟩)
    {i j : Nat} {fs : List (Item B Γ)} {p : Item B Γ}
    (member : xs[i]? = some fs) (here : fs[j]? = some p) :
    ∃ gs ks q a, ys[i]? = some gs ∧ zs[i]? = some ks ∧
      gs[j]? = some q ∧ ks[j]? = some a ∧ Admissible (From A) hs l e p q a := by
  obtain ⟨ly,lz,outer⟩ := (table_iff clean quiet l e xs ys zs).mp ok
  have position := (List.getElem?_eq_some_iff.mp member).1
  have iy : i < ys.length := ly ▸ position
  have iz : i < zs.length := lz ▸ position
  have hy := List.getElem?_eq_getElem iy
  have hz := List.getElem?_eq_getElem iz
  obtain ⟨gy,gz,inner⟩ := outer member hy hz
  have field := (List.getElem?_eq_some_iff.mp here).1
  have jy : j < ys[i].length := gy ▸ field
  have jz : j < zs[i].length := gz ▸ field
  have ky := List.getElem?_eq_getElem jy
  have kz := List.getElem?_eq_getElem jz
  exact ⟨_,_,_,_,hy,hz,ky,kz,inner here ky kz⟩

theorem wrong_constructor (b t c d z a : T B Γ expr) (wrong : c ≠ z)
    (r s x : T B Γ seqTy) :
    ¬ From A ⟨Γ,hs,ask l e (row b t r) (row c d s) (row z a x)⟩ :=
  fun proof => wrong ((entry_iff clean quiet l e b t c d z a r s x).mp proof).1

theorem missing_group (xs ys : List (List (Item B Γ))) :
    ¬ From A ⟨Γ,hs,ask l e (table xs) (table ys) (table ([] :: xs))⟩ := by
  intro h
  have len := ((table_iff clean quiet _ _ _ _ _).mp h).2.1
  rw [List.length_cons] at len
  omega

end RepeatedRows
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
