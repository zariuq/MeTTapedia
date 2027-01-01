module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagMatching

/-!
# Observing the selected occurrences of a scoped rule witness

Multiset difference recovers the consumed occurrences, with duplicates.
The support of this multiset consists of the surrounding names that
occur freely in at least one selected component. A rename can collapse
indices, so an upper bound on this support is stable under every
renaming used to put a restriction block into canonical form.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open Match ReferenceStep
open CanonicalBags (FreeIn)
open ScopedBags.Frames (bag)

structure Selection where
  depth : ℕ
  index : ℕ
  parts : List Pattern

def Selection.above (x : Selection) := { x with depth := x.depth + 1 }

/-- The last rule in a proof and the parts on which it acts. -/
def inspect (language : LanguageDef.Source) : Pattern → Witness → Option Selection
  | .apply _ [.lambda _ p],.rule _ _ [.premiseStep w _ _ _] =>
    (inspect language p w).map Selection.above
  | .collection .hashBag xs none,.rule i bs [] => do
    let r ← language.rewrites[i]?
    let .collection .hashBag _ (some rest) := r.left | none
    let (_, .collection .hashBag kept none) ← bs.find? (·.1 == rest) | none
    return ⟨0,i,xs.diff kept⟩
  | _,_ => none

variable {language : LanguageDef.Source} {b : Block} {carrier : GrammarRule}
    {xs ps qs kept actual : List Pattern} {r : RewriteRule} {i n depth : ℕ}
    {bs : Bindings} {inputs : List Pattern} {rest : String}

private theorem remove_own (xs ys : List Pattern) : (xs ++ ys).diff xs = ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.diff_cons,ih]

theorem selected_diff (perm : xs.Perm (ps ++ kept)) (same : actual.Perm kept) :
    (xs.diff actual).Perm ps := by
  have eq := (perm.trans List.perm_append_comm).diff same
  rwa [remove_own] at eq

theorem inspect_rule (found : language.rewrites[i]? = some r)
    (left : r.left = .collection .hashBag inputs (some rest))
    (seen : bs.find? (·.1 == rest) = some (rest,bag kept)) (xs : List Pattern) :
    inspect language (bag xs) (.rule i bs []) = some ⟨0,i,xs.diff kept⟩ := by
  simp only [inspect,found,Bind.bind,Option.bind_some,left,seen]
  rfl

/-- An upper bound witnesses a finite support. Its entries need not be
in increasing order, injective or even used. -/
def Fits (n : ℕ) (ps : List Pattern) : Prop :=
  ∃ indices : List ℕ, indices.length ≤ n ∧ ∀ p ∈ ps, ∀ i, FreeIn i p → i ∈ indices

theorem Fits.perm (ok : Fits n ps) (p : qs.Perm ps) : Fits n qs := by
  obtain ⟨indices,le,inside⟩ := ok
  exact ⟨indices,le,fun _ m => inside _ (p.subset m)⟩

theorem Fits.change (ok : Fits n ps) (ρ : ℕ → ℕ) : Fits n (ps.map (rename ρ)) := by
  obtain ⟨indices,le,inside⟩ := ok
  refine ⟨indices.map ρ,by simpa,?_⟩
  intro p mem i used
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,h,rfl⟩ := (freeIn_rename q).mp used
  exact List.mem_map_of_mem (inside q m j h)

theorem fits_typed {free : FreeTypeContext} {bound : List TypeExpr}
    (typed : Members language b free bound ps) : Fits bound.length ps :=
  ⟨List.range bound.length,by simp,fun _ m _ h =>
    List.mem_range.mpr (h.lt_of_scoped (typed _ m).isWellScopedAt)⟩

def support (depth : ℕ) (ps : List Pattern) :=
  (List.range depth).filter fun i => ps.any (mentions i)

theorem mem_support : i ∈ support depth ps ↔ i < depth ∧ ∃ p ∈ ps, FreeIn i p := by
  simp [support,List.any_eq_true,mentions_iff]

theorem Fits.card (ok : Fits n ps) (depth : ℕ) : (support depth ps).length ≤ n := by
  obtain ⟨indices,le,inside⟩ := ok
  refine Nat.le_trans (List.Nodup.length_le_of_subset (List.nodup_range.filter _) ?_) le
  intro i h
  obtain ⟨_,p,m,used⟩ := mem_support.mp h
  exact inside p m i used

def Scoped (depth : ℕ) (ps : List Pattern) : Prop :=
  ∀ p ∈ ps, ∀ i, FreeIn i p → i < depth

theorem Scoped.perm (ok : Scoped depth ps) (p : qs.Perm ps) : Scoped depth qs :=
  fun _ m => ok _ (p.subset m)

theorem Scoped.iff_card (ok : Scoped depth ps) : Fits n ps ↔ (support depth ps).length ≤ n :=
  ⟨fun h => h.card depth,fun le => ⟨support depth ps,le,
    fun p m j h => mem_support.mpr ⟨ok p m j h,p,m,h⟩⟩⟩

def delegates (language : LanguageDef.Source) (b : Block) (i : ℕ) : Bool :=
  (language.rewrites[i]?).any (fun r => ScopedBags.under r b.restrict)

/-- A rule label specifies the action or just an enclosing congruence.
Every required enclosing premise gives the action one more local name. -/
def Allows (language : LanguageDef.Source) (b : Block) (index : ℕ) (parts : List Pattern) :
    ℕ → StepLabel → Prop
  | _,.any => True
  | n,.rule i => delegates language b i = true ∨ (i = index ∧ Fits n parts)
  | n,.under i l => delegates language b i = true ∧ Allows language b index parts (n+1) l
  | _,.context .. => False

def Selection.check (language : LanguageDef.Source) (b : Block) (q : Selection) :
    ℕ → StepLabel → Bool
  | _,.any => true
  | n,.rule i => delegates language b i || (i == q.index && decide ((support q.depth q.parts).length ≤ n))
  | n,.under i l => delegates language b i && q.check language b (n+1) l
  | _,.context .. => false

variable {l : StepLabel}

theorem checked_iff (ok : Scoped depth ps) :
    Selection.check language b ⟨depth,i,ps⟩ n l = true ↔ Allows language b i ps n l := by
  induction l generalizing n with
  | any => simp [Selection.check,Allows]
  | rule => simp [Selection.check,Allows,ok.iff_card]
  | under _ _ ih => simp [Selection.check,Allows,ih]
  | context => simp [Selection.check,Allows]

theorem Allows.transport (ok : Allows language b i ps n l)
    (change : ∀ m, Fits m ps → Fits m qs) : Allows language b i qs n l := by
  induction l generalizing n with
  | any => trivial
  | rule =>
    rw [Allows] at ok ⊢
    exact ok.imp_right (fun h => ⟨h.1,change _ h.2⟩)
  | under _ _ ih =>
    rw [Allows] at ok ⊢
    exact ⟨ok.1,ih ok.2⟩
  | context => contradiction

theorem Allowance.leaf (ok : Fits n ps) (admit : l.admits (.rule i bs []) = true) :
    Allows language b i ps n l := by
  cases l with
  | any => trivial
  | rule j =>
    have eq : i = j := by simpa [StepLabel.admits,ruleOf] using admit
    exact Or.inr ⟨eq.symm,ok⟩
  | under => simp [StepLabel.admits,premiseStepsList] at admit
  | context => contradiction

theorem Allowance.outer {w : Witness} {x y : String} {s t : Pattern} {j : ℕ}
    (driver : delegates language b j = true)
    (inside : ∀ k : StepLabel, k.admits w = true → Allows language b i ps (n+1) k)
    (admit : l.admits (ScopedBags.Delegates.above x y j s t w) = true) :
    Allows language b i ps n l := by
  cases l with
  | any => trivial
  | rule k =>
    have eq : j = k := by simpa [StepLabel.admits,ruleOf,ScopedBags.Delegates.above] using admit
    exact Or.inl (eq ▸ driver)
  | under k label =>
    simp only [StepLabel.admits,ScopedBags.Delegates.above,premiseStepsList,premiseSteps,
      List.append_nil,List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true,beq_iff_eq] at admit
    exact ⟨admit.1 ▸ driver,inside label admit.2⟩
  | context => contradiction

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
