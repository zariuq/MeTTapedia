module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionApplication

/-!
# Collection constructors and membership under an interpretation

A vector and a bag preserve every occurrence, including repetitions.
A displayed set uses the first occurrence of each distinct receiving
term. Comparing the literal constructor lists therefore requires the
same equality classes of members before and after the map. This
condition concerns the actual members, not every object of the theory.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open FamilyReading.Receiving (Hop)
open IndCompiler.Contextual
open ConstantExpansion (Bodies expand expandCtx)
open Pattern (literalHead)
open SourceOperands (value values freeText nominal scalar)
open LanguageDef.ModuleSource.SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation (hopApplication hopObjectAt hopSortName)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open FormationSensitive (ContextFormation Judgment)

variable {A B : Program} {h : Hop} {images : Bodies Tower.Head}
  {d f : ConstructorNames.Interpretation} {n : Nat} {raw : String}
  {names : Binders} {a b : Atom} {p q : Pattern} {v u : Term n}
  {xs ys : List Atom} {fields : List (SourceOperands.Member n)}

open ConstructorNames (collTyName collNilName collConsName collTy collNil collCons collLit)
open SourceOperands (Member membersAt)

variable {src dst : Entry} {k : CollType} {U V : Term n}
  {left right : List (Member n)}

/-- Generated collection declarations have their own name prefix.
No source lexical constructor or sort can claim their lookup slot. -/
theorem structural_site (e : Entry) {role : String} (privateRole : role ≠ "Sort") (tag : String) :
    site e (.str (Lean.Name.mkSimple role) tag) = none := by
  cases visible : site e (.str (Lean.Name.mkSimple role) tag) with
  | none => rfl
  | some d =>
    obtain ⟨eq,found⟩ := site_resolves visible
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (ConstructorNames.available found).1
    obtain ⟨_,_,_,_,_,_,fromSource⟩ := e.lookup_source i
    rw [(ConstructorNames.selected fromSource).2.1] at eq
    unfold ConstructorNames.key at eq
    split at eq <;> simp [Lean.Name.mkSimple,Ne.symm privateRole] at eq

theorem structural_fixed (table : registry src dst h = some images) {name : DeclName}
    (hidden : site src name = none) : images name = .const name := by
  have fixed : headImage src dst h name = some (.const name) := by rw [headImage,hidden]
  unfold registry at table
  split at table <;> try contradiction
  generalize (program src).profiles.map Prod.fst = names at table
  induction names generalizing images with
  | nil => cases table; rfl
  | cons key names ih =>
    rw [installHeads] at table
    obtain ⟨t,current,rest⟩ := Option.bind_eq_some_iff.mp table
    obtain ⟨other,later,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    by_cases same : name = key
    · subst key
      exact (ite_eq_left rfl).trans (Option.some.inj (current.symm.trans fixed))
    · exact (ite_eq_right same).trans (ih later)

theorem collection_heads (table : registry src dst h = some images) (k : CollType) :
    images (collTyName k) = .const (collTyName k) ∧
    images (collNilName k) = .const (collNilName k) ∧
    images (collConsName k) = .const (collConsName k) :=
  ⟨structural_fixed table (structural_site _ (role := "Coll") (by decide) _),
   structural_fixed table (structural_site _ (role := "CollNil") (by decide) _),
   structural_fixed table (structural_site _ (role := "CollCons") (by decide) _)⟩

theorem betaApplication {f g x y : Term n} (fn : BetaSteps f g) (arg : BetaSteps x y) :
    BetaSteps (.app f x) (.app g y) :=
  .trans (fn.lift (fun t => Tm.app t x) (fun _ _ h => .congAppFun h))
    (arg.lift (Tm.app g) (fun _ _ h => .congAppArg h))

theorem collection_type (table : registry src dst h = some images)
    (element : BetaSteps (expand images U) V) (k : CollType) :
    BetaSteps (expand images (collTy k U)) (collTy k V) := by
  simp only [collTy,expand,(collection_heads table k).1,liftClosed,rename]
  exact betaApplication .refl element

theorem collection_terms (table : registry src dst h = some images)
    (element : BetaSteps (expand images U) V) {xs ys : List (Term n)}
    (items : List.Forall₂ BetaSteps (xs.map (expand images)) ys) (k : CollType) :
    BetaSteps (expand images (collLit k U xs)) (collLit k V ys) := by
  obtain ⟨_,base,cons⟩ := collection_heads table k
  rw [List.forall₂_map_left_iff] at items
  induction items with
  | nil =>
    simp only [collLit,List.foldr_nil,collNil,expand,base,liftClosed,rename]
    exact betaApplication .refl element
  | cons step _ ih =>
    simp only [collLit,List.foldr_cons,collCons,expand,cons,liftClosed,rename]
    exact betaApplication (betaApplication (betaApplication .refl element) step) ih

/-- Equality is tested on the dependent values, never on the display
strings or on their positions. -/
def SameClasses (left right : List (Member n)) : Prop :=
  ∀ x y, (x,y) ∈ left.zip right → ∀ u v, (u,v) ∈ left.zip right →
    (x.2 = u.2 ↔ y.2 = v.2)

private theorem testMembers {R : Member n → Member n → Prop}
    (compatible : ∀ x y, R x y → ∀ u v, R u v → (x.2 = u.2 ↔ y.2 = v.2))
    (earlier : List.Forall₂ R left right) {x y : Member n} (next : R x y) :
    left.any (fun w => decide (w.2 = x.2)) = right.any (fun w => decide (w.2 = y.2)) := by
  induction earlier with
  | nil => rfl
  | cons pair _ ih =>
    simp only [List.any_cons,ih,compatible _ _ pair _ _ next]

private def remember (seen : List (Member n)) (x : Member n) : List (Member n) :=
  if seen.any (fun w => decide (w.2 = x.2)) then seen else x :: seen

private theorem rememberAll {R : Member n → Member n → Prop}
    (compatible : ∀ x y, R x y → ∀ u v, R u v → (x.2 = u.2 ↔ y.2 = v.2))
    (pairs : List.Forall₂ R left right)
    {xs ys : List (Member n)} (earlier : List.Forall₂ R xs ys) :
    List.Forall₂ R (left.foldl remember xs) (right.foldl remember ys) := by
  induction pairs generalizing xs ys with
  | nil => exact earlier
  | cons pair _ ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    rw [remember,remember,testMembers compatible earlier pair]
    split
    · exact earlier
    · exact .cons pair earlier

/-- Bags and vectors need no side condition. For sets the same
positions are contracted exactly when the two equality tests agree. -/
theorem members_mapped (steps : List.Forall₂ BetaSteps
      ((left.map Prod.snd).map (expand images)) (right.map Prod.snd))
    (same : k = .hashSet → SameClasses left right) :
    List.Forall₂ BetaSteps (((membersAt k left).map Prod.snd).map (expand images))
      ((membersAt k right).map Prod.snd) := by
  by_cases set : k = .hashSet
  · subst k
    simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at steps ⊢
    let R : Member n → Member n → Prop := fun x y => (x,y) ∈ left.zip right
    have rows : List.Forall₂ R left right := List.forall₂_iff_zip.mpr
      ⟨steps.length_eq,fun h => h⟩
    have remains := rememberAll (R := R) (same rfl) rows List.Forall₂.nil
    have filtered : List.Forall₂ R (membersAt .hashSet left) (membersAt .hashSet right) :=
      List.rel_reverse remains
    exact filtered.imp (fun _ _ pair => List.forall₂_zip steps pair)
  · simpa only [membersAt,beq_iff_eq,set,ite_false] using steps

theorem collection_members (table : registry src dst h = some images)
    (element : BetaSteps (expand images U) V)
    (steps : List.Forall₂ BetaSteps ((left.map Prod.snd).map (expand images))
      (right.map Prod.snd))
    (same : k = .hashSet → SameClasses left right) :
    BetaSteps (expand images (collLit k U ((membersAt k left).map Prod.snd)))
      (collLit k V ((membersAt k right).map Prod.snd)) :=
  collection_terms table element (members_mapped steps same) k

#print axioms collection_heads
#print axioms members_mapped
#print axioms collection_members

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
