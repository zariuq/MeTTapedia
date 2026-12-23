module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DisplayActions
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralComparisonRenaming

/-!
# Changing the names in a displayed sequent

The same structural comparison succeeds after a renaming. This includes
many-to-one maps, parameters under abstractions and the different
notions of membership of bags and sets. A declaration granting a carrier
its own flattening or unit law needs an image for that law as well.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

namespace DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit collNilName collConsName unfoldCollLit unfoldCollLit_iff)
open DependentFormation.Standard (choices decoder)
open StructuralConversionSearch

variable {n : Nat} {T U : Theory} {x y : Term n} {ρ : DeclName → DeclName}

/-- The private heads of a collection are common to every source. -/
def FixedLiterals (ρ : DeclName → DeclName) : Prop :=
  ∀ k, ρ (collNilName k) = collNilName k ∧ ρ (collConsName k) = collConsName k

theorem computed_image (ρ : DeclName → DeclName) {k : Nat} (ok : agreesAt k x y) :
    agreesAt k (x.mapConst ρ) (y.mapConst ρ) := by
  let _ : DecidableRel Tower.rules.headEq := fun a b => LevelTower.instDecidableHeadEq a b
  exact compare_image ρ Tower.rules.headEq decoder k x y ok

theorem normalized_image (ρ : DeclName → DeclName) (k : Nat) (x : Term n) :
    choices.normalize k (x.mapConst ρ) = (choices.normalize k x).mapConst ρ := by
  simp only [choices,produce_term]
  exact (projection_image decoder.decode ρ k).1 x

variable (fix : FixedLiterals ρ)

include fix in
theorem literal_image {k : CollType} {a : Term n} {xs : List (Term n)}
    (seen : unfoldCollLit x = some (k,a,xs)) :
    unfoldCollLit (x.mapConst ρ) = some (k,a.mapConst ρ,xs.map (Tm.mapConst ρ)) := by
  rw [unfoldCollLit_iff] at seen ⊢
  subst x
  induction xs with
  | nil => simp [collLit,ConstructorNames.collNil,Tm.mapConst,(fix k).1]
  | cons x xs ih =>
    change (ConstructorNames.collCons k a x (collLit k a xs)).mapConst ρ = _
    rw [List.map_cons]
    change _ = ConstructorNames.collCons k _ _ (collLit k _ _)
    simp only [ConstructorNames.collCons,Tm.mapConst,ih,(fix k).2]

include fix in
theorem members_image (ok : (members? T x y).isSome) :
    (members? U (x.mapConst ρ) (y.mapConst ρ)).isSome := by
  unfold members? at ok ⊢
  split at ok
  · rename_i a xs b ys h₁ h₂
    split at ok
    · rename_i good
      obtain ⟨eq,perm⟩ := good
      subst b
      have left := literal_image fix h₁
      have right := literal_image fix h₂
      split
      · rename_i _ _ _ _ e f
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj (e.symm.trans left))).2
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj (f.symm.trans right))).2
        rw [dite_eq_left ⟨rfl,perm.map _⟩]; rfl
      · grind
      · grind
    · contradiction
  · rename_i a xs b ys h₁ h₂
    split at ok
    · rename_i good
      obtain ⟨eq,left,right⟩ := good
      subst b
      have u := literal_image fix h₁
      have v := literal_image fix h₂
      split
      · grind
      · rename_i _ _ _ _ e f
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj (e.symm.trans u))).2
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj (f.symm.trans v))).2
        have mono {xs ys : List (Term n)} (h : xs ⊆ ys) :
            xs.map (Tm.mapConst ρ) ⊆ ys.map (Tm.mapConst ρ) := by
          intro z inside
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inside
          exact List.mem_map_of_mem (h hx)
        rw [dite_eq_left ⟨rfl,mono left,mono right⟩]; rfl
      · grind
    · contradiction
  · contradiction

private theorem converted_iff (fuel : Nat) :
    (convertedMembers T fuel x y).isSome ↔
      (unfoldCollLit x).isSome ∧ (unfoldCollLit y).isSome ∧
      (members? T (choices.normalize fuel x) (choices.normalize fuel y)).isSome ∧
      agreesAt fuel x (choices.normalize fuel x) ∧ agreesAt fuel y (choices.normalize fuel y) := by
  unfold convertedMembers
  cases unfoldCollLit x with
  | none => simp
  | some =>
    cases unfoldCollLit y with
    | none => simp
    | some =>
      simp only [Option.isSome_some,true_and,bind,pure,Option.isSome_bind,Option.any_eq_true]
      split <;> simp_all [Option.isSome_iff_exists]

include fix in
theorem converted_image (k : Nat) (ok : (convertedMembers T k x y).isSome) :
    (convertedMembers U k (x.mapConst ρ) (y.mapConst ρ)).isSome := by
  obtain ⟨left,right,matchFields,a,b⟩ := (converted_iff k).mp ok
  rw [converted_iff,normalized_image,normalized_image]
  obtain ⟨⟨_,_,_⟩,h⟩ := Option.isSome_iff_exists.mp left
  obtain ⟨⟨_,_,_⟩,g⟩ := Option.isSome_iff_exists.mp right
  exact ⟨Option.isSome_iff_exists.mpr ⟨_,literal_image fix h⟩,
    Option.isSome_iff_exists.mpr ⟨_,literal_image fix g⟩,members_image fix matchFields,
    computed_image ρ a,computed_image ρ b⟩

include fix in
theorem compare_image_of_plain (plain : plainTerms T) (fuel : Nat) :
    ∀ {n : Nat} (x y : Term n), (compare T fuel x y).isSome →
      (compare U fuel (x.mapConst ρ) (y.mapConst ρ)).isSome := by
  induction fuel with
  | zero => intro n x y h; cases h
  | succ k ih =>
    intro n x y h
    have either {α : Type} (a b : Option α) : (a <|> b).isSome = (a.isSome || b.isSome) := by
      cases a <;> rfl
    by_cases same : x = y
    · exact same ▸ compare_same k _
    by_cases computed : agreesAt (k+1) x y
    · exact compare_computed k (computed_image ρ computed)
    rw [compare,dite_eq_right same,dite_eq_right computed] at h
    rw [compare]
    split <;> try rfl
    split <;> try rfl
    simp only [shrink_plain plain,carrier_plain plain,Option.map_none,either,Bool.or_eq_true,
      Option.isSome_none,Bool.false_eq_true,false_or] at h
    simp only [either,Bool.or_eq_true]
    rcases h with m | c | rest
    · exact .inl (members_image fix m)
    · exact .inr (.inl (converted_image fix _ c))
    refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
    split at rest
    · simp only [bind,pure,Option.isSome_bind,Option.any_eq_true] at rest
      obtain ⟨_,first,_,second,_⟩ := rest
      obtain ⟨_,left⟩ := Option.isSome_iff_exists.mp (ih _ _ (by rw [first]; rfl))
      obtain ⟨_,right⟩ := Option.isSome_iff_exists.mp (ih _ _ (by rw [second]; rfl))
      simp [Tm.mapConst,left,right]
    · simp only [bind,pure,Option.isSome_bind,Option.any_eq_true] at rest
      obtain ⟨_,first,_⟩ := rest
      obtain ⟨_,left⟩ := Option.isSome_iff_exists.mp (ih _ _ (by rw [first]; rfl))
      simp [Tm.mapConst,left]
    · contradiction

#print axioms compare_image_of_plain

end DependentJudgments.Motion.Display

namespace FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion.Display (FixedLiterals plainTerms)
open OperatorSubstitution (registry installHeads)

variable {A B : Program} {h : Hop} {a : ActionOf A B}

/-- Criterion on a finite registry. It allows dropping, repeating and
reordering judgment arguments. Identifying two constants is also allowed. -/
def projection (a : ActionOf A B) : Bool :=
  ((program A.root.entry).profiles.all fun p =>
    match a.val.symbols p.1 with | .const _ => true | _ => false) &&
  (List.finRange A.root.judgments.length).all fun i =>
    (List.finRange (B.root.judgments.get (a.val.ports i).index).count).all fun j =>
      match (a.val.ports i).values j with | .var _ => true | _ => false

def nameAt (a : ActionOf A B) (c : DeclName) : DeclName :=
  match a.val.symbols c with | .const d => d | _ => c

structure Renames (a : ActionOf A B) (ρ : DeclName → DeclName) : Prop where
  symbols : ∀ c, a.val.symbols c = .const (ρ c)
  literals : FixedLiterals ρ
  ports : ∀ i j, ∃ k, (a.val.ports i).values j = .var k

/-- Outside the domain of the signature, registry installation is the
identity. This matters when comparing functions on open terms. -/
theorem off_registry (parsed : action h A B = some a.val) (c : DeclName)
    (active : c ∉ (program A.root.entry).profiles.map Prod.fst) :
    a.val.symbols c = .const c := by
  have installed := (action_iff.mp parsed).1
  unfold registry at installed
  split at installed <;> try contradiction
  generalize (program A.root.entry).profiles.map Prod.fst = keys at installed active
  generalize a.val.symbols = images at installed ⊢
  induction keys generalizing images with
  | nil => cases installed; rfl
  | cons d rest ih =>
    obtain ⟨v,_,more⟩ := Option.bind_eq_some_iff.mp installed
    obtain ⟨next,later,e⟩ := Option.bind_eq_some_iff.mp more
    cases e
    simp only [List.mem_cons,not_or] at active
    simp only [active.1,ite_false,ih active.2 next later]

def keepsSymbols (a : ActionOf A B) : Bool :=
  (program A.root.entry).profiles.all fun p => decide (a.val.symbols p.1 = .const p.1)

theorem unchanged (parsed : action h A B = some a.val) (same : keepsSymbols a) :
    a.val.symbols = Tm.const := by
  funext c
  by_cases active : c ∈ (program A.root.entry).profiles.map Prod.fst
  · obtain ⟨p,member,rfl⟩ := List.mem_map.mp active
    exact of_decide_eq_true (List.all_eq_true.mp same p member)
  · exact off_registry parsed c active

theorem of_projection (parsed : action h A B = some a.val) (yes : projection a) :
    Renames a (nameAt a) := by
  obtain ⟨operators,ports⟩ := Bool.and_eq_true_iff.mp yes
  have installed := (action_iff.mp parsed).1
  have symbols (c : DeclName) : a.val.symbols c = .const (nameAt a c) := by
    unfold nameAt
    by_cases active : c ∈ (program A.root.entry).profiles.map Prod.fst
    · obtain ⟨p,member,rfl⟩ := List.mem_map.mp active
      have ok := List.all_eq_true.mp operators p member
      cases eq : a.val.symbols p.1 <;> first | rfl | simp [eq] at ok
    · have unchanged := off_registry parsed c active
      simp [unchanged]
  refine ⟨symbols,fun k => ?_,fun i j => ?_⟩
  · have own := OperatorSubstitution.collection_heads installed k
    exact ⟨Tm.const.inj ((symbols _).symm.trans own.2.1),
      Tm.const.inj ((symbols _).symm.trans own.2.2)⟩
  · have ok := List.all_eq_true.mp (List.all_eq_true.mp ports i (List.mem_finRange _))
      j (List.mem_finRange _)
    cases eq : (a.val.ports i).values j <;> simp [eq] at ok ⊢

namespace Renames

variable {ρ : DeclName → DeclName} (f : Renames a ρ) (simple : plainTerms A.root)
    {k n : Nat}

include f simple

theorem compare {x y : Term n} (same : (Motion.Display.compare A.root k x y).isSome) :
    (Motion.Display.compare B.root k (ConstantExpansion.expand a.val.symbols x)
      (ConstantExpansion.expand a.val.symbols y)).isSome := by
  rw [Renaming.sameTerms f.symbols,Renaming.sameTerms f.symbols]
  exact Motion.Display.compare_image_of_plain f.literals simple k _ _ same

theorem call {x y : Call A.root.judgments n} (matched : x.index = y.index)
    (all : ∀ p ∈ (forward x.values).zip (forward y.values),
      (Motion.Display.compare A.root k p.1 p.2).isSome) :
    ∀ p ∈ (forward (a.val.call x).values).zip (forward (a.val.call y).values),
      (Motion.Display.compare B.root k p.1 p.2).isSome := by
  obtain ⟨i,xs⟩ := x
  obtain ⟨j,ys⟩ := y
  change i = j at matched
  subst j
  intro p inList
  obtain ⟨l,rfl⟩ := pairs.mp inList
  obtain ⟨v,e⟩ := f.ports i l
  have next := f.compare simple (all _ (pairs.mpr ⟨v,rfl⟩))
  change (Motion.Display.compare B.root k
    (subst (a.val.arguments xs) ((a.val.ports i).values l))
    (subst (a.val.arguments ys) ((a.val.ports i).values l))).isSome = true
  erw [e]
  exact next

theorem display (x y : A.Claim) (shown : Program.Shows y x) :
    Program.Shows (a.claim y) (a.claim x) := by
  apply DisplayAction.display _ simple x y shown
  constructor
  · intro k
    simp only [f.symbols,(f.literals k).1,(f.literals k).2,and_self]
  · intro i j
    obtain ⟨v,same⟩ := f.ports i j
    rw [same]
    rfl

#print axioms display

end Renames
end FamilyReading.Receiving

end Mettapedia.GSLT.Compilation.Correctness
