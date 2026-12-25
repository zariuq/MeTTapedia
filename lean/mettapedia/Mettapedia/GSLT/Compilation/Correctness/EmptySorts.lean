module

public import Mettapedia.GSLT.Compilation.Correctness.TypedNormalForms
public import Mettapedia.GSLT.Compilation.Correctness.TypeShapes

/-!
# Sorts without closed terms

A closed term of a declared sort computes to a declared constant with its
arguments. So a sort that is not the result of any declared constant has no
closed term, and the declared types show whether it is one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality.StrongNormalization (betaNormal isAbstraction isTuple)
open FormationSensitive (Typing Judgment)

variable {m n : Nat} {e : Entry}

/-- The shape of what a constant of this type gives with all its arguments. -/
def resultShape : {n : Nat} → Term n → Option Shape
  | _, .pi _ B => resultShape B
  | _, A => shape A

theorem resultShape_subst (A : Term m) : ∀ {p : Shape} {n : Nat} (s : Sub Tower.Head m n),
    resultShape A = some p → resultShape (subst s A) = some p := by
  induction A with
  | pi _ B _ ih => exact fun s h => ih (liftSub s) h
  | var => exact fun _ h => nomatch h
  | _ => exact fun s h => shape_subst _ s h

private theorem result_closed {A : Term 0} {p : Shape} (h : resultShape A = some p) :
    resultShape (liftClosed A : Term n) = some p := by
  change resultShape (rename Fin.elim0 A) = _
  rw [← subst_renSub]
  exact resultShape_subst A _ h

/-- Every declared constant gives a type, an equality or a member of a
declared type, but none gives a member of `s`. -/
def emptySort (e : Entry) (s : DeclName) : Bool :=
  e.registration.profiles.all fun (_,p) => match resultShape p.type with
    | some .sort | some .equality => true
    | some (.constant c k) => c != s || k != 0
    | _ => false

private theorem declared_result {s c : DeclName} (none : emptySort e s) {A : Term 0}
    (found : (rules e).constantType c = some A) :
    ∃ p, resultShape A = some p ∧ p ≠ .product ∧ p ≠ .sum ∧ p ≠ .constant s 0 := by
  change (DependentFormation.extend Tower.rules e.registration.profiles).constantType c = some A at found
  unfold DependentFormation.extend at found
  dsimp only at found
  cases look : e.registration.profiles.lookup c with
  | none => rw [look] at found; cases found
  | some p =>
    rw [look] at found
    obtain rfl := Option.some.inj found
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp look
    have here := List.all_eq_true.mp none (c,p) (by rw [eq]; simp)
    dsimp only at here
    split at here
    · rename_i same; exact ⟨_,same,nofun,nofun,nofun⟩
    · rename_i same; exact ⟨_,same,nofun,nofun,nofun⟩
    · rename_i same
      refine ⟨_,same,nofun,nofun,fun eq => ?_⟩
      cases eq
      simp at here
    · cases here

/-- A closed term of normal form introduces its type, or it is a declared
constant with arguments. Then what the constant still gives is known. -/
private theorem closed_normal {s : DeclName} (none : emptySort e s) (t : Term n) :
    ∀ {Γ : Context n} {B : Term n}, n = 0 → Typing (rules e) Γ t B → betaNormal t →
      (∃ p, introduces t = some p) ∨
        ∃ p C, resultShape C = some p ∧ p ≠ .product ∧ p ≠ .sum ∧ p ≠ .constant s 0 ∧
          TypeAdjustment (rules e) C B := by
  -- What a constant with arguments gives is a product or has the shape of the result.
  have split {k : Nat} {C : Term k} {p : Shape} (h : resultShape C = some p) :
      (∃ D E, C = .pi D E) ∨ HasShape p C := by
    cases C with
    | pi D E => exact .inl ⟨D,E,rfl⟩
    | _ => exact .inr (.of_eq h)
  induction t with
  | var i => rintro _ _ rfl; exact i.elim0
  | const c =>
    rintro _ _ rfl typing _
    obtain ⟨A,found,go⟩ := typing.toRaw.constantGeneration
    obtain ⟨p,result,one,two,three⟩ := declared_result none found
    exact .inr ⟨p,_,result_closed result,one,two,three,go⟩
  | app f a ihf _ =>
    rintro _ _ rfl typing normal
    obtain ⟨D,E,function,_,go,_⟩ := typing.appGeneration
    simp only [betaNormal,Bool.and_eq_true,Bool.not_eq_true'] at normal
    rcases ihf rfl function normal.1.1 with ⟨p,intro⟩ | ⟨p,C,result,one,two,three,adjust⟩
    · obtain rfl := (introduces_shape function intro).unique (.pi _ _)
      cases f with
      | lam => cases normal.1.2
      | _ => cases intro
    · rcases split result with ⟨D',E',rfl⟩ | shaped
      · refine .inr ⟨p,_,resultShape_subst E' (subst0 a) result,one,two,three,?_⟩
        exact .trans (.conversion ((product_adjust adjust).2.substitute (subst0 a))) go
      · exact absurd ((shaped.adjust adjust).unique (.pi _ _)) one
  | fst x ih | snd x ih =>
    rintro _ _ rfl typing normal
    obtain ⟨A,pair,sum⟩ := projection_shape typing (by first | exact .inl rfl | exact .inr rfl)
    simp only [betaNormal,Bool.and_eq_true,Bool.not_eq_true'] at normal
    rcases ih rfl pair normal.1 with ⟨p,intro⟩ | ⟨p,C,result,one,two,three,adjust⟩
    · obtain rfl := (introduces_shape pair intro).unique sum
      cases x with
      | pair => cases normal.2
      | _ => cases intro
    · rcases split result with ⟨D,E,rfl⟩ | shaped
      · exact nomatch ((HasShape.pi D E).adjust adjust).unique sum
      · exact absurd ((shaped.adjust adjust).unique sum) two
  | _ => exact fun _ _ _ => .inl ⟨_,rfl⟩

theorem emptySort.no_term {s : DeclName} (none : emptySort e s) (t : Term 0) :
    ¬ Judgment (rules e) .nil t (.const s) := fun typed => by
  obtain ⟨v,_,normal,formed⟩ := typed_normal typed
  have sort : HasShape (.constant s 0) (.const s : Term 0) := .of_eq rfl
  rcases closed_normal none v rfl formed.typing normal with ⟨p,intro⟩ | ⟨p,C,result,_,_,other,adjust⟩
  · obtain rfl := (introduces_shape formed.typing intro).unique sort
    cases v <;> cases intro
  · cases C with
    | pi D E => exact nomatch ((HasShape.pi D E).adjust adjust).unique sort
    | _ => exact other (((HasShape.of_eq result).adjust adjust).unique sort)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
