module

public import Mettapedia.GSLT.Compilation.Correctness.ApartValues
public import Mettapedia.GSLT.Compilation.Correctness.SettledNames
public import Mettapedia.GSLT.Compilation.Correctness.TypedValues
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StructuralInputs

/-!
# When an inequality or an absence is provable

An inequality compares two values. It is provable of two complete typed terms
exactly if they do not display one another, so never of a term and itself,
however either side is written. This needs two properties of the
declarations, which are decided: each operator on collections has one law,
given with it, and literals, operators and units have the standard types. An
equation that the language declares does not matter: it relates two values
and does not make them one.

In a complete term every constructor has all its arguments and every
collection lists all its members. A collection can also end in a variable for
a rest that is not known. If an inequality of such terms is provable, it holds
for every listed collection in the place of the rest. So none is provable if
the two terms are equal for one such collection. A constructor that stands
alone is told apart from nothing.

An absence can be read from any representative. What does not occur in
one of them does not occur in the settled term either.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open FormationSensitive (Judgment)
open Motion (Typed separated)
open Motion.Display (Unknown.Fills Unknown.occurs Unknown.occurs_same Unknown.rests Related hasValues
  typedLaws laws settled applyLaws complete written nameless differ_apart differ_eq differ_iff
  differ_sound differ_values typed_value absent_settled words_settled same_of_related
  displays_applyLaws filled_laws filled_same suits_of_types)
open Motion.Display.Values (related_run_at run settled_run)

variable {P : Program} {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}

/-! ### Well-typed questions -/

/-- An inequality is a well-typed question of any two terms of its type. -/
theorem inequality_typed {T : Motion.Theory} {Γ : Context n} {hs : List (Call T.judgments n)}
    {a x y u v : Term n} (typed : Typed T ⟨n,Γ,hs,.apart a x y⟩)
    (left : Judgment (rules T.entry) Γ u a) (right : Judgment (rules T.entry) Γ v a) :
    Typed T ⟨n,Γ,hs,.apart a u v⟩ := by
  obtain ⟨given,checks⟩ := List.forall_mem_append.mp typed
  obtain ⟨scope,_⟩ := List.forall_mem_cons.mp checks
  exact List.forall_mem_append.mpr ⟨given,List.forall_mem_cons.mpr ⟨scope,List.forall_mem_cons.mpr
    ⟨(DependentFormation.answers_iff _).mpr left,
      List.forall_mem_singleton.mpr ((DependentFormation.answers_iff _).mpr right)⟩⟩⟩

/-- Both sides of an inequality have the type of the inequality. -/
theorem inequality_sides {T : Motion.Theory} {Γ : Context n} {hs : List (Call T.judgments n)}
    {a x y : Term n} (typed : Typed T ⟨n,Γ,hs,.apart a x y⟩) :
    Judgment (rules T.entry) Γ x a ∧ Judgment (rules T.entry) Γ y a := by
  obtain ⟨_,rest⟩ := List.forall_mem_cons.mp (List.forall_mem_append.mp typed).2
  exact ⟨(DependentFormation.answers_iff _).mp (rest _ List.mem_cons_self),
    (DependentFormation.answers_iff _).mp (rest _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-! ### Provable inequalities -/

/-- The two sides of a provable inequality do not display one another. -/
theorem inequality_sound {a x y : Term n} {typed : Typed P.root ⟨n,Γ,hs,.apart a x y⟩}
    (proof : P.closed ⟨_,typed⟩) : ¬ Related P.root x y := by
  obtain ⟨_,_,_,_,_,left,right,apart⟩ := (inequality_test typed).mp proof
  exact fun shown => differ_sound apart ((left.trans shown).trans right.symm)

theorem inequality_irrefl {a x : Term n} {typed : Typed P.root ⟨n,Γ,hs,.apart a x x⟩} :
    ¬ P.closed ⟨_,typed⟩ := fun proof => inequality_sound proof (.same x)

/-- Suppose that each side displays a complete typed term that is settled once
the laws are applied. Then the inequality is provable exactly if the two sides
do not display one another. This needs no property of the declared types. -/
theorem inequality_settled (values : hasValues P.root) {a x y : Term n}
    (typed : Typed P.root ⟨n,Γ,hs,.apart a x y⟩) {b u v : Term n}
    (formed : Typed P.root ⟨n,Γ,hs,.apart b u v⟩) (ht : Related P.root b a)
    (hx : Related P.root u x) (hy : Related P.root v y) (fu : complete P.root u)
    (fv : complete P.root v) (su : settled (laws P.root) (applyLaws (laws P.root) u))
    (sv : settled (laws P.root) (applyLaws (laws P.root) v)) :
    P.closed ⟨_,typed⟩ ↔ ¬ Related P.root x y :=
  ⟨inequality_sound,fun other => (inequality_test typed).mpr ⟨b,u,v,formed,ht,hx,hy,
    (differ_iff fu fv).mpr ⟨values,su,sv,fun shown => other ((hx.symm.trans shown).trans hy)⟩⟩⟩

/-- An inequality of complete typed terms is provable exactly if they do not
display one another. -/
theorem inequality_iff (values : hasValues P.root) (types : typedLaws P.root) {a x y : Term n}
    (typed : Typed P.root ⟨n,Γ,hs,.apart a x y⟩) (fx : complete P.root x) (fy : complete P.root y) :
    P.closed ⟨_,typed⟩ ↔ ¬ Related P.root x y := by
  have coh := (hasValues.parts values).2
  obtain ⟨left,right⟩ := inequality_sides typed
  obtain ⟨u,hu,showsX,su,fu⟩ := typed_value types coh left
  obtain ⟨v,hv,showsY,sv,fv⟩ := typed_value types coh right
  exact inequality_settled values typed (inequality_typed typed hu hv) (.same _) showsX showsY
    (fu _ fx) (fv _ fy) su sv

/-! ### Unknown rests -/

/-- A settled side can be written if one of the terms that display it can, and
it has unknown rests at the same variables. -/
private theorem settled_side (types : typedLaws P.root) (values : hasValues P.root) {u x : Term n}
    (shown : Related P.root u x) (wu : written P.root u)
    (su : settled (laws P.root) (applyLaws (laws P.root) u)) (still : settled (laws P.root) x) :
    written P.root x ∧ ∀ i, Unknown.occurs true (fun j => decide (j = i))
      (applyLaws (laws P.root) u) =
        Unknown.occurs true (fun j => decide (j = i)) x := by
  obtain ⟨read,coh⟩ := hasValues.parts values
  have alike := same_of_related read coh su still ((displays_applyLaws P.root u).symm.trans shown)
  have suits := suits_of_types types coh
  exact ⟨(filled_same suits alike []).symm.trans (filled_laws suits wu),
    fun i => Unknown.occurs_same alike _ _⟩

/-- A settled term that is told apart from another one can be written: its
constructors have all their arguments, and its collections end or end in a
variable. -/
theorem inequality_written (types : typedLaws P.root) {a x y : Term n}
    {typed : Typed P.root ⟨n,Γ,hs,.apart a x y⟩} (proof : P.closed ⟨_,typed⟩) :
    (settled (laws P.root) x → written P.root x) ∧
      (settled (laws P.root) y → written P.root y) := by
  obtain ⟨_,u,v,_,_,left,right,apart⟩ := (inequality_test typed).mp proof
  have values := differ_values apart
  simp only [differ_eq,Bool.and_eq_true] at apart
  obtain ⟨⟨wu,wv⟩,⟨⟨_,su⟩,sv⟩,_⟩ := apart
  exact ⟨fun still => (settled_side types values left wu su still).1,
    fun still => (settled_side types values right wv sv still).1⟩

/-- A provable inequality of settled terms holds for all listed collections in
the place of its unknown rests: a typed instance of one side does not display
the same instance of the other side. -/
theorem inequality_instances (types : typedLaws P.root) {a x y : Term n}
    {typed : Typed P.root ⟨n,Γ,hs,.apart a x y⟩} (proof : P.closed ⟨_,typed⟩)
    (hx : settled (laws P.root) x) (hy : settled (laws P.root) y) {σ : Assignment n n}
    (fills : Unknown.Fills (Unknown.rests x y) σ)
    {Δ Θ : Context n} {A B : Term n} (left : Judgment (rules P.root.entry) Δ (subst σ x) A)
    (right : Judgment (rules P.root.entry) Θ (subst σ y) B) :
    ¬ Related P.root (subst σ x) (subst σ y) := by
  obtain ⟨_,u,v,_,_,shownX,shownY,apart⟩ := (inequality_test typed).mp proof
  have values := differ_values apart
  obtain ⟨read,coh⟩ := hasValues.parts values
  have test := apart
  simp only [differ_eq,Bool.and_eq_true] at test
  obtain ⟨⟨wu,wv⟩,⟨⟨_,su⟩,sv⟩,_⟩ := test
  have rests : Unknown.rests (applyLaws (laws P.root) u)
      (applyLaws (laws P.root) v) = Unknown.rests x y :=
    funext fun i => congrArg₂ or ((settled_side types values shownX wu su hx).2 i)
      ((settled_side types values shownY wv sv hy).2 i)
  have value {t A : Term n} {Δ : Context n} (typed : Judgment (rules P.root.entry) Δ t A) :
      ∃ w, run (laws P.root) n t [] = some w := by
    obtain ⟨w,_,shown,still,_⟩ := typed_value types coh typed
    have same := related_run_at read coh ((displays_applyLaws P.root w).symm.trans shown)
      ids []
    rw [subst_ids,subst_ids,settled_run coh still] at same
    exact ⟨_,same.symm⟩
  obtain ⟨w,hw⟩ := value left
  obtain ⟨z,hz⟩ := value right
  intro related
  have same := related_run_at read coh related ids []
  rw [subst_ids,subst_ids,hw,hz] at same
  refine differ_apart apart (rests ▸ fills) (v := w) (w := z) ?_ ?_ (Option.some.inj same)
  · rw [related_run_at read coh shownX σ []]
    exact hw
  · rw [related_run_at read coh shownY σ []]
    exact hz

/-! ### Absences -/

/-- If some representative passes the test of an absence, the settled
term passes it. No constant of a law may be a free name: a unit that is
one would appear when the empty collection is computed. -/
theorem absence_settled {T : Motion.Theory} (values : hasValues T) (free : nameless (laws T))
    {Γ : Context n} {hs : List (Call T.judgments n)} {x s t : Motion.Endpoint n}
    (still : settled (laws T) t.value) (shown : Related T s.value t.value)
    (gone : separated (T := T) ⟨n,Γ,hs,.absent x s⟩) :
    separated (T := T) ⟨n,Γ,hs,.absent x t⟩ := by
  obtain ⟨a,x⟩ := x
  cases x with
  | var i => exact absent_settled values still shown gone
  | const c =>
    cases c with
    | str p name =>
      cases p with
      | anonymous =>
        obtain ⟨w,named,other⟩ := (Option.any_eq_true _ _).mp gone
        refine (Option.any_eq_true _ _).mpr ⟨w,named,?_⟩
        have other : w ∉ Motion.words s.value := by simpa using other
        simpa using words_settled values free still shown other
      | _ => cases gone
    | _ => cases gone
  | _ => cases gone

/-- An absence is provable of a settled term exactly if it is provable of
some representative. -/
theorem absence_iff (values : hasValues P.root) (free : nameless (laws P.root))
    {x t : Motion.Endpoint n} (typed : Typed P.root ⟨n,Γ,hs,.absent x t⟩)
    (still : settled (laws P.root) t.value) :
    P.closed ⟨_,typed⟩ ↔ ∃ s, ∃ formed : Typed P.root ⟨n,Γ,hs,.absent x s⟩,
      Related P.root s.value t.value ∧ P.closed ⟨_,formed⟩ := by
  constructor
  · exact fun proof => ⟨t,typed,.same _,proof⟩
  · rintro ⟨s,formed,shown,proof⟩
    exact (absence_test typed).mpr
      (absence_settled values free still shown ((absence_test formed).mp proof))

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
