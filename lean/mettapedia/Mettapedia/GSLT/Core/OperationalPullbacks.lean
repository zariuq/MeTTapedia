module

public import Mettapedia.GSLT.Core.OperationalPathColimits
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Pullbacks of theories, and covers under base change

Two maps `f : A → C` and `g : B → C` of theories have a pullback. Its terms are the pairs `(a, b)` with
`f a = g b`, and a pair steps when both of its components step (`relatedPairs`). A step does not depend on which
of several equal terms is written at either end, so the pairs form a theory.

* Maps that carry a step to a step (`OperationalTheory`): the step of a pair is one step on each side
  (`pairs_isPullback`).
* Maps that carry a step to a run (`PathTheory`): the step of a pair is one run on each side
  (`runPairs_isPullback`). The two runs need not agree on the way, only where they end.

A map **covers** when each step that leaves the image of a term is the image of a step of that term
(`covers`, the local lifting of `Ultrainfinite.StepCover`). For maps of the second kind the same is asked of
runs (`runCovers`). Covers contain the identities, compose, and are stable under base change along every map.

These are the open maps of A. Joyal, M. Nielsen and G. Winskel, *Bisimulation from open maps*, Information and
Computation 127(2), 1996, for the one-step paths: a pair of covers out of one theory is a bisimulation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open CategoryTheory CategoryTheory.Limits

universe u

/-- A step does not depend on the names of its ends. -/
theorem step_congr {S : GSLT.{u}} {a a' b b' : S.Term} (start : S.Equiv a a') (finish : S.Equiv b b')
    (step : S.Step a b) : S.Step a' b' := by
  obtain ⟨c, moved, same⟩ := S.rewrites_resp_left start step
  exact S.rewrites_resp_right moved (S.equations.iseqv.trans (S.equations.iseqv.symm same) finish)

section Pairs

variable {A B : GSLT.{u}} (R : A.Term → B.Term → Prop)

/-- **The pairs of terms that are related by `R`**; a pair steps when both components do. -/
def relatedPairs : GSLT.{u} where
  Term := {p : A.Term × B.Term // R p.1 p.2}
  equations :=
    { r := fun p q => A.Equiv p.1.1 q.1.1 ∧ B.Equiv p.1.2 q.1.2
      iseqv :=
        { refl := fun _ => ⟨A.equations.iseqv.refl _, B.equations.iseqv.refl _⟩
          symm := fun h => ⟨A.equations.iseqv.symm h.1, B.equations.iseqv.symm h.2⟩
          trans := fun h k => ⟨A.equations.iseqv.trans h.1 k.1, B.equations.iseqv.trans h.2 k.2⟩ } }
  rewrites p q := A.Step p.1.1 q.1.1 ∧ B.Step p.1.2 q.1.2
  rewrites_resp_left {_ _ q} same step :=
    ⟨q, ⟨step_congr same.1 (A.equations.iseqv.refl _) step.1, step_congr same.2 (B.equations.iseqv.refl _) step.2⟩,
      A.equations.iseqv.refl _, B.equations.iseqv.refl _⟩
  rewrites_resp_right step same :=
    ⟨step_congr (A.equations.iseqv.refl _) same.1 step.1, step_congr (B.equations.iseqv.refl _) same.2 step.2⟩

/-- The first component. -/
def pairsFst : OperationalTranslation (relatedPairs R) A where
  mapTerm p := p.1.1
  mapEquiv h := h.1
  mapStep h := h.1

/-- The second component. -/
def pairsSnd : OperationalTranslation (relatedPairs R) B where
  mapTerm p := p.1.2
  mapEquiv h := h.2
  mapStep h := h.2

end Pairs

/-! ## Maps that carry a step to a step -/

/-- Terms of two theories that have one image. -/
def OneImage {A B C : GSLT.{u}} (f : OperationalTranslation A C) (g : OperationalTranslation B C) (a : A.Term)
    (b : B.Term) : Prop := f.mapTerm a = g.mapTerm b

/-- **Pullbacks of theories** are the pairs with one image. -/
theorem pairs_isPullback {A B C : OperationalTheory.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback (P := (⟨relatedPairs (OneImage f g)⟩ : OperationalTheory.{u})) (pairsFst (OneImage f g))
      (pairsSnd (OneImage f g)) f g := by
  refine ⟨⟨OperationalTranslation.ext (funext fun p => p.2)⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · exact fun s =>
      { mapTerm := fun x => ⟨(s.fst.mapTerm x, s.snd.mapTerm x),
          congrFun (congrArg OperationalTranslation.mapTerm s.condition) x⟩
        mapEquiv := fun h => ⟨s.fst.mapEquiv h, s.snd.mapEquiv h⟩
        mapStep := fun h => ⟨s.fst.mapStep h, s.snd.mapStep h⟩ }
  · exact fun s => OperationalTranslation.ext rfl
  · exact fun s => OperationalTranslation.ext rfl
  · intro s m first second
    apply OperationalTranslation.ext
    funext x
    exact Subtype.ext (Prod.ext (congrFun (congrArg OperationalTranslation.mapTerm first) x)
      (congrFun (congrArg OperationalTranslation.mapTerm second) x))

instance : HasPullbacks OperationalTheory.{u} :=
  have : ∀ {A B C : OperationalTheory.{u}} {f : A ⟶ C} {g : B ⟶ C}, HasLimit (cospan f g) :=
    fun {_ _ _ f g} => (pairs_isPullback f g).hasPullback
  hasPullbacks_of_hasLimit_cospan _

/-- **A map covers** when each step from the image of a term is the image of a step of that term. -/
def covers : MorphismProperty OperationalTheory.{u} := fun S T f =>
  ∀ ⦃s : S.theory.Term⦄ ⦃t : T.theory.Term⦄, T.theory.Step (f.mapTerm s) t →
    ∃ s', S.theory.Step s s' ∧ f.mapTerm s' = t

/-- The library's covered translations are the maps that cover. -/
theorem covers_iff {S T : OperationalTheory.{u}} (f : S ⟶ T) :
    covers f ↔ ∃ g : CoveredTranslation S.theory T.theory, g.toOperational = f := by
  constructor
  · exact fun h => ⟨⟨f.mapTerm, f.mapEquiv, ⟨f.mapStep, fun step => h step⟩⟩, rfl⟩
  · rintro ⟨g, rfl⟩ s t step
    exact g.cover.liftStep step

/-- A map that covers, as a covered translation. -/
def covers.toCovered {S T : OperationalTheory.{u}} {f : S ⟶ T} (h : covers f) :
    CoveredTranslation S.theory T.theory :=
  ⟨f.mapTerm, f.mapEquiv, ⟨f.mapStep, fun step => h step⟩⟩

instance : covers.{u}.IsMultiplicative where
  id_mem _ _ t step := ⟨t, step, rfl⟩
  comp_mem f g hf hg s t step := by
    obtain ⟨m, second, rfl⟩ := hg step
    obtain ⟨s', first, rfl⟩ := hf second
    exact ⟨s', first, rfl⟩

theorem covers_of_iso {S T : OperationalTheory.{u}} (f : S ⟶ T) [IsIso f] : covers f := by
  intro s t step
  have back : (inv f).mapTerm (f.mapTerm s) = s :=
    congrFun (congrArg OperationalTranslation.mapTerm (IsIso.hom_inv_id f)) s
  have forth : f.mapTerm ((inv f).mapTerm t) = t :=
    congrFun (congrArg OperationalTranslation.mapTerm (IsIso.inv_hom_id f)) t
  exact ⟨(inv f).mapTerm t, back ▸ (inv f).mapStep step, forth⟩

instance : covers.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) => covers_of_iso f

/-- The component beside a cover covers. -/
theorem covers_pairsFst {A B C : OperationalTheory.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : covers g) :
    covers (X := ⟨relatedPairs (OneImage f g)⟩) (pairsFst (OneImage f g)) := by
  rintro ⟨⟨a, b⟩, (same : f.mapTerm a = g.mapTerm b)⟩ a' step
  obtain ⟨b', lifted, meets⟩ := h (show C.theory.Step (g.mapTerm b) (f.mapTerm a') from same ▸ f.mapStep step)
  exact ⟨⟨(a', b'), meets.symm⟩, ⟨step, lifted⟩, rfl⟩

/-- **Covers are stable under base change**, along every map. -/
instance : covers.{u}.IsStableUnderBaseChange :=
  .of_forall_exists_isPullback fun f g _ h => ⟨_, _, _, pairs_isPullback f g, covers_pairsFst f g h⟩

/-! ## Maps that carry a step to a run -/

section RunPairs

variable {A B C : GSLT.{u}} (f : PathTranslation A C) (g : PathTranslation B C)

/-- The pairs of terms with one image; a pair steps when both components run. -/
def runPairs : GSLT.{u} :=
  relatedPairs (OneImage (PathTranslation.onClosures f) (PathTranslation.onClosures g))

/-- The first component. -/
def runPairsFst : PathTranslation (runPairs f g) A where
  mapTerm p := p.1.1
  mapEquiv h := h.1
  mapStep h := h.1

/-- The second component. -/
def runPairsSnd : PathTranslation (runPairs f g) B where
  mapTerm p := p.1.2
  mapEquiv h := h.2
  mapStep h := h.2

end RunPairs

/-- **Pullbacks for maps that carry a step to a run**: a step of a pair is a run on each side. -/
theorem runPairs_isPullback {A B C : PathTheory.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback (P := (⟨runPairs f g⟩ : PathTheory.{u})) (runPairsFst f g) (runPairsSnd f g) f g := by
  refine ⟨⟨PathTranslation.ext (funext fun p => p.2)⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · exact fun s =>
      { mapTerm := fun x => ⟨(s.fst.mapTerm x, s.snd.mapTerm x),
          congrFun (congrArg PathTranslation.mapTerm s.condition) x⟩
        mapEquiv := fun h => ⟨s.fst.mapEquiv h, s.snd.mapEquiv h⟩
        mapStep := fun h => GSLT.closure_step_of_step ⟨s.fst.mapStep h, s.snd.mapStep h⟩ }
  · exact fun s => PathTranslation.ext rfl
  · exact fun s => PathTranslation.ext rfl
  · intro s m first second
    apply PathTranslation.ext
    funext x
    exact Subtype.ext (Prod.ext (congrFun (congrArg PathTranslation.mapTerm first) x)
      (congrFun (congrArg PathTranslation.mapTerm second) x))

instance : HasPullbacks PathTheory.{u} :=
  have : ∀ {A B C : PathTheory.{u}} {f : A ⟶ C} {g : B ⟶ C}, HasLimit (cospan f g) :=
    fun {_ _ _ f g} => (runPairs_isPullback f g).hasPullback
  hasPullbacks_of_hasLimit_cospan _

/-- **A map covers runs** when each run from the image of a term is the image of a run of that term. -/
def runCovers : MorphismProperty PathTheory.{u} := covers.inverseImage PathTheory.closure

theorem runCovers_iff {S T : PathTheory.{u}} (f : S ⟶ T) :
    runCovers f ↔ ∀ ⦃s : S.theory.Term⦄ ⦃t : T.theory.Term⦄, T.theory.closure.Step (f.mapTerm s) t →
      ∃ s', S.theory.closure.Step s s' ∧ f.mapTerm s' = t := Iff.rfl

instance : runCovers.{u}.IsMultiplicative :=
  inferInstanceAs (covers.inverseImage PathTheory.closure).IsMultiplicative

instance : runCovers.{u}.RespectsIso :=
  inferInstanceAs (covers.inverseImage PathTheory.closure).RespectsIso

/-- **Covers of runs are stable under base change**, along every map. -/
instance : runCovers.{u}.IsStableUnderBaseChange :=
  .of_forall_exists_isPullback fun {A B C} f g _ h => ⟨_, _, _, runPairs_isPullback f g, by
    rintro ⟨⟨a, b⟩, (same : f.mapTerm a = g.mapTerm b)⟩ a' step
    obtain ⟨b', lifted, meets⟩ :=
      h (show C.theory.closure.Step (g.mapTerm b) (f.mapTerm a') from same ▸ f.mapPath step)
    exact ⟨⟨(a', b'), meets.symm⟩, GSLT.closure_step_of_step ⟨step, lifted⟩, rfl⟩⟩

/-! ## A step is a run -/

/-- Each map that carries a step to a step carries a step to a run. -/
def OperationalTheory.runs : OperationalTheory.{u} ⥤ PathTheory.{u} where
  obj A := ⟨A.theory⟩
  map f := ⟨f.mapTerm, f.mapEquiv, fun step => GSLT.closure_step_of_step (f.mapStep step)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **A map that covers steps covers runs**, provided that it also lifts equations. Without steps on the way, a run
is an equation. -/
theorem runCovers_of_covers {S T : OperationalTheory.{u}} {f : S ⟶ T} (h : covers f)
    (lifts : ∀ ⦃s : S.theory.Term⦄ ⦃t : T.theory.Term⦄, T.theory.Equiv (f.mapTerm s) t →
      ∃ s', S.theory.Equiv s s' ∧ f.mapTerm s' = t) : runCovers (OperationalTheory.runs.map f) := by
  rintro s t ⟨reached, run, same⟩
  obtain ⟨s', rfl, lifted⟩ := h.toCovered.cover.liftMultiStep (initial := s) run
  obtain ⟨s'', equal, rfl⟩ := lifts same
  exact ⟨s'', ⟨s', lifted, equal⟩, rfl⟩

#print axioms pairs_isPullback
#print axioms runPairs_isPullback
#print axioms runCovers_of_covers

end Mettapedia.GSLT.IndexedOperational
